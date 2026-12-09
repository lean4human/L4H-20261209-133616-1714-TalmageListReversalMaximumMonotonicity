import Mathlib.Data.List.Nodup
import Mathlib.Logic.Relation

/-- A valid list has distinct positive entries bounded by the fixed cap. -/
def TalmageListReversal.Valid (cap : Nat) (xs : List Nat) : Prop :=
  xs.Nodup ∧ ∀ x ∈ xs, 0 < x ∧ x ≤ cap

/-- A split or an adjacent combine, preserving the prefix and suffix. -/
inductive TalmageListReversal.Move (cap : Nat) : List Nat → List Nat → Prop where
  | split (pre suffix : List Nat) (a b : Nat)
      (source : TalmageListReversal.Valid cap (pre ++ [a + b] ++ suffix))
      (target : TalmageListReversal.Valid cap (pre ++ [a, b] ++ suffix)) :
      TalmageListReversal.Move cap (pre ++ [a + b] ++ suffix) (pre ++ [a, b] ++ suffix)
  | combine (pre suffix : List Nat) (a b : Nat)
      (source : TalmageListReversal.Valid cap (pre ++ [a, b] ++ suffix))
      (target : TalmageListReversal.Valid cap (pre ++ [a + b] ++ suffix)) :
      TalmageListReversal.Move cap (pre ++ [a, b] ++ suffix) (pre ++ [a + b] ++ suffix)

/-- Reaching the reverse by finitely many moves, each under the same cap. -/
def TalmageListReversal.Reversible (cap : Nat) (xs : List Nat) : Prop :=
  TalmageListReversal.Valid cap xs ∧
    Relation.ReflTransGen (TalmageListReversal.Move cap) xs xs.reverse

/-- Talmage's maximum-entry monotonicity conjecture in §4. -/
def wishpool_target_prop : Prop :=
  ∀ (n : Nat) (pre suffix : List Nat), 0 < n →
    TalmageListReversal.Valid n (pre ++ [n] ++ suffix) →
    ¬ TalmageListReversal.Reversible n (pre ++ [n] ++ suffix) →
    ¬ TalmageListReversal.Reversible (n + 1) (pre ++ [n + 1] ++ suffix)
