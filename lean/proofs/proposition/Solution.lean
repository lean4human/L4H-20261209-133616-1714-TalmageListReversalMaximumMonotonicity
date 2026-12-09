-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S0.Rewriting.TalmageListReversalRefutation

private theorem talmage_move_iff {cap : Nat} {xs ys : List Nat} :
    TalmageListReversal.Move cap xs ys ↔
      D5.S0.Rewriting.TalmageListReversalRefutation.Move cap xs ys := by
  constructor
  · intro step
    cases step with
    | split pre suffix a b source target => exact .split pre suffix a b source target
    | combine pre suffix a b source target => exact .combine pre suffix a b source target
  · intro step
    cases step with
    | split pre suffix a b source target => exact .split pre suffix a b source target
    | combine pre suffix a b source target => exact .combine pre suffix a b source target

private theorem talmage_reachability_iff {cap : Nat} {xs ys : List Nat} :
    Relation.ReflTransGen (TalmageListReversal.Move cap) xs ys ↔
      Relation.ReflTransGen (D5.S0.Rewriting.TalmageListReversalRefutation.Move cap) xs ys := by
  constructor
  · intro path
    induction path with
    | refl => exact .refl
    | tail _ step ih => exact .tail ih (talmage_move_iff.mp step)
  · intro path
    induction path with
    | refl => exact .refl
    | tail _ step ih => exact .tail ih (talmage_move_iff.mpr step)

private theorem talmage_reversible_iff {cap : Nat} {xs : List Nat} :
    TalmageListReversal.Reversible cap xs ↔
      D5.S0.Rewriting.TalmageListReversalRefutation.Reversible cap xs := by
  unfold TalmageListReversal.Reversible D5.S0.Rewriting.TalmageListReversalRefutation.Reversible
  exact and_congr Iff.rfl talmage_reachability_iff

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro monotone
  apply D5.S0.Rewriting.TalmageListReversalRefutation.result
  intro n pre suffix positive valid irreversible raised
  exact monotone n pre suffix positive valid
    (fun reversible => irreversible (talmage_reversible_iff.mp reversible))
    (talmage_reversible_iff.mpr raised)
