import Sylvanite.Proof.Impl.ReduceDummyDefs
import Sylvanite.Proof.Impl.ReduceRouted
import Sylvanite.Proof.Impl.ReduceLayer
/-! `layer::not_coins` as the test of routed strings. -/
open Aeneas Aeneas.Std sylvanite_reduce

namespace Sylvanite.Impl
open Cost Leak

theorem not_coins_steps (s) : (Of.sylvanite_reduce.layer.not_coins.tr s).length ≤ 32 := by
  have a : ∀ {α} (m : Result α) (u : α → Trace) n, (∀ x, (u x).length ≤ n) → (Tr.after m u).length ≤ n := by
    intro α m u n h; unfold Tr.after; split; exacts [h _, Nat.zero_le _]
  unfold Of.sylvanite_reduce.layer.not_coins.tr
  have b : ∀ {x y : Trace} {m n}, x.length ≤ m → y.length ≤ n → (x ++ y).length ≤ m + n := fun h h' => by
    rw [List.length_append]; omega
  simp only [Tr.seq]
  refine b (m := 1) le_rfl (a _ _ 31 fun _ => b (m := 1) le_rfl (a _ _ 30 fun _ => b (m := 29) ?_ (a _ _ 1 fun _ => le_rfl)))
  split
  · simp only [Tr.arm, List.length_cons, List.length_append, Prim.Slice.index_usize, List.length_nil]
    refine Nat.succ_le_succ (Nat.add_le_add (b := 1) le_rfl (a _ _ 27 fun _ => ?_))
    split_ifs <;> simp
  · simp [Tr.arm]

theorem routes_notCoins (P : Program) (h : P.route = layer.not_coins)
    (h' : P.routeTr = Of.sylvanite_reduce.layer.not_coins.tr) : P.Routes notCoins 32 := by
  refine ⟨fun s => ?_, fun b hb => ?_, h' ▸ not_coins_steps⟩
  · obtain ⟨r, e, rfl⟩ := WP.spec_imp_exists (Layer.not_coins_spec s)
    rw [h, e]; simp [notCoins, Layer.notCoins]
  · have : b.length ≠ num(digestBytes + 24) := by omega
    simp [notCoins, this]

end Sylvanite.Impl
