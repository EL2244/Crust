import Honest.CMoment
import Honest.CSmall
/-! Wraps in the conversion. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical Skel
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

theorem wraps_le (G : List Place) (x : Nat → Int) (V : List (List Int)) (hG : G.Nodup) (hN : G.length ≤ 128) (hx : Short x)
    (hV : ∀ r ∈ V, ∀ v ∈ r, -8 ≤ v ∧ v ≤ 7) : (unifT (Bx → Fin (2 ^ 128))).Pr (fun b => decide (WrapsOn G x V b)) ≤ wrapBound G.length := by
  refine Rat.le_trans ?_ (wide_tail G.length hN)
  refine Rat.le_trans (pr_union _ 3926 _ (fun n b => decide (8145675212 <
    ((G.map fun i => Par.wide (vw (zeroOm.1, zeroOm.2.1, b) i) n).sum).natAbs)) (fun b hb => ?_) fun n hn =>
      le_of_eq' (law_wides G hG (by omega) fun z => ind (decide (8145675212 < z.natAbs)))) (le_of_eq' rfl)
  rcases of_decide_eq_true hb with ⟨n, hn, h⟩ | ⟨l, hl, h⟩
  · have := hx n hn
    dsimp only at h
    exact ⟨n, by omega, decide_eq_true (by omega)⟩
  · have s := sum_abs (fun n => (V.getD l []).getD n 0 * x n) 16 3840 fun n hn => by
      have a := hx n hn
      have v : -8 ≤ (V.getD l []).getD n 0 ∧ (V.getD l []).getD n 0 ≤ 7 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
        cases e : V[l]? with
        | none => simp
        | some r =>
          simp only [Option.getD_some]
          cases e' : r[n]? with
          | none => simp
          | some y => exact hV r (List.mem_of_getElem? e) y (List.mem_of_getElem? e')
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (show _ ≤ 8 by omega) (show _ ≤ 2 by omega)
    refine ⟨3840 + l, by omega, decide_eq_true ?_⟩
    dsimp only at h
    generalize Sig.sumTo 3840 (fun n => (V.getD l []).getD n 0 * x n) = z at s h
    omega
end Threshold.Moulin.Hon
