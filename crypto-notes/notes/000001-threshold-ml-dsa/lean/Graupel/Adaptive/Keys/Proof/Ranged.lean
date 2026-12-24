import Graupel.Adaptive.Keys.Proof.Plan
import Graupel.Proof.IdealKeygen.Ranged
open Common Graupel.Proof Graupel.Reshare Graupel.Reshare.Range
/-! # After influenced keys: the premises on the evaluator give the bounds on phases -/
noncomputable section
namespace Graupel.Adaptive.After
open Classical Finset Function Real Graupel.Proof.Actual
open Graupel.Proof.Two Graupel.Proof.Two.Actual
open Graupel.Tamper (above exact_short)
set_option maxRecDepth 100000

theorem premises : Premises := by
  refine ⟨fun E ε h => le_trans (MeasureTheory.measure_mono ?_) h, fun E ε h => le_trans (MeasureTheory.measure_mono ?_) h⟩
  · rintro κ ⟨_, y, m, d, u⟩
    obtain rfl := (PMF.mem_support_pure_iff ..).1 m
    exact ⟨d, u⟩
  · rintro κ ⟨c, y, m, d, u⟩
    obtain ⟨κ', m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    obtain ⟨b, Γ, w, near, rfl⟩ := IdealKeygen.of_draw m'
    exact ⟨(b.1 + d.sk, b.2 + d.ok), Γ + d.gamma.1, w + d.seed, IdealKeygen.moved_near near d.gamma, u⟩
/-- A short value of the lock's ring has short centred coefficients. -/
theorem centred_short {y : LockRing} (h : Tamper.ShortBy LockRing.element y) : ∑ i, LockRing.centred y i ^ 2 ≤ 42200 ^ 2 := by
  obtain ⟨v, small, rfl⟩ := h
  rw [Rows.gadget_held.2.2.2.1 v fun i => ?_]
  · exact small
  have one : v i ^ 2 ≤ 42200 ^ 2 := (single_le_sum (f := fun k => v k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans small
  have := abs_le_of_sq_le_sq' one (by norm_num)
  have big : (84401 : ℤ) ≤ lockModulus := by decide +kernel
  have : |v i| ≤ 42200 := abs_le.2 this
  omega
theorem exact_moved {E : Evaluator} {n : ℕ} {κ : Up.Keys engine} (h : Two.Actual.Drawn κ) (light : ∀ k, ∑ i, κ.k.D k i ^ 2 ≤ 729) (y) (d : Change)
    (short : Short (d.moved (withParts (above κ) y))) (right : E.Right (d.moved (withParts (above κ) y))) :
    (setup E n 128 ∅).Exact (d.low (put κ y)) :=
  exact_short (κ := d.low (put κ y)) h short.2.2.2.1 light (fun r => centred_short (short.2.2.2.2.2 r))
    (fun j => ⟨(right.promises j).cert, (right.promises j).const⟩) (right.products_of rfl rfl)
attribute [local irreducible] Tamper.Short
theorem ranged : Ranged := fun S E n ε _ _ pos right => by
  have base : Range.chance (keys engine) (fun κ => ∃ c, ∃ y ∈ (S.draw c (above κ)).support, ∃ d : Change,
      Short (d.moved (withParts (above κ) y)) ∧ ¬ E.Right (d.moved (withParts (above κ) y))) ≤ .ofReal ε := by
    rw [← keyGenLaw_below, Range.chance, PMF.toOuterMeasure_map_apply]
    exact right
  have none : Range.chance rowsOk.noise (fun _ => False) = 0 := by simp [Range.chance]
  refine (keys_le (F := fun D => ¬ ∀ k, ∑ i, D k i ^ 2 ≤ 729) (G := fun _ => False) fun κ h ⟨c, y, m, d, pass, bad⟩ => ?_).trans
    ((add_le_add base (add_le_add (lanes_long.trans (two_le (b := -193) (by norm_num))) none.le)).trans ?_)
  · by_contra! no
    have pass := of_decide_eq_true pass
    exact bad (exact_moved h no.2.1 y d pass (no.1 c y m d pass))
  · rw [add_zero, ← ENNReal.ofReal_add pos (by positivity), rpow_neg zero_le_two, one_div]
    exact ENNReal.ofReal_le_ofReal (add_le_add le_rfl (le_of_eq (congrArg _ (rpow_natCast 2 193))))
end Graupel.Adaptive.After
