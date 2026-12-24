import Graupel.Proof.Tamper.Plan
open Common Graupel.Proof Graupel.Reshare Graupel.Reshare.Range
/-! # Graupel after a tampered key generation: the premise on the evaluator gives the bounds on phases -/
noncomputable section
namespace Graupel.Tamper
open Classical Finset Function Real Mldsa.LawG.VG Graupel.Proof.Actual Graupel.Proof.Games
open Graupel.Proof.Two Graupel.Proof.Two.Actual
open Graupel.Proof.Up.Held (added)
open Graupel.Proof.Two.Up.Held (error)
set_option maxRecDepth 100000

section
variable {K : ℕ} {Z : Rejection.Band K} {dS : Fin K → ℂ} {H : Host (Two.Actual.engine Z dS)} {t n : ℕ} {bad : Finset Party}
  {κ : Up.Keys (Two.Actual.engine Z dS)} (h : Drawn κ) (row : ShortBy ringElement (error κ κ.table).2.1)
include h row
/-- The row of s1 may have any error of norm at most 42,200. -/
theorem row_short (c) (hc : GoodChallenge c) : (Two.Actual.setup H t n bad).Row κ c := by
  obtain ⟨v, small, row⟩ := row
  refine Graupel.Proof.Up.rowMet.2.1 _ (Two.Actual.setup H t n bad) κ challengeElement (keyRow κ.table)
    (fun i => v (i.castLE (by decide))) ⟨turns, fun i => ?_, ?_, Graupel.Proof.Up.rowMet.2.2 _ h.1, fun c => rfl⟩ c hc
  · have e : (Two.Actual.setup H t n bad).phase κ (keyRow κ.table) = ringElement ((roundedQuotient q : ℤ) • padded κ.k.s.1 + v) := by
      rw [Bind.red_add, Bind.red_smul, ← row, Int.cast_natCast, mul_comm,
        ← (Rows.payloads_held (Two.Actual.engine Z dS) κ.x κ.k κ.x').2.2.1]
      exact (add_sub_cancel ..).symm
    refine (congrFun ((congrArg coefficients e).trans (coef_red _)) _).trans (congrArg _ ?_)
    rw [rounded_eq]
    exact congrArg (fun z : ℤ => roundedQuotient q * z + v (i.castLE (by decide))) (dif_pos i.2)
  · have part := sum_le_sum_of_subset_of_nonneg (f := fun k => v k ^ 2)
      (subset_univ (univ.map (Fin.castLEEmb (show 5 * 256 ≤ 15360 by decide)))) fun _ _ _ => sq_nonneg _
    rw [sum_map] at part
    exact part.trans small
theorem exact_short (light : ∀ k, ∑ i, κ.k.D k i ^ 2 ≤ 729) (short : ∀ r, ∑ i, Rows.locks (error κ κ.table) r i ^ 2 ≤ 42200 ^ 2)
    (p : ∀ j, Promises (H.at j) κ) (p' : Products H κ) : (Two.Actual.setup H t n bad).Exact κ := by
  have const := (junked K Z dS H t n bad).2 κ
  have less (a : ℝ) : (2 : ℝ) ^ a / 16 = 2 ^ (a - 4) := by rw [rpow_sub two_pos]; norm_num
  refine ⟨(p 0).cert, fun α k c j ok hc => ⟨?_, fun g => ?_⟩, switched K Z dS H t n bad κ h.ternary short,
    row_short h row, fun k => ⟨h.small k, light k, Lock.support.2.1 _ (Up.Sums.Wit.of_each h.2.1 k)⟩, p'⟩
  · have := const _ _ _ _ (by positivity) light ((p j).const α k c ok hc).1
    rwa [less, show (-118.55 : ℝ) - 4 = -122.55 by norm_num] at this
  · have := const _ _ _ _ (by positivity) light (((p j).const α k c ok hc).2 g)
    rwa [less, show (-123.9 : ℝ) - 4 = -127.9 by norm_num] at this
end
theorem exact_low {E : Evaluator} {T N C} {κ : Up.Keys engine} (h : Drawn κ) (light : ∀ k, ∑ i, κ.k.D k i ^ 2 ≤ 729) (d : Change)
    (short : Short (d.moved (above κ))) (right : E.Right (d.moved (above κ))) : (rosters E T N C).Exact (d.low κ) := by
  refine ⟨fun e zero s => ?_⟩
  obtain rfl : e = 0 := zero.elim id id
  have same : added (d.low κ).table 0 = (d.low κ).table := by simp [added]
  rw [same] at s ⊢
  exact exact_short (κ := d.low κ) h short.2.2.2.1 light s.2 (fun j => ⟨(right.promises j).cert, (right.promises j).const⟩)
    (right.products_of rfl rfl)
theorem ranged : Ranged := fun E T N C ε pos right => by
  have base : Range.chance (keys engine) (fun κ => ∃ d : Change, Short (d.moved (above κ)) ∧ ¬ E.Right (d.moved (above κ))) ≤
      .ofReal ε := by
    rw [← keyGenLaw_below, Range.chance, PMF.toOuterMeasure_map_apply]
    exact right
  have none : Range.chance rowsOk.noise (fun _ => False) = 0 := by simp [Range.chance]
  refine (keys_le (F := fun D => ¬ ∀ k, ∑ i, D k i ^ 2 ≤ 729) (G := fun _ => False) fun κ h ⟨d, pass, b⟩ => ?_).trans
    ((add_le_add base (add_le_add (lanes_long.trans (two_le (b := -194) (by norm_num))) none.le)).trans ?_)
  · by_contra! no
    exact b (exact_low h no.2.1 d (of_decide_eq_true pass) (no.1 d (of_decide_eq_true pass)))
  · rw [add_zero, ← ENNReal.ofReal_add pos (by positivity)]
end Graupel.Tamper
