import Whiteout.Proof.Base.Types
import Whiteout.Proof.Smoothing.Bound
import Whiteout.Hints.Calls
/-! # Smoothing holds for almost all matrices -/

open scoped ENNReal BigOperators Matrix
namespace Whiteout.Base.Good
open Whiteout.Smoothing Whiteout.Base.Negacyclic
theorem AbarOf_apply (A : Mat) (x : Ix → ℤ) : Ring.AbarOf A x = barA A *ᵥ red x := rfl

theorem AbarOf_onto (A : Mat) : Function.Surjective (Ring.AbarOf A) := by
  intro w
  refine ⟨Sum.elim (fun _ => 0) (fun p => ((w p).val : ℤ)), ?_⟩
  have e : red (Sum.elim (fun _ => 0) (fun p => ((w p).val : ℤ)) : Ix → ℤ) =
      Sum.elim (0 : Fin 5 × Fin 256 → Fq) w := by
    funext i; rcases i with i | i <;> simp [red]
  rw [AbarOf_apply, e]
  have h : ∀ B : Matrix (Fin 6 × Fin 256) (Fin 5 × Fin 256) Fq,
      Matrix.fromCols B (1 : Matrix (Fin 6 × Fin 256) (Fin 6 × Fin 256) Fq) *ᵥ Sum.elim 0 w = w := by
    intro B
    rw [Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero, Matrix.one_mulVec, zero_add]
  exact h _
noncomputable def widths (v1 v2 : ℝ) : Ix → ℝ := fun i => √(blocks v1 v2 i)

theorem widths_pos {v1 v2 : ℝ} (h1 : 0 < v1) (h2 : 0 < v2) (i : Ix) : 0 < widths v1 v2 i :=
  Real.sqrt_pos.2 (blocks_pos h1 h2 i)

theorem ghat_widths {v1 v2 : ℝ} (h1 : 0 < v1) (h2 : 0 < v2) (ξ : Ix → ℝ) :
    AdaptiveHints.Proof.ghat (widths v1 v2) ξ = Real.exp (-(2 * Real.pi ^ 2 * ∑ i, blocks v1 v2 i * ξ i ^ 2)) := by
  unfold AdaptiveHints.Proof.ghat widths
  simp only [Real.sq_sqrt (blocks_pos h1 h2 _).le]
  congr 1; ring

theorem mem_dualLat (A : Mat) (ξ : Ix → ℝ) :
    ξ ∈ AdaptiveHints.Proof.dualLat (Ring.AbarOf A) ↔ ∃ p, ξ = dualVec (barA A) p := by
  rw [← (dual_barA A).1 ξ]
  simp only [AdaptiveHints.Proof.dualLat, Set.mem_ofPred_eq, AbarOf_apply, mul_comm]

theorem dualVec_zero (A : Mat) : dualVec (barA A) (0, 0) = 0 := by
  funext i; simp [dualVec]

theorem eps_eq_epsA (A : Mat) {v1 v2 : ℝ} (h1 : 0 < v1) (h2 : 0 < v2) :
    AdaptiveHints.Proof.eps (Ring.AbarOf A) (widths v1 v2) = ENNReal.ofReal (epsA A v1 v2) := by
  classical
  have hinj := (dual_barA A).2
  set f : Ring.GG × (Ix → ℤ) → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (AdaptiveHints.Proof.ghat (widths v1 v2) (dualVec (barA A) p)) with hf
  have e1 : AdaptiveHints.Proof.eps (Ring.AbarOf A) (widths v1 v2) = ∑' p, if p = (0, 0) then 0 else f p := by
    rw [AdaptiveHints.Proof.eps_eq_indicator, ← hinj.tsum_eq]
    · refine tsum_congr fun t => ?_
      by_cases ht : t = (0, 0)
      · rw [if_pos ht, ht, dualVec_zero, Set.indicator_of_notMem (by simp)]
      · rw [if_neg ht, Set.indicator_of_mem]
        exact ⟨(mem_dualLat A _).2 ⟨t, rfl⟩, fun h => ht (hinj (h.trans (dualVec_zero A).symm))⟩
    · intro ξ hξ
      obtain ⟨p, hp⟩ := (mem_dualLat A ξ).1 (Set.mem_of_indicator_ne_zero hξ).1
      exact ⟨p, hp.symm⟩
  have hsum : ∀ a : Ring.GG, Summable fun k : Ix → ℤ =>
      AdaptiveHints.Proof.ghat (widths v1 v2) (dualVec (barA A) (a, k)) := fun a => by
    have := AdaptiveHints.Proof.summable_ghat (widths_pos h1 h2)
      (fun i => ((((barA A)ᵀ *ᵥ a) i).val : ℝ) / Q)
    refine this.congr fun k => ?_
    congr 1; funext i; simp only [dualVec]; ring
  have e2 : ∑' p, f p = ENNReal.ofReal (epsA A v1 v2 + 1) := by
    rw [epsA, epsM_eq_dual_sum _ (blocks_pos h1 h2), sub_add_cancel, ENNReal.tsum_prod', tsum_fintype,
      ENNReal.ofReal_sum_of_nonneg fun a _ => tsum_nonneg fun k => (Real.exp_pos _).le]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [← ghat_widths h1 h2]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun k => (AdaptiveHints.Proof.ghat_pos _ _).le) (hsum a)).symm
  have e3 : f (0, 0) = 1 := by
    simp only [hf, dualVec_zero, AdaptiveHints.Proof.ghat]; simp
  have e4 := ENNReal.tsum_eq_add_tsum_ite (f := f) (0, 0)
  rw [e2, e3, ENNReal.ofReal_add (epsA_nonneg A h1 h2) zero_le_one, ENNReal.ofReal_one, add_comm] at e4
  rw [e1]
  have := (ENNReal.add_right_inj ENNReal.one_ne_top).1 e4
  rw [this]
  exact tsum_congr fun p => by split_ifs <;> rfl

def SmoothMatrix (v1 v2 : ℝ) (A : Mat) : Prop :=
  AdaptiveHints.Proof.SmoothAt (Ring.AbarOf A) (fun _ : Unit => widths v1 v2) (1 / 2 ^ 240)

theorem smoothAt_of_epsA (A : Mat) {v1 v2 ε : ℝ} (h1 : 0 < v1) (h2 : 0 < v2) (hε1 : ε < 1)
    (h : epsA A v1 v2 ≤ ε) : AdaptiveHints.Proof.SmoothAt (Ring.AbarOf A) (fun _ : Unit => widths v1 v2) ε where
  onto := AbarOf_onto A
  pos _ := widths_pos h1 h2
  nonneg := (epsA_nonneg A h1 h2).trans h
  lt_one := hε1
  eps_le _ := by rw [eps_eq_epsA A h1 h2]; exact ENNReal.ofReal_le_ofReal h

theorem smoothMatrix_of_epsA (A : Mat) {v1 v2 : ℝ} (h1 : 0 < v1) (h2 : 0 < v2)
    (h : epsA A v1 v2 ≤ 1 / 2 ^ 240) : SmoothMatrix v1 v2 A :=
  smoothAt_of_epsA A h1 h2 (by
    rw [div_lt_one (by positivity)]; exact one_lt_pow₀ (by norm_num) (by norm_num)) h

theorem uniform_le {α : Type} [Fintype α] [Nonempty α] (E : α → Prop) [DecidablePred E] {b : ℝ}
    (h : ((Finset.univ.filter E).card : ℝ) / (Fintype.card α : ℝ) ≤ b) :
    (PMF.uniformOfFintype α).toOuterMeasure {x | E x} ≤ ENNReal.ofReal b := by
  classical
  have hc : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  rw [PMF.toOuterMeasure_uniformOfFintype_apply]
  have e : Fintype.card {x | E x} = (Finset.univ.filter E).card := by
    rw [Fintype.card_subtype]; rfl
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h)
  rw [ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  convert congrArg (fun n : ℕ => (n : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞)) e

theorem ofReal_two_pow (k : ℕ) : ENNReal.ofReal (1 / 2 ^ k) = 2⁻¹ ^ k := by
  rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat, ENNReal.inv_pow]

theorem bad_le {v1 v2 : ℝ} (h1 : 0 < v1) (h2 : 0 < v2)
    (hb : avgBound (th (dualVar v1)) (th (dualVar v2)) ≤ 1 / 2 ^ 440) :
    (PMF.uniformOfFintype Mat).toOuterMeasure {A | ¬ SmoothMatrix v1 v2 A} ≤ 2⁻¹ ^ 200 := by
  classical
  rw [← ofReal_two_pow]
  refine le_trans (MeasureTheory.measure_mono ?_)
    (uniform_le (fun A : Mat => ¬ epsA A v1 v2 ≤ 1 / 2 ^ 240) (by convert smoothing_markov h1 h2 hb))
  exact fun A hA h => hA (smoothMatrix_of_epsA A h1 h2 h)

theorem pow_anti {a b : ℕ} (h : a ≤ b) : (1 / 2 ^ b : ℝ) ≤ 1 / 2 ^ a :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

end Whiteout.Base.Good
