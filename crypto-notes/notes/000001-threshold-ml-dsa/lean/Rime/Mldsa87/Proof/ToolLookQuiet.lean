import Quantum.Proof.RangeDepthCountLeft
import Quantum.Proof.RangeDepthRotBase
import Quantum.Proof.RangeDepthWalkAlg
import Rime.Mldsa87.Proof.ToolLookPlan
noncomputable section
namespace Quantum.Deep.Looks
open Classical Common Matrix Finset Function Quantum.Deep.Walk
variable {B C V Y U A O : Type} [Fintype B] [Fintype C] [Fintype V] [Fintype Y] [Fintype U] [Fintype A] [Fintype O]

theorem sum_block (x : C) (F : DB C V → ℝ) :
    ∑ D, F D = ∑ D, if D x = none then ∑ o, F (update D x o) else 0 := by
  have e : ∑ D, F D = ∑ D, ((if D x = none then F D else 0) + if D x = none then 0 else F D) :=
    sum_congr rfl fun D _ => by split_ifs <;> simp
  rw [e, sum_add_distrib, Count.sum_filled x F, ← sum_add_distrib]
  refine sum_congr rfl fun D _ => ?_
  split_ifs with h
  · rw [Fintype.sum_option, show update D x none = D by rw [← h, update_eq_self]]
  · simp
theorem block_re (p : V → ℝ) (α t : ℝ) (ht : (Fintype.card V : ℝ) * t ^ 2 = 1) :
    ∑ y, (p y + (t * α - t ^ 2 * ∑ y', p y')) ^ 2 = ∑ y, p y ^ 2 + α ^ 2 - t ^ 2 * (∑ y, p y) ^ 2 := by
  simp only [add_sq, sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  linear_combination (α - t * ∑ y, p y) ^ 2 * ht
theorem block [Nonempty V] (v : V → ℂ) (a : ℂ) :
    ∑ y, ‖v y + ((√(Fintype.card V))⁻¹ : ℝ) * (a - ((√(Fintype.card V))⁻¹ : ℝ) * ∑ y', v y')‖ ^ 2 ≤
      ‖a‖ ^ 2 + ∑ y, ‖v y‖ ^ 2 := by
  set t : ℝ := (√(Fintype.card V))⁻¹
  have ht : (Fintype.card V : ℝ) * t ^ 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)]
  have e (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have re := block_re (fun y => (v y).re) a.re t ht
  have im := block_re (fun y => (v y).im) a.im t ht
  simp only [e, sum_add_distrib]
  have r (y : V) : (v y + (t : ℂ) * (a - (t : ℂ) * ∑ y', v y')).re = (v y).re + (t * a.re - t ^ 2 * ∑ y', (v y').re) := by
    simp [Complex.add_re, Complex.mul_re, Complex.re_sum, Complex.im_sum]; ring
  have i (y : V) : (v y + (t : ℂ) * (a - (t : ℂ) * ∑ y', v y')).im = (v y).im + (t * a.im - t ^ 2 * ∑ y', (v y').im) := by
    simp [Complex.add_im, Complex.mul_im, Complex.re_sum, Complex.im_sum]; ring
  simp only [r, i, re, im]
  nlinarith [sq_nonneg (t * ∑ y, (v y).re), sq_nonneg (t * ∑ y, (v y).im)]
theorem shrinks : Shrinks := by
  intro C V _ _ _ x w P hP
  rw [sum_block x fun D => ‖cut P (opened x w) D‖ ^ 2, sum_block x fun D => ‖cut P w D‖ ^ 2]
  refine sum_le_sum fun D _ => ?_
  split_ifs with h
  · by_cases p : P D
    · have c (f : DB C V → ℂ) (o : Option V) : cut P f (update D x o) = f (update D x o) := if_pos ((hP D o).2 p)
      simp only [c, Fintype.sum_option]
      rw [show opened x w (update D x none) = 0 from if_pos (update_self ..), norm_zero, zero_pow two_ne_zero, zero_add]
      refine le_trans (le_of_eq (sum_congr rfl fun y _ => ?_)) (block (fun y => w (update D x (some y))) (w (update D x none)))
      rw [opened, if_neg (by simp)]
      simp only [update_idem]
    · have pu (o : Option V) : ¬ P (update D x o) := fun q => p ((hP D o).1 q)
      simp [cut, pu]
  · exact le_rfl

variable (a : C → Y → A)
theorem cut_actR (K : DB C Y → Prop) (κ : DB C (Y × U) → Matrix B B ℂ) (ψ : Real B C Y U A → ℂ) :
    cut (fun i => K i.2.1) (actR a κ *ᵥ ψ) = actR a κ *ᵥ cut (fun i => K i.2.1) ψ := by
  funext i
  rw [actR_vec]
  by_cases h : K i.2.1
  · simp only [cut, h, if_true]; exact actR_vec ..
  · simp [cut, h, mulVec, dotProduct]
theorem quiet : Quiet := by
  intro B C Y U A O _ _ _ _ _ _ a L κ h
  have nR (ψ : Real B C Y U A → ℂ) : ∑ o, len (actR a (κ o) *ᵥ ψ) ^ 2 ≤ len ψ ^ 2 :=
    norm_blocks h (fun e => lift a e.1 e.2) ψ _ fun _ => actR_vec a _ ψ
  have nI (ω : Ideal B C Y U → ℂ) : ∑ o, len (actI (κ o) *ᵥ ω) ^ 2 ≤ len ω ^ 2 := norm_blocks h id ω _ fun _ => actI_vec _ ω
  refine ⟨fun o Ψ => ?_, fun m o ψ hψ i hi => ?_, fun m o ω hω i hi => ?_, nR, nI, fun β ψ ω hβ => ?_⟩
  · unfold real
    have c := (Rot.commute_rot (actR_commute a h o) (-(Real.pi / 2))).eq
    rw [emb_actF, mulVec_mulVec, mulVec_mulVec]
    exact congrArg (· *ᵥ emb Ψ) c.symm
  · rw [actR_vec] at hi
    obtain ⟨b, _, hb⟩ := exists_ne_zero_of_sum_ne_zero hi
    exact hψ (b, i.2) (right_ne_zero_of_mul hb)
  · rw [actI_vec] at hi
    obtain ⟨b, _, hb⟩ := exists_ne_zero_of_sum_ne_zero hi
    have g := hω (b, i.2) (right_ne_zero_of_mul hb)
    exact g
  · have d (o : O) : actR a (κ o) *ᵥ ψ - iota a *ᵥ (actI (κ o) *ᵥ ω) = actR a (κ o) *ᵥ (ψ - iota a *ᵥ ω) := by
      rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec]
      exact congrArg (fun X => actR a (κ o) *ᵥ ψ - X *ᵥ ω) (actR_iota a (κ o)).symm
    unfold weight size
    simp only [d, cut_actR]
    simp only [sum_add_distrib, ← mul_sum]
    have := nR (ψ - iota a *ᵥ ω)
    have := nR (cut (fun i => One L i.2.1) ψ)
    have := nR (cut (fun i => Both L i.2.1) ψ)
    have := mul_le_mul_of_nonneg_left (nR ψ) hβ
    linarith
end Quantum.Deep.Looks
