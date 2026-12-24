import Graupel.Proof.GLawGVGPlan
import Graupel.Proof.GPlanHead
import Graupel.Proof.GPlanStat
open Common Graupel.Rejection Graupel.Rejection.Abstract
noncomputable section
namespace Graupel.Proof.Plan
open Classical Finset Function Graupel.Proof.Games Mldsa.LawG Mldsa.LawG.VG
open Graupel.Rejection.Abstract (rho)
open Graupel.Proof.Gate (Hidden source bounds)
set_option synthInstance.maxSize 2048

def bits : (Fin 12 → Bool) ≃ Fin (2 ^ 12) :=
  (Equiv.arrowCongr Fin.revPerm (Equiv.boolNot.trans finTwoEquiv.symm)).trans finFunctionFinEquiv
def lam (μ : Mask.Mk) : Fin (2 ^ signingPlan.maskBits) := bits fun i => (μ i).1 == (μ i).2
theorem lam_val (μ : Mask.Mk) : (lam μ).val = indexOf μ := by
  show (bits _).val = _
  rw [bits, Equiv.trans_apply, finFunctionFinEquiv_apply, indexOf, ← Equiv.sum_comp Fin.revPerm]
  refine sum_congr rfl fun i _ => congrArg₂ _ ?_ (by simp [Fin.val_rev])
  simp only [Equiv.arrowCongr_apply, comp_apply, Equiv.symm_apply_apply, Equiv.trans_apply]
  cases (μ i).1 <;> cases (μ i).2 <;> rfl
def maskLaw (k : Fin 7) (ε : Co → Bool) (l : Fin (2 ^ signingPlan.maskBits)) : ℝ :=
  ∑ μ : Mask.Mk, Mask.κ (1 / 769 ^ 3) k ε μ * if lam μ = l then 1 else 0
theorem sum_maskLaw (k ε) (f : Fin (2 ^ signingPlan.maskBits) → ℝ) :
    ∑ l, maskLaw k ε l * f l = ∑ μ, Mask.κ (1 / 769 ^ 3) k ε μ * f (lam μ) := by
  simp only [maskLaw, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun μ _ => by simp
theorem maskLaw_near (k ε l) : |maskLaw k ε l - 1 / 2 ^ 12| ≤ 24 / 10 ^ 17 / 2 ^ 12 := by
  have hb := Mask.mask_bias (J := Fin 7) (P0 := Fin 10072) fixed0 fixed1 (by norm_num) k ε (bits.symm l)
  have hi (μ : Mask.Mk) : (∏ i, if ((μ i).1 == (μ i).2) = bits.symm l i then (1 : ℝ) else 0) = if lam μ = l then 1 else 0 := by
    by_cases h : lam μ = l
    · rw [if_pos h]
      exact prod_eq_one fun i _ => if_pos (congrFun (bits.eq_symm_apply.2 h) i)
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 fun e => h (bits.eq_symm_apply.1 e)
      rw [if_neg h]
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  simp only [hi] at hb
  exact hb.trans (div_le_div_of_nonneg_right (Mask.bias_num.1.trans Mask.bias_num.2) (by positivity))

abbrev Good := {c : Challenge // GoodChallenge c}
variable {K : ℕ} (Z : Band K) (dS : Fin K → ℂ) (s : Pair) (γ : Gamma)
def use : Use tries Good (Gate.Hidden Co) signingPlan where
  v k c := shift k c s
  supp _ _ _ hi := extend_apply' _ _ _ fun ⟨p, e⟩ => hi (mem_image.2 ⟨p, mem_univ _, e⟩)
  Sint k c y := ⌊Lstat rho natScale tiltFit (offset c s γ) (shift k c s) y⌋
  r _ c := offset c s γ
  Pm k _ ξ := maskLaw k ξ.1
  P0 := bandDensity signingPlan Z dS
theorem sint_eq {k : Fin 7} (inj : Injective (slot k)) (c : Good) {y : Co → ℝ} {x : Pair}
    (hy : ∀ p, y (slot k p) = grain * flat x p) : (use Z dS s γ).Sint k c y = logRatio x c s γ := by
  show ⌊_⌋ = _
  rw [stat_eq inj c s c.2 γ hy, Int.floor_intCast]
theorem whole (ε : Co → Bool) (om : Co → VU.Om) : ∃ z : Co → ℤ, ∀ i, VU.LU.x rho mixer ε om i = grain * z i := by
  refine ⟨fun i => (if ε i then 1 else -1) * ∑ j, mix (fun w s => if (w, s) = co j then 1 else 0) (co i).1 (co i).2 *
    VU.t4 (om j), fun i => ?_⟩
  show rho * (sign ε i * ∑ j, mixer i j * ((VU.t4 (om j) : ℝ) / VU.σ)) = _
  rw [grain, sign, Int.cast_mul, Int.cast_sum, apply_ite Int.cast, Int.cast_one, Int.cast_neg, Int.cast_one, mul_sum,
    mul_sum, mul_sum, mul_sum]
  exact sum_congr rfl fun j _ => by rw [mixer, Int.cast_mul]; ring

theorem bounds_eq (c : ℝ) : bounds c 0 = 24 / 10 ^ 17 ∧ bounds c 1 = 2247 / 10 ^ 15 ∧ bounds c 2 = 61174670 / 10 ^ 12 ∧
    bounds c 7 = c := by
  simp only [bounds, Cof]; norm_num [Gate.consts]
variable {Z dS s γ}
theorem facts {c : ℝ} (h : Cert Z dS c) (inj : ∀ k, Injective (slot k)) (hs : KeyTest s) (hγ : ∀ i, |γ i - gammaCentre s i| ≤ 27) :
    GateNumV2 signingPlan noiseChance Z dS (use Z dS s γ) (Gate.source mixer signLaw) rho natUnits tiltFit shiftCap (263 / 500)
      (84 / 5 * shiftCap) (bounds c) (3 / 2 ^ 35) where
  plan := VgplanP.ok_C3
  q_nonneg := headLaw_nonneg
  q_per := headLaw_per
  q_sum := headLaw_sum
  mask_sum k _ ξ := by
    have := sum_maskLaw k ξ.1 fun _ => 1
    simp only [mul_one] at this
    exact this.trans (Mask.κ_sum fixed0 fixed1 k ξ.1)
  mask k _ ξ l := (bounds_eq c).1 ▸ maskLaw_near k ξ.1 l
  stat k a ξ := by
    obtain ⟨z, hz⟩ := whole ξ.1 ξ.2
    have hy (p) : (Gate.source mixer signLaw).x ξ (slot k p) =
        grain * flat (fun i => z (slot k (.inl i)), fun i => z (slot k (.inr i))) p := by cases p <;> exact hz _
    rw [sint_eq Z dS s γ (inj k) a hy]
    exact (stat_eq (inj k) a s a.2 γ hy).symm
  eps_le := by
    rw [(bounds_eq c).2.1, tiltFit, show (q * 197256 / P4 : ℝ) = step from rfl, step_eq]; norm_num [natScale, natUnits, abs_le]
  r_le _ a := (bounds_eq c).2.2.1 ▸ offset_le a s a.2 hγ
  v_le k a := shift_le (inj k) a s a.2 hs
  winA := h.1.window
  w0_lo := (bounds_eq c).2.2.2.symm ▸ h.1.least
  w0_hi := (bounds_eq c).2.2.2.symm ▸ h.1.most
  w1 := (bounds_eq c).2.2.2.symm ▸ h.1.kept
  wup := (bounds_eq c).2.2.2.symm ▸ h.1.above
  zlow := h.2.band
  zstar := h.2.damped
  zstar_sum := by simpa using VglabelP.sum_eval_shift signingPlan.modulus VgplanP.ok_C3.t_pos Z dS h.2.apart 0
  f_ne := h.2.apart
  zdec := h.2.sharp
  zres b2 r h0 h1 h2 := by
    have := h.2.rest b2 r h0 h1 h2
    simp only [bandAngle, Complex.ofReal_mul (2 * Real.pi * _ / _), Complex.ofReal_div, Complex.ofReal_mul 2,
      Complex.ofReal_mul (2 * Real.pi), Complex.ofReal_ofNat, Complex.ofReal_intCast, Complex.ofReal_natCast] at this
    exact this
  P0_eq _ := rfl
end Graupel.Proof.Plan
