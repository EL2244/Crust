import Graupel.Proof.GMixPlan
import Graupel.Proof.SignBall
open Common Graupel.Rejection Graupel.Rejection.Abstract
noncomputable section
namespace Graupel.Proof.Plan
open Classical Finset Function Graupel.Proof.Games Mldsa.LawG Mldsa.LawG.VG Graupel.Proof.Signer.Gate
open Graupel.Proof.Run (Place)
open Graupel.Rejection.Abstract (rho)

theorem sides_eq (f : Fin 256 → ℤ) : sideSum f = ∑ k : Fin 128, if k = 0 then 0 else f (k.castLE (by decide)) := by
  rw [sideSum, sum_filter]
  refine (Fintype.sum_of_injective (Fin.castLE (by decide : 128 ≤ 256)) (Fin.castLE_injective _) _ _ (fun i hi => if_neg fun h => hi
    ⟨⟨i, by omega⟩, rfl⟩) fun k => ?_).symm
  by_cases h : k = 0
  · simp [h]
  · rw [if_neg h, if_pos ⟨Nat.pos_of_ne_zero fun e => h (Fin.ext e), by have := k.2; simp; omega⟩]
def energy (c : Challenge) (s : Pair) : ℤ := ∑ i, scale c s.1 i ^ 2 + 36 * ∑ i, scale c s.2 i ^ 2
theorem energy_eq {c : Challenge} (hc : GoodChallenge c) (s : Pair) : energy c s =
    49 * correlation 1 36 s s 0 + 2 * sideSum fun m => polyMul c (polyConj c) m * correlation 1 36 s s m := by
  have one {n : ℕ} (v : Vec n ℤ) :
      ∑ i, scale c v i ^ 2 = ∑ m, polyMul c (polyConj c) m * ∑ j, polyMul (part v j) (polyConj (part v j)) m := by
    simp only [sum_vec, scale_part, sq_times, mul_sum]; exact sum_comm
  have anti (m) (hm : m ≠ 0) : correlation 1 36 s s (-m) = -correlation 1 36 s s m := by
    simp only [correlation, auto_anti _ m hm, sum_neg_distrib]; ring
  rw [← hc.auto, ← Signer.Gate.fold _ _ (auto_anti c) anti]
  simp only [energy, one, correlation, one_mul, mul_add, sum_add_distrib]
  rw [mul_sum]; exact congrArg _ (sum_congr rfl fun m _ => by ring)
theorem energy_centre {c : Challenge} (hc : GoodChallenge c) (s : Pair) : ∑ i, autocorrelation c i * gammaCentre s i = gammaFactor * energy c s := by
  have : energy c s = ∑ i : Fin 128, autocorrelation c i * ((if i = 0 then 49 else 2) * correlation 1 36 s s (i.castLE (by decide))) := by
    rw [energy_eq hc, sides_eq, mul_sum, Fin.sum_univ_succ (n := 127), Fin.sum_univ_succ (n := 127)]
    simp only [autocorrelation, if_true, mul_zero, zero_add, one_mul, Fin.succ_ne_zero, if_false]
    exact congrArg₂ _ rfl (sum_congr rfl fun _ _ => by ring)
  rw [this, Int.cast_sum, mul_sum]
  exact sum_congr rfl fun i _ => by rw [gammaCentre, Int.cast_mul (autocorrelation c i)]; ring
theorem energy_le {c : Challenge} (hc : GoodChallenge c) {s : Pair} (hs : KeyTest s) : (energy c s : ℝ) ≤ 5280 ^ 2 := by
  have hf : sideSum (polyMul c (polyConj c) · ^ 2) ≤ 1250 := hc.2.1
  rw [energy_eq hc]
  unfold KeyTest at hs
  generalize polyMul c (polyConj c) = a at hf ⊢
  generalize correlation 1 36 s s = g at hs ⊢
  have cs := Real.sum_mul_le_sqrt_mul_sqrt (univ.filter fun k : Fin 256 => 1 ≤ k.val ∧ k.val ≤ 127)
    (fun k => (a k : ℝ)) fun k => (g k : ℝ)
  unfold sideSum at hf hs ⊢
  have sa : ∑ k : Fin 256 with 1 ≤ k.val ∧ k.val ≤ 127, (a k : ℝ) ^ 2 ≤ 1250 := by exact_mod_cast hf
  have side := cs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt sa) (Real.sqrt_nonneg _))
  rw [← Real.sqrt_mul (by norm_num)] at side
  push_cast at hs ⊢; linarith
theorem crossed (c : Challenge) (x s : Pair) :
    ∑ i, x.1 i * scale c s.1 i + 6 * ∑ i, x.2 i * scale c s.2 i = ∑ i, c i * correlation 1 6 x s i := by
  have one {n : ℕ} (u v : Vec n ℤ) : ∑ i, u i * scale c v i = ∑ i, c i * ∑ j, polyMul (part u j) (polyConj (part v j)) i := by
    simp only [sum_vec, scale_part, mul_sum]
    rw [sum_comm (s := (univ : Finset (Fin 256))) (t := (univ : Finset (Fin n))) (f := fun i j => c i * _)]
    exact sum_congr rfl fun j _ => dot_times (part u j) c (part v j)
  simp only [one, correlation, one_mul, mul_add, sum_add_distrib]
  rw [mul_sum]; exact congrArg _ (sum_congr rfl fun m _ => by ring)

def grain : ℝ := rho / (VU.σ * √20480)
def step : ℝ := q * 197256 / P4
def scales : ℝ × ℝ := (step / grain, step / 6 / grain)
theorem rho_sq : rho ^ 2 = 120 / 121 := Real.sq_sqrt (by norm_num)
theorem rho_pos : 0 < rho := Real.sqrt_pos.2 (by norm_num)
theorem grain_pos : 0 < grain := by have := rho_pos; have := VU.σ_pos; unfold grain; positivity
theorem grain_sq : grain ^ 2 = rho ^ 2 / (12531020 / 769 * 20480) := by
  rw [grain, div_pow, mul_pow, VU.σ_sq, Real.sq_sqrt (by norm_num)]; norm_num [VU.V]
theorem step_eq : step = 8380417 * 197256 / 769 ^ 4 := by norm_num [step, q]
def shiftAt (c : Challenge) (s : Pair) : Place → ℝ :=
  Sum.elim (fun i => (scale c s.1 i : ℤ) / scales.1) fun i => (scale c s.2 i : ℤ) / scales.2
def shift (k : Fin 7) (c : Challenge) (s : Pair) : Co → ℝ := extend (slot k) (shiftAt c s) 0
def offset (c : Challenge) (s : Pair) (γ : Gamma) : ℝ := Rejection.slope * ∑ i, autocorrelation c i * (γ i - gammaCentre s i)

variable {k : Fin 7} (inj : Injective (slot k)) (c : Challenge) (s : Pair)
include inj
theorem sum_shift (F : Co → ℝ → ℝ) (h : ∀ i, F i 0 = 0) :
    ∑ i, F i (shift k c s i) = ∑ p, F (slot k p) (shiftAt c s p) :=
  (Fintype.sum_of_injective (slot k) inj _ _ (fun i hi => by rw [shift, extend_apply' _ _ _ hi]; exact h i)
    fun p => by rw [shift, inj.extend_apply]).symm
theorem sq_shift : normSq (shift k c s) = rho ^ 2 / (12531020 / 769 * 20480 * step ^ 2) * energy c s := by
  have := grain_pos
  have : step ≠ 0 := by norm_num [step_eq]
  rw [normSq, sum_shift inj c s (fun _ x => x ^ 2) fun _ => by simp, Fintype.sum_sum_type, ← div_div, ← grain_sq]
  simp only [shiftAt, Sum.elim_inl, Sum.elim_inr, scales, div_pow, ← sum_div, energy]
  push_cast; field_simp; ring
theorem dot_shift {y : Co → ℝ} {x : Pair} (hy : ∀ p, y (slot k p) = grain * flat x p) :
    y ⬝ᵥ shift k c s = rho ^ 2 / (12531020 / 769 * 20480 * step) * (∑ i, c i * correlation 1 6 x s i : ℤ) := by
  have := grain_pos
  have : step ≠ 0 := by norm_num [step_eq]
  rw [dotProduct, sum_shift inj c s (fun i x => y i * x) fun _ => mul_zero _, Fintype.sum_sum_type, ← div_div, ← grain_sq,
    ← crossed]
  simp only [hy, shiftAt, flat, Sum.elim_inl, Sum.elim_inr, scales]
  push_cast
  rw [mul_add, ← mul_assoc, mul_sum, mul_sum]
  exact congrArg₂ _ (sum_congr rfl fun i _ => by field_simp) (sum_congr rfl fun i _ => by field_simp)
theorem stat_eq (hc : GoodChallenge c) (γ : Gamma) {y : Co → ℝ} {x : Pair} (hy : ∀ p, y (slot k p) = grain * flat x p) :
    Lstat rho natScale tiltFit (offset c s γ) (shift k c s) y = logRatio x c s γ := by
  have r := rho_pos
  have e : offset c s γ = Rejection.slope * ((∑ i, autocorrelation c i * γ i : ℤ) - gammaFactor * energy c s) := by
    rw [offset, ← energy_centre hc, Int.cast_sum, ← sum_sub_distrib]
    exact congrArg _ (sum_congr rfl fun i _ => by push_cast; ring)
  rw [Lstat, Abstract.logRatio, sq_shift inj, dot_shift inj c s hy, e, logRatio, Int.cast_sub, Int.cast_mul, tiltFit, show (q * 197256 / P4 : ℝ) = step from rfl,
    step_eq]
  generalize ((∑ i, c i * correlation 1 6 x s i : ℤ) : ℝ) = A
  generalize ((∑ i, autocorrelation c i * γ i : ℤ) : ℝ) = B
  norm_num [natScale, natUnits, Rejection.slope, gammaFactor, q]
  field_simp; ring
theorem shift_le (hc : GoodChallenge c) (hs : KeyTest s) : normSq (shift k c s) ≤ (shiftCap : ℝ) ^ 2 * rho ^ 2 := by
  rw [sq_shift inj, step_eq, rho_sq]
  have := energy_le hc hs
  norm_num [shiftCap] at this ⊢; linarith
omit inj in
theorem offset_le (hc : GoodChallenge c) {γ : Gamma} (h : ∀ i, |γ i - gammaCentre s i| ≤ 27) : |offset c s γ| ≤ 61174670 / 10 ^ 12 := by
  have w (i) : |(autocorrelation c i : ℝ)| ≤ 12 := by
    by_cases e : i = 0
    · norm_num [autocorrelation, e]
    · exact_mod_cast hc.2.2.1 i e
  have := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun i _ =>
    (abs_mul _ _).trans_le (mul_le_mul (w i) (h i) (abs_nonneg _) (by norm_num)))
  rw [offset, abs_mul, abs_of_nonneg (by norm_num [Rejection.slope])]
  refine (mul_le_mul_of_nonneg_left this (by norm_num [Rejection.slope])).trans ?_
  norm_num [Rejection.slope]
end Graupel.Proof.Plan
