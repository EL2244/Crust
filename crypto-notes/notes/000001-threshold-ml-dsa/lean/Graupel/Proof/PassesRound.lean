import Graupel.Proof.NoiseRingFrame
import Graupel.Proof.RowsLimbs
import Graupel.Proof.TwoRowsWide
open Graupel.Proof.Rows
noncomputable section
namespace Graupel.Proof.Passes
open Classical Finset Real Graupel.Proof.Rows Graupel.Proof.Noise
open Graupel.RingOk (basis)
set_option maxRecDepth 100000

theorem two_point {f t : ℝ} (f0 : 0 ≤ f) (f1 : f ≤ 1) (ht : |t| ≤ 1) :
    (1 - f) * exp (t * f - 3 / 16 * t ^ 2) + f * exp (t * (f - 1) - 3 / 16 * t ^ 2) ≤ 1 := by
  have up {x : ℝ} (hx : |x| ≤ 1) : exp (t * x) ≤ 1 + t * x + 3 / 4 * (t * x) ^ 2 := by
    have := (abs_le.1 (exp_bound (x := t * x) (by rw [abs_mul]; exact mul_le_one₀ ht (abs_nonneg _) hx) (n := 2) two_pos)).2
    simp only [sum_range_succ, range_zero, sum_empty, sq_abs] at this
    norm_num at this ⊢
    linarith
  have a := mul_le_mul_of_nonneg_left (up (x := f) (abs_le.2 ⟨by linarith, f1⟩)) (sub_nonneg.2 f1)
  have b := mul_le_mul_of_nonneg_left (up (x := f - 1) (abs_le.2 ⟨by linarith, by linarith⟩)) f0
  have c := add_one_le_exp (3 / 16 * t ^ 2)
  rw [exp_sub, exp_sub, ← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_one (exp_pos _)]
  nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg (2 * f - 1))]
theorem balance {ι J : Type} [Fintype J] (c : J → ι → ℝ) (hc : ∀ j k, |c j k| ≤ 1) (y : ι → ℝ) (s : Finset ι) :
    ∃ m : ι → ℤ, ∑ j, exp (∑ k ∈ s, (c j k * (y k - m k) - 3 / 16 * c j k ^ 2)) ≤ Fintype.card J := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert k s hk ih =>
    obtain ⟨m, hm⟩ := ih
    let F (j : J) := exp (∑ k ∈ s, (c j k * (y k - m k) - 3 / 16 * c j k ^ 2))
    let S (a : ℤ) := ∑ j, exp (c j k * (y k - a) - 3 / 16 * c j k ^ 2) * F j
    suffices ∃ a, S a ≤ Fintype.card J by
      obtain ⟨a, ha⟩ := this
      refine ⟨Function.update m k a, le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) ha⟩
      rw [sum_insert hk, exp_add, Function.update_self]
      exact congrArg (_ * exp ·) (sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hk)])
    have f0 := Int.fract_nonneg (y k); have f1 := (Int.fract_lt_one (y k)).le
    have mean : (1 - Int.fract (y k)) * S ⌊y k⌋ + Int.fract (y k) * S (⌊y k⌋ + 1) ≤ Fintype.card J := by
      refine le_trans ?_ hm
      simp only [S, mul_sum, ← sum_add_distrib, ← mul_assoc, ← add_mul]
      refine sum_le_sum fun j _ => mul_le_of_le_one_left (exp_pos _).le ?_
      rw [show y k - (⌊y k⌋ + 1 : ℤ) = Int.fract (y k) - 1 by rw [Int.fract]; push_cast; ring]
      exact two_point f0 f1 (hc j k)
    rcases le_total (S ⌊y k⌋) (S (⌊y k⌋ + 1)) with h | h
    · exact ⟨⌊y k⌋, by nlinarith⟩
    · exact ⟨⌊y k⌋ + 1, by nlinarith⟩
theorem rounded (q : ℕ) (x : RingSk) (pos : 0 < q) : ∃ r, (q : RingSk) ∣ x - r ∧ ∀ σ : Emb, ‖σ r‖ ≤ 760 * q := by
  obtain ⟨v, rfl⟩ := elt_surjective x
  let b (σ : Emb) (k : Fin 4 × Fin 15360) : ℂ := σ (RingSk.zeta5 ^ 2 ^ k.1.val * RingSk.ofOk (basis k.2))
  have side (σ : Emb) (i a : Fin 4) : ‖Complex.I ^ i.val * σ (RingSk.zeta5 ^ 2 ^ a.val)‖ = 1 := by
    rw [norm_mul, map_pow, norm_pow, norm_pow, norm_root σ (by norm_num) zeta5_prim, Complex.norm_I, one_pow, one_pow, one_mul]
  have split (σ : Emb) (i : Fin 4) (k) : Complex.I ^ i.val * b σ k =
      Complex.I ^ i.val * σ (RingSk.zeta5 ^ 2 ^ k.1.val) * (σ.comp RingSk.ofOk) (basis k.2) := by simp only [b, map_mul, mul_assoc, RingHom.comp_apply]
  obtain ⟨m, hm⟩ := balance (fun (j : Emb × Fin 4) k => 0.046 * (Complex.I ^ j.2.val * b j.1 k).re) (fun j k => by
      have := Complex.abs_re_le_norm (Complex.I ^ j.2.val * b j.1 k)
      rw [split, norm_mul, side, Actual.norm_basis] at this
      rw [abs_mul, split, abs_of_pos (by norm_num : (0 : ℝ) < 0.046)]; linarith) (fun k => v k.1 k.2 / q) univ
  have q0 : (0 : ℝ) < q := Nat.cast_pos.2 pos
  refine ⟨RingSk.element (v - (q : ℤ) • fun a k => m (a, k)), ⟨RingSk.element fun a k => m (a, k), by rw [elt_sub, elt_smul]; simp⟩, fun σ => ?_⟩
  let z : ℂ := ∑ k, b σ k * ((v k.1 k.2 / q - m k : ℝ) : ℂ)
  have each (i : Fin 4) : (Complex.I ^ i.val * z).re ≤ 537 := by
    have one := (single_le_sum (fun j _ => (exp_pos _).le) (mem_univ (σ, i))).trans hm
    have energy : ∑ k, (Complex.I ^ i.val * b σ k).re ^ 2 = 30720 := by
      simp only [Fintype.sum_prod_type, split, Two.Rows.energy _ (side σ i _)]; simp; norm_num
    have low := (le_log_iff_exp_le (by norm_num)).2 (one.trans (show _ ≤ (2 : ℝ) ^ 18 by
      rw [Fintype.card_prod, card_held.1]; norm_num))
    have re : (Complex.I ^ i.val * z).re = ∑ k, (Complex.I ^ i.val * b σ k).re * (v k.1 k.2 / q - m k) := by
      simp only [z, mul_sum, Complex.re_sum, ← mul_assoc, Complex.re_mul_ofReal]
    simp only [sum_sub_distrib, mul_pow, mul_assoc, ← mul_sum, energy, ← re, log_pow] at low
    have := log_two_lt_d9
    push_cast at low; linarith
  have scale : σ (RingSk.element (v - (q : ℤ) • fun a k => m (a, k))) = z * q := by
    rw [hom_elt, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    have : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 pos.ne'
    simp only [b, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; field_simp
  rw [scale, norm_mul, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_right (abs_le_of_sq_le_sq' ?_ (by norm_num)).2 q0.le
  have h0 := each 0; have h1 := each 1; have h2 := each 2; have h3 := each 3
  simp [pow_succ] at h0 h1 h2 h3
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith
theorem shortened (e : ℕ) (v : RingSk) : ∃ y, ∀ σ : Emb, ‖σ (v - Rows.tp ^ e * y)‖ ≤ 760 * ‖σ Rows.tp‖ ^ e := by
  obtain ⟨r, ⟨y, hy⟩, small⟩ := rounded (769 ^ e) ((-five tpBar) ^ e * v) (by positivity)
  refine ⟨y, fun σ => ?_⟩
  have whole : Rows.tp ^ e * (-five tpBar) ^ e = 769 ^ e := by rw [← mul_pow, mul_neg, tp_bar, neg_neg]
  have same : (769 : RingSk) ^ e * (v - Rows.tp ^ e * y) = Rows.tp ^ e * r := by
    push_cast at hy; linear_combination Rows.tp ^ e * hy - v * whole
  have := congrArg (‖σ ·‖) same
  simp only [map_mul, map_pow, norm_mul, norm_pow, map_ofNat, Complex.norm_ofNat] at this
  have big := mul_le_mul_of_nonneg_left (small σ) (pow_nonneg (norm_nonneg (σ Rows.tp)) e)
  push_cast at big
  exact le_of_mul_le_mul_left (a := 769 ^ e) (by linarith) (by positivity)
end Graupel.Proof.Passes
