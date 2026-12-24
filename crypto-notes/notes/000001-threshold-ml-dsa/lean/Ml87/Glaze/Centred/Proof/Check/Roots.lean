import Ml87.Glaze.Centred.Proof.Check.Bounds
import Ml87.Glaze.Centred.JointTest.Proof.SteerFit
-- A copy of `Glaze.Centred.Proof.Check.Roots` at the constants of ML-DSA-87.
/-! # Means, deviations and values at the roots, from coefficients -/
noncomputable section
namespace Glaze.Game.Centred
open Common hiding Vec
open Common.KeyOnly JointTest Classical Row Glaze.Proof
open Finset hiding image
open Matrix JointTest.Proof

/-- An integer polynomial over a scale. -/
def real (a : Fin 256 → ℤ) (s : ℝ) : Elt := fun k => a k / s
theorem real_product (a b : Fin 256 → ℤ) (s t : ℝ) : times (real a s) *ᵥ real b t = real (polyMul a b) (s * t) := by
  funext k
  simp only [real, polyMul, mulVec, dotProduct, times]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp only [div_eq_mul_inv, mul_inv] <;> ring
theorem sq_real (a : Fin 256 → ℤ) (s : ℝ) : ∑ k, real a s k ^ 2 = (∑ k, a k ^ 2 : ℤ) / s ^ 2 := by
  push_cast
  rw [sum_div]
  exact sum_congr rfl fun k _ => div_pow ..
theorem value_real (a : Fin 256 → ℤ) (s : ℝ) (j) : value (real a s) j = value (fun i => (a i : ℝ)) j / s := by
  simp only [value, real, sum_div]
  exact sum_congr rfl fun k _ => by push_cast; ring
theorem value_norm (a : Fin 256 → ℤ) (s : ℝ) (j) : value (real (polyMul a (conjugate a)) (s * s)) j = (‖value (real a s) j‖ ^ 2 : ℝ) := by
  rw [← real_product, value_times, value_real (conjugate a), value_conjugate, ← Complex.conj_ofReal s, ← map_div₀, ← value_real,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]
theorem value_sum {ι : Type} (s : Finset ι) (c : ι → ℝ) (G : ι → Elt) (j) : value (fun k => ∑ p ∈ s, c p * G p k) j = ∑ p ∈ s, c p * value (G p) j := by
  simp only [value]
  push_cast
  simp only [sum_mul, mul_sum, mul_assoc]
  exact sum_comm
theorem sd_eq (f : Fin 256 → ℝ) : sd f = √(Glaze.avg (fun j => f j ^ 2) - Glaze.avg f ^ 2) := by
  unfold sd
  congr 1
  have e : ∀ j, (f j - Glaze.avg f) ^ 2 = f j ^ 2 - 2 * Glaze.avg f * f j + Glaze.avg f ^ 2 := fun j => by ring
  simp only [e]
  have h : ∑ j, f j = 256 * Glaze.avg f := by unfold Glaze.avg; ring
  generalize Glaze.avg f = m at h
  simp only [Glaze.avg, sum_add_distrib, sum_sub_distrib, ← mul_sum, h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring
theorem root_add {ι : Type} (s : Finset ι) (a e : ι → ℝ) : √(∑ i ∈ s, (a i + e i) ^ 2) ≤ √(∑ i ∈ s, a i ^ 2) + √(∑ i ∈ s, e i ^ 2) := by
  have ha : 0 ≤ ∑ i ∈ s, a i ^ 2 := by positivity
  have he : 0 ≤ ∑ i ∈ s, e i ^ 2 := by positivity
  have c : ∑ i ∈ s, a i * e i ≤ √(∑ i ∈ s, a i ^ 2) * √(∑ i ∈ s, e i ^ 2) := by
    rw [← Real.sqrt_mul ha]; exact Real.le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq s a e)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  simp only [add_sq, sum_add_distrib, mul_assoc, ← mul_sum, Real.sq_sqrt ha, Real.sq_sqrt he]
  linarith

theorem adjoint_of (κ : Fin 128 → ℤ) (s : ℝ) : SelfAdjoint (real (selfAdjoint κ) s) := by
  intro m hm
  have m0 : m.val ≠ 0 := fun e => hm (Fin.ext e)
  have h1 : (-m).val = 256 - m.val := by rw [Fin.val_neg, if_neg hm]
  have := m.2
  simp only [real, selfAdjoint, h1]
  rw [← neg_div, ← Int.cast_neg]
  congr 2
  split_ifs <;> first | omega | rfl | simp [show 256 - (256 - m.val) = m.val by omega]
/-- (K3) gives the fourth clause of the check of the proof. -/
theorem pads {ρ : Row} {k : Fin 256 → ℤ} {S : ℝ} (ha : SelfAdjoint (real k S)) (hS : 0 < S) (h : K3 ρ k) :
    60 * Glaze.avg (fun j => (value (real k S) j).re ^ 2) + 54.9 * sd (fun j => (value (real k S) j).re ^ 2) ≤ (ρ.b / S) ^ 2 := by
  have mean : Glaze.avg (fun j => (value (real k S) j).re ^ 2) = (∑ t, k t ^ 2 : ℤ) / S ^ 2 := by
    simp only [← norm_sq_value ha]
    rw [avg_value_sq, sq_real]
  have four := sq_times (real k S) (real k S)
  rw [real_product, sq_real] at four
  simp only [norm_sq_value ha, ← sq] at four
  rw [sd_eq, mean, ← four]
  obtain ⟨a, b⟩ := h
  generalize ∑ t, k t ^ 2 = M at *
  generalize ∑ t, polyMul k k t ^ 2 = V at *
  have a : (0 : ℝ) ≤ ρ.b ^ 2 - 60 * M := by exact_mod_cast a
  have b : (5490 : ℝ) ^ 2 * (V - M ^ 2) ≤ (100 * (ρ.b ^ 2 - 60 * M)) ^ 2 := by exact_mod_cast b
  have c : √(V / (S ^ 2) ^ 2 - (M / S ^ 2) ^ 2) ≤ 100 * (ρ.b ^ 2 - 60 * M) / 5490 / S ^ 2 := Real.sqrt_le_iff.2 ⟨by positivity, by
    rw [div_pow, div_pow, div_pow, ← sub_div]
    exact div_le_div_of_nonneg_right (by rw [le_div_iff₀ (by norm_num)]; linarith) (by positivity)⟩
  refine (add_le_add_right (mul_le_mul_of_nonneg_left c (by norm_num)) _).trans (le_of_eq ?_)
  field_simp; ring

/-! ## Self-adjoint elements by their first 128 coefficients -/
/-- The coefficient at a natural number. -/
def co (a : Elt) (k : ℕ) : ℝ := a (Fin.ofNat 256 k)
theorem co_val (a : Elt) (k : Fin 256) : co a k = a k := congrArg a (Fin.ext (Nat.mod_eq_of_lt k.isLt))
theorem co_back {a : Elt} (h : SelfAdjoint a) {t : ℕ} (h0 : 0 < t) (h1 : t < 256) : co a (256 - t) = -co a t := by
  have ne : Fin.ofNat 256 t ≠ 0 := fun e => by have := congrArg Fin.val e; simp at this; omega
  rw [co, co, ← h _ ne]
  refine congrArg a (Fin.ext ?_)
  rw [Fin.val_neg, if_neg ne]
  simp; omega
/-- A sum over all places, for terms that are equal at t and 256 - t and zero at 128. -/
theorem halves (f : ℕ → ℝ) (h : ∀ t, 0 < t → t < 128 → f (256 - t) = f t) (z : f 128 = 0) :
    ∑ k : Fin 256, f k = f 0 + 2 * ∑ t : Fin 128 with t ≠ 0, f t := by
  have e : ∑ t : Fin 128 with t ≠ 0, f t = ∑ t ∈ Ico 1 128, f t := by
    rw [← (show ({t | t ≠ 0} : Finset (Fin 128)).map Fin.valEmbedding = Ico 1 128 by decide +kernel), sum_map]; rfl
  rw [e, Fin.sum_univ_eq_sum_range, range_eq_Ico, ← sum_Ico_consecutive _ (show 0 ≤ 128 by norm_num) (show 128 ≤ 256 by norm_num),
    sum_eq_sum_Ico_succ_bot (show 0 < 128 by norm_num), sum_eq_sum_Ico_succ_bot (show 128 < 256 by norm_num), z,
    ← sum_Ico_reflect f 1 (show 128 ≤ 256 + 1 by norm_num), sum_congr rfl fun t ht => h t (mem_Ico.1 ht).1 (mem_Ico.1 ht).2]
  ring
theorem co_half {a : Elt} (h : SelfAdjoint a) : co a 128 = 0 := by
  have := co_back h (t := 128) (by norm_num) (by norm_num)
  norm_num at this; linarith
theorem squares {a : Elt} (h : SelfAdjoint a) : ∑ k, a k ^ 2 = a 0 ^ 2 + 2 * ∑ t : Fin 128 with t ≠ 0, co a t ^ 2 := by
  rw [← co_val a 0, Fin.val_zero, ← halves (fun t => co a t ^ 2) (fun t h0 h1 => by rw [co_back h h0 (by omega), neg_sq]) (by simp [co_half h])]
  simp only [co_val]
/-- Each root has a twin among the first 128. -/
theorem at_root (j : Fin 256) : ∃ z : Fin 128, ∀ {a : Elt}, SelfAdjoint a →
    (value a j).re = co a 0 + 2 * ∑ t : Fin 128 with t ≠ 0, co a t * Real.cos (Real.pi * t.val * (2 * z.val + 1) / 256) := by
  have re (k : ℕ) : (Glaze.root j ^ k).re = Real.cos (Real.pi * k * (2 * j + 1) / 256) := by
    rw [Glaze.root, ← Complex.exp_nat_mul, ← Complex.exp_ofReal_mul_I_re]
    congr 2; push_cast; ring
  have e {a : Elt} (h : SelfAdjoint a) : (value a j).re =
      co a 0 + 2 * ∑ t : Fin 128 with t ≠ 0, co a t * Real.cos (Real.pi * t.val * (2 * j + 1) / 256) := by
    have := halves (fun t => co a t * Real.cos (Real.pi * t * (2 * j + 1) / 256)) (fun t h0 h1 => by
      rw [co_back h h0 (by omega), Nat.cast_sub (by omega), show Real.pi * ((256 : ℕ) - t) * (2 * j + 1) / 256 =
        (j : ℕ) * (2 * Real.pi) + (Real.pi - Real.pi * t * (2 * j + 1) / 256) by push_cast; ring, add_comm,
        Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub]; ring) (by simp [co_half h])
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, mul_one] at this
    rw [← this, value, Complex.re_sum]
    exact sum_congr rfl fun k _ => by rw [Complex.re_ofReal_mul, re, co_val]
  by_cases c : j.val < 128
  · exact ⟨⟨j, c⟩, e⟩
  · refine ⟨⟨255 - j, by omega⟩, fun h => (e h).trans ?_⟩
    congr 2
    refine sum_congr rfl fun t _ => ?_
    rw [Nat.cast_sub (by omega), show Real.pi * t.val * (2 * ((255 : ℕ) - j) + 1) / 256 =
      (t : ℕ) * (2 * Real.pi) - Real.pi * t.val * (2 * j + 1) / 256 by push_cast; ring, Real.cos_nat_mul_two_pi_sub]
/-- An element with real values is self-adjoint. -/
theorem adjoint_of_real {a : Elt} {f : Fin 256 → ℝ} (h : ∀ j, value a j = f j) : SelfAdjoint a := by
  let b : Elt := fun k => if k = 0 then a 0 else -a (-k)
  have star (j) : value b j = (starRingEnd ℂ) (value a j) := by
    unfold value
    rw [map_sum, ← Equiv.sum_comp (Equiv.neg (Fin 256)) fun k => (b k : ℂ) * Glaze.root j ^ (k : ℕ)]
    refine sum_congr rfl fun k _ => ?_
    rw [map_mul, Complex.conj_ofReal, Equiv.neg_apply]
    by_cases hk : k = 0
    · subst hk; simp [b]
    · have k0 : k.val ≠ 0 := fun e => hk (Fin.ext e)
      have h1 : (-k).val + k.val = 256 := by have := k.2; rw [Fin.val_neg, if_neg hk]; omega
      have h2 : Glaze.root j ^ (-k).val * Glaze.root j ^ k.val = -1 := by rw [← pow_add, h1, root_pow]
      have h3 := conj_root_pow j k
      rw [show b (-k) = -a k by simp [b, hk]]
      push_cast
      linear_combination (-(a k : ℂ) * (starRingEnd ℂ) (Glaze.root j ^ k.val)) * h2 + ((a k : ℂ) * Glaze.root j ^ (-k).val) * h3
  have zero (j) : value (fun k => a k - b k) j = 0 := by
    have : value (fun k => a k - b k) j = value a j - value b j := by
      simp only [value, ← sum_sub_distrib]; exact sum_congr rfl fun k _ => by push_cast; ring
    rw [this, star, h, Complex.conj_ofReal, sub_self]
  have := avg_value_sq fun k => a k - b k
  simp only [zero, norm_zero, Glaze.avg, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, zero_div] at this
  intro m hm
  have e := (sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (a k - b k)).1 this.symm m (mem_univ _)
  have : a m = b m := by rwa [sq_eq_zero_iff, sub_eq_zero] at e
  rw [this]; simp [b, hm]
/-- The integer values at the roots, against the real ones, for coefficients within e. -/
theorem atRoot_near (p : Fin 128 → ℤ) (A : Fin 128 → ℝ) (e : ℝ) (h : ∀ t, |p t - A t| ≤ e) (z) :
    |(atRoot p z : ℝ) - 2 ^ 48 * (A 0 + 2 * ∑ t with t ≠ 0, A t * Real.cos (Real.pi * t.val * (2 * z.val + 1) / 256))| ≤
      19 * mass p + 2 ^ 48 * (255 * e) := by
  have one : |∑ t with t ≠ 0, ((p t : ℝ) * cosine t z - 2 ^ 48 * (A t * Real.cos (Real.pi * t.val * (2 * z.val + 1) / 256)))| ≤
      ∑ t with t ≠ 0, (19 * |(p t : ℝ)| + 2 ^ 48 * e) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht => by
    have a := cos_err t z
    have b := h t
    have c := Real.abs_cos_le_one (Real.pi * t.val * (2 * z.val + 1) / 256)
    generalize Real.cos (Real.pi * t.val * (2 * z.val + 1) / 256) = y at a c ⊢
    rw [show (p t : ℝ) * cosine t z - 2 ^ 48 * (A t * y) = p t * (cosine t z - 2 ^ 48 * y) + 2 ^ 48 * ((p t - A t) * y) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right a (abs_nonneg _)
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 48)]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (abs_nonneg _) c).trans b) (by norm_num))
  rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_rest, abs_le] at one
  have a := abs_le.1 (h 0)
  have b := abs_nonneg (p 0 : ℝ)
  rw [atRoot, mass, abs_le]
  push_cast
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at one
  constructor <;> linarith [one.1, one.2, a.1, a.2]

end Glaze.Game.Centred
