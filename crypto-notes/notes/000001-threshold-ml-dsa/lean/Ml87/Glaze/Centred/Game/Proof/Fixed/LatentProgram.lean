import Ml87.Glaze.Centred.Game.Proof.Fixed.Plan
import Ml87.Glaze.Centred.Game.Proof.Figures.Tables
import Ml87.Glaze.Centred.Pingo.Scores.Proof.Twist.Pair
-- A copy of `Glaze.Centred.Game.Proof.Fixed.LatentProgram` at the constants of ML-DSA-87.
/-! # Samplers in fixed point: direction, rotation and latent in integers -/
noncomputable section
namespace Glaze.Game.Fixed
namespace Latent
open Real Finset MeasureTheory ProbabilityTheory Spec
open Pingo.Scores.Twist (times_err tdiv_err lnf_err cossin_err root_err)
open scoped RealInnerProductSpace

/-! ## Rounding -/
theorem nearestUp_err (x : ℤ) {s : ℕ} (hs : 1 ≤ s) : |(nearestUp x s : ℝ) - x / 2 ^ s| ≤ 1 / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  have p : (0 : ℤ) < 2 ^ (k + 1) := by positivity
  have a := (Int.cast_le (R := ℝ)).2 (Int.ediv_mul_le (x + 2 ^ k) p.ne')
  have b := (Int.cast_lt (R := ℝ)).2 (Int.lt_ediv_add_one_mul_self (x + 2 ^ k) p)
  rw [nearestUp, Nat.add_sub_cancel]
  generalize (x + 2 ^ k) / 2 ^ (k + 1) = y at a b
  push_cast at a b
  have q : (0 : ℝ) < 2 ^ (k + 1) := by positivity
  rw [abs_le, le_sub_comm, sub_le_comm, div_le_iff₀ q, le_div_iff₀ q]
  rw [pow_succ] at *
  constructor <;> linarith
theorem nearest_err (x : ℤ) {s : ℕ} (hs : 1 ≤ s) : |(nearest x s : ℝ) - x / 2 ^ s| ≤ 1 / 2 := by
  have h := nearestUp_err |x| hs
  rw [show nearest x s = x.sign * nearestUp |x| s from rfl]
  rcases lt_trichotomy x 0 with k | rfl | k
  · rw [Int.sign_eq_neg_one_of_neg k, ← abs_neg]
    rw [abs_of_neg k] at h ⊢
    push_cast at h ⊢
    convert h using 2; ring
  · simp
  · rw [abs_of_pos k] at h ⊢
    rwa [Int.sign_eq_one_of_pos k, one_mul]

/-- An integer vector as a real one. -/
def real (z : Fin 257 → ℤ) : Vec 257 := WithLp.toLp 2 fun i => (z i : ℝ)
theorem at80_eq (g : Fin 257 → ℤ) : at80 g = (2 ^ 80 : ℝ)⁻¹ • real g := by
  ext i; simp only [at80, real, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]
theorem real_sq (z : Fin 257 → ℤ) : ‖real z‖ ^ 2 = ((∑ i, z i ^ 2 : ℤ) : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]; push_cast; rfl
theorem norm_le_of {x : Vec 257} {c : ℝ} (h : ∀ i, |x i| ≤ c) : ‖x‖ ≤ 16.04 * c := by
  have c0 := (abs_nonneg _).trans (h 0)
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [EuclideanSpace.real_norm_sq_eq]
  refine (sum_le_card_nsmul _ _ (c ^ 2) fun i _ => sq_le_sq' (abs_le.1 (h i)).1 (abs_le.1 (h i)).2).trans ?_
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  nlinarith [sq_nonneg c]
/-- A multiple of a vector, with each entry rounded. -/
theorem rounded_near {y z : Fin 257 → ℤ} {a : ℝ} (h : ∀ i, |(y i : ℝ) - a * z i| ≤ 1 / 2) : ‖real y - a • real z‖ ≤ 8.02 :=
  (norm_le_of (c := 1 / 2) h).trans (by norm_num)

/-! ## The rotation -/
theorem pair_le (x : Words) : |((pair x).1 : ℝ)| ≤ 11 * 2 ^ 48 ∧ |((pair x).2 : ℝ)| ≤ 11 * 2 ^ 48 := by
  have x1 := x.1.isLt
  have lg : (x.1.val + 1).log2 ≤ 64 := Nat.lt_succ_iff.1 ((Nat.log2_lt (by omega)).2 (by omega))
  have l := (abs_le.1 (lnf_err (x := x.1.val + 1) (by omega) lg)).1
  have m : -(64 * log 2) ≤ log ((x.1.val + 1 : ℕ) / 2 ^ 64 : ℝ) := by
    rw [log_div (by positivity) (by positivity), log_pow]
    have := log_natCast_nonneg (x.1.val + 1)
    push_cast at this ⊢
    linarith
  have n0 : (0 : ℝ) ≤ (x.1.val + 1).log2 := Nat.cast_nonneg _
  have b : ((-2 * lnf (x.1.val + 1) * 2 ^ 48 : ℤ) : ℝ) ≤ ((10 * 2 ^ 48) ^ 2 : ℤ) := by
    push_cast at *
    linarith [log_two_lt_d9]
  obtain ⟨r0, r1, -⟩ := root_err (-2 * lnf (x.1.val + 1) * 2 ^ 48)
  have r2 := (abs_le_of_sq_le_sq' (r1.trans (max_le (Int.cast_le.1 b) (by norm_num))) (by norm_num)).2
  obtain ⟨c, s⟩ := cossin_err (v := x.2.val / 2 ^ 16) (by have := x.2.isLt; omega)
  have key (c : ℤ) (y : ℝ) (hy : |y| ≤ 1) (h : |(c : ℝ) - 2 ^ 48 * y| ≤ 19) :
      |(Spec.times (-2 * lnf (x.1.val + 1) * 2 ^ 48).sqrt c : ℝ)| ≤ 11 * 2 ^ 48 := by
    have t := abs_le.1 (times_err (-2 * lnf (x.1.val + 1) * 2 ^ 48).sqrt c)
    generalize (-2 * lnf (x.1.val + 1) * 2 ^ 48).sqrt = r at *
    have r0 : (0 : ℝ) ≤ r := by exact_mod_cast r0
    have r2 : (r : ℝ) ≤ 10 * 2 ^ 48 := by exact_mod_cast r2
    have c1 : |(c : ℝ)| ≤ 2 ^ 48 + 19 := by
      rw [abs_le] at *
      constructor <;> linarith [h.1, h.2, hy.1, hy.2]
    have := mul_le_mul r2 c1 (abs_nonneg _) (by positivity)
    rw [← abs_of_nonneg r0, ← abs_mul, abs_le] at this
    rw [abs_le]
    constructor <;> linarith [t.1, t.2, this.1, this.2]
  exact ⟨key _ _ (abs_cos_le_one _) c, key _ _ (abs_sin_le_one _) s⟩
theorem vector_le (t : Fin 257) (w : Fin 129 → Words) (i : Fin 257) : |(vector t w i : ℝ)| ≤ 12 * 2 ^ 28 := by
  have key (g : ℤ) (h : |(g : ℝ)| ≤ 11 * 2 ^ 48) : |(((g + 2 ^ 19) / 2 ^ 20 : ℤ) : ℝ)| ≤ 12 * 2 ^ 28 := by
    have := nearestUp_err g (s := 20) (by norm_num)
    change |(nearestUp g 20 : ℝ)| ≤ _
    rw [abs_le] at *
    constructor <;> linarith [h.1, h.2, this.1, this.2]
  unfold vector
  dsimp only
  split_ifs
  exacts [key _ (pair_le _).1, key _ (pair_le _).2, by norm_num]
variable (ω : Fin 257 → Fin 129 → Words)
theorem sign_eq (t : Fin 257) : Spec.sign ω t = 1 ∨ Spec.sign ω t = -1 := by unfold Spec.sign; split_ifs <;> simp
theorem mirror_le (t : Fin 257) : ‖real (mirror ω t)‖ ≤ 386 * 2 ^ 28 := by
  have a : ‖real (vector t (ω t))‖ ≤ 16.04 * (12 * 2 ^ 28) := norm_le_of (vector_le t (ω t))
  have b : ((4 * ∑ i, vector t (ω t) i ^ 2 : ℤ) : ℝ) ≤ ((386 * 2 ^ 28 - 2) ^ 2 : ℤ) := by
    have := pow_le_pow_left₀ (norm_nonneg _) a 2
    rw [real_sq] at this
    push_cast at *
    linarith
  obtain ⟨r0, r1, -⟩ := root_err (4 * ∑ i, vector t (ω t) i ^ 2)
  have r2 := (abs_le_of_sq_le_sq' (r1.trans (max_le (Int.cast_le.1 b) (by norm_num))) (by norm_num)).2
  have e : real (mirror ω t) = real (vector t (ω t)) +
      EuclideanSpace.single t ((Spec.sign ω t * (((4 * ∑ i, vector t (ω t) i ^ 2).sqrt + 1) / 2) : ℤ) : ℝ) := by
    ext i
    simp only [real, mirror, PiLp.add_apply, PiLp.single_apply, Int.cast_add, Int.cast_ite, Int.cast_zero]
  generalize (4 * ∑ i, vector t (ω t) i ^ 2).sqrt = r at *
  have c : |Spec.sign ω t * ((r + 1) / 2)| ≤ 193 * 2 ^ 28 := by
    rcases sign_eq ω t with s | s <;> rw [s, abs_le] <;> omega
  have c : |((Spec.sign ω t * ((r + 1) / 2) : ℤ) : ℝ)| ≤ 193 * 2 ^ 28 := by exact_mod_cast c
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [PiLp.norm_single, Real.norm_eq_abs]
  linarith
theorem reflect_near (v z : Fin 257 → ℤ) (hv : ‖real v‖ ≤ 386 * 2 ^ 28) :
    ‖real (fun i => z i - nearestUp ((2 * (∑ l, v l * z l) * 2 ^ 40).tdiv (∑ l, v l ^ 2) * v i) 40) -
      (ℝ ∙ real v)ᗮ.reflection (real z)‖ ≤ 8.12 := by
  have d : ⟪real v, real z⟫ = ((∑ l, v l * z l : ℤ) : ℝ) := by
    rw [PiLp.inner_apply]; push_cast
    exact sum_congr rfl fun i _ => by simp [real, mul_comm]
  have m : (ℝ ∙ real v)ᗮ.reflection (real z) = real z - (2 * (⟪real v, real z⟫ / ‖real v‖ ^ 2)) • real v := by
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, neg_sub, mul_smul, two_smul, two_smul]
    simp
  rw [m, d, real_sq]
  have q0 : 0 ≤ ∑ l, v l ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  generalize ∑ l, v l * z l = D
  generalize ∑ l, v l ^ 2 = q at q0
  have c : |(((2 * D * 2 ^ 40).tdiv q : ℤ) : ℝ) / 2 ^ 40 - 2 * ((D : ℝ) / q)| ≤ 1 / 2 ^ 40 := by
    rcases q0.eq_or_lt with rfl | q1
    · simp
    have := abs_le.1 (tdiv_err (2 * D * 2 ^ 40) q q1)
    rw [show ((2 * D * 2 ^ 40 : ℤ) : ℝ) / q = D / q * 2 ^ 41 by push_cast; ring] at this
    rw [abs_le]
    constructor <;> linarith [this.1, this.2]
  generalize (2 * D * 2 ^ 40).tdiv q = a at c
  have r := rounded_near (y := fun i => nearestUp (a * v i) 40) (z := v) (a := a / 2 ^ 40) fun i => by
    have := nearestUp_err (a * v i) (s := 40) (by norm_num)
    rwa [Int.cast_mul, mul_div_right_comm] at this
  have e : real (fun i => z i - nearestUp (a * v i) 40) - (real z - (2 * ((D : ℝ) / q)) • real v) =
      -((real (fun i => nearestUp (a * v i) 40) - ((a : ℝ) / 2 ^ 40) • real v) + ((a : ℝ) / 2 ^ 40 - 2 * ((D : ℝ) / q)) • real v) := by
    ext i
    simp only [real, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, Int.cast_sub]
    ring
  rw [e, norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have := mul_le_mul c hv (norm_nonneg _) (by positivity)
  linarith
/-- The rotation in integers errs by at most 2,087 units of the last bit, for all words. -/
theorem turned_near (y : Fin 257 → ℤ) : ‖real (turned ω y) - exact ω (real y)‖ ≤ 2087 := by
  have key (l : List (Fin 257)) : ‖real (l.foldr (fun t z i => z i -
      nearestUp ((2 * (∑ l, mirror ω t l * z l) * 2 ^ 40).tdiv (∑ l, mirror ω t l ^ 2) * mirror ω t i) 40) fun i => -Spec.sign ω i * y i) -
      (l.foldr (fun t (O : Vec 257 ≃ₗᵢ[ℝ] Vec 257) => O.trans (ℝ ∙ real (mirror ω t))ᗮ.reflection)
        (.piLpCongrRight 2 fun t => if Spec.sign ω t = 1 then .neg ℝ else .refl ℝ ℝ)) (real y)‖ ≤ l.length * 8.12 := by
    induction l with
    | nil =>
      refine (norm_eq_zero.2 (sub_eq_zero.2 ?_)).trans_le (by simp)
      ext i
      rw [List.foldr_nil, List.foldr_nil, LinearIsometryEquiv.piLpCongrRight_apply]
      rcases sign_eq ω i with s | s <;> simp [real, s]
    | cons t l ih =>
      rw [List.foldr_cons, List.foldr_cons, List.length_cons, Nat.cast_succ, LinearIsometryEquiv.trans_apply]
      generalize l.foldr _ (fun i => -Spec.sign ω i * y i) = z at ih ⊢
      refine (norm_sub_le_norm_sub_add_norm_sub _ ((ℝ ∙ real (mirror ω t))ᗮ.reflection (real z)) _).trans ?_
      rw [← map_sub, LinearIsometryEquiv.norm_map]
      linarith [reflect_near (mirror ω t) z (mirror_le ω t)]
  have := key (List.finRange 257)
  rw [List.length_finRange] at this
  unfold turned exact
  generalize List.finRange 257 = l at this ⊢
  exact this.trans (by norm_num)

/-! ## The direction -/
theorem normalAt_le {x : Word 192} (h : x.Kept) : |normalAt x| ≤ 12 := by
  have small : exp (-72) ≤ 2⁻¹ ^ 96 := by
    rw [← exp_log (x := 2⁻¹ ^ 96) (by positivity), log_pow, log_inv]
    exact exp_le_exp.2 (by push_cast; linarith [log_two_lt_d9])
  have up := measure_ge_le_exp_mul_mgf (X := id) (μ := gaussianReal 0 1) (t := 12) 12 (by norm_num)
    (integrable_exp_mul_gaussianReal _)
  have down := measure_le_le_exp_mul_mgf (X := id) (μ := gaussianReal 0 1) (t := -12) (-12) (by norm_num)
    (integrable_exp_mul_gaussianReal _)
  rw [mgf_id_gaussianReal] at up down
  dsimp only at up down
  rw [← exp_add] at up down
  have up : (gaussianReal 0 1).real (Set.Ici 12) ≤ 2⁻¹ ^ 96 := up.trans (le_trans (le_of_eq (by norm_num)) small)
  have down : (gaussianReal 0 1).real (Set.Iic (-12)) ≤ 2⁻¹ ^ 96 := down.trans (le_trans (le_of_eq (by norm_num)) small)
  have k1 : (2 : ℝ) ^ 96 ≤ (x.val % 2 ^ 191 + 1 : ℕ) := by exact_mod_cast Nat.le_succ_of_le h
  have k2 : ((x.val % 2 ^ 191 + 1 : ℕ) : ℝ) ≤ 2 ^ 191 := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mod_lt x.val (show 0 < 2 ^ 191 by positivity))
  rw [normalAt, abs_mul, show |(if x.val < 2 ^ 191 then 1 else -1 : ℝ)| = 1 by split_ifs <;> simp, one_mul]
  generalize ((x.val % 2 ^ 191 + 1 : ℕ) : ℝ) = k at k1 k2
  have top : (12 : ℝ) ∈ {z | 1 - k / 2 ^ 192 ≤ (gaussianReal 0 1).real (Set.Iic z)} := by
    have := measureReal_mono (μ := gaussianReal 0 1) (Set.Ioi_subset_Ici_self (a := 12))
    rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic] at this
    rw [Set.mem_ofPred_eq]
    linarith
  have low : (-12 : ℝ) ∈ lowerBounds {z | 1 - k / 2 ^ 192 ≤ (gaussianReal 0 1).real (Set.Iic z)} := fun z hz => not_lt.1 fun c => by
    have := measureReal_mono (μ := gaussianReal 0 1) (Set.Iic_subset_Iic.2 c.le)
    rw [Set.mem_ofPred_eq] at hz
    linarith
  exact abs_le.2 ⟨le_csInf ⟨_, top⟩ low, csInf_le ⟨_, low⟩ top⟩
theorem unit_near {a b : Vec 257} (ha : 0 < ‖a‖) (hb : 0 < ‖b‖) : ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖a - b‖ / ‖b‖ := by
  rw [show ‖a‖⁻¹ • a - ‖b‖⁻¹ • b = (‖a‖⁻¹ - ‖b‖⁻¹) • a + ‖b‖⁻¹ • (a - b) by rw [sub_smul, smul_sub]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_inv, norm_norm, Real.norm_eq_abs, ← abs_norm a, ← abs_mul, abs_norm,
    show (‖a‖⁻¹ - ‖b‖⁻¹) * ‖a‖ = ‖b‖⁻¹ * (‖b‖ - ‖a‖) by field_simp, abs_mul, abs_inv, abs_norm, abs_sub_comm]
  have := mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le a b) (inv_pos.2 hb).le
  rw [div_eq_inv_mul]
  linarith
theorem direction_near {z : Fin 257 → ℤ} (lo : 2 ^ 80 ≤ ‖real z‖) (hi : ‖real z‖ ≤ 2 ^ 88) :
    ‖real (direction z) - (2 ^ 80 * ‖real z‖⁻¹) • real z‖ ≤ 8.03 := by
  obtain ⟨m0, m1, m2⟩ := root_err ((∑ i, z i ^ 2) * 2 ^ 64)
  rw [max_eq_left (mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))] at m1 m2
  have r := rounded_near (y := direction z) (z := z) (a := (2 ^ 232 / ((∑ i, z i ^ 2) * 2 ^ 64).sqrt : ℤ) / 2 ^ 120) fun i => by
    have := nearest_err (z i * (2 ^ 232 / ((∑ i, z i ^ 2) * 2 ^ 64).sqrt)) (s := 120) (by norm_num)
    rwa [Int.cast_mul, mul_div_assoc, mul_comm (z i : ℝ)] at this
  generalize ((∑ i, z i ^ 2) * 2 ^ 64).sqrt = m at *
  have e : (((∑ i, z i ^ 2) * 2 ^ 64 : ℤ) : ℝ) = (‖real z‖ * 2 ^ 32) ^ 2 := by rw [mul_pow, real_sq]; push_cast; ring
  have M0 : (0 : ℝ) ≤ m := by exact_mod_cast m0
  have n1 : (m : ℝ) ≤ ‖real z‖ * 2 ^ 32 := (abs_le_of_sq_le_sq' (by rw [← e]; exact_mod_cast m1) (by positivity)).2
  have n2 : ‖real z‖ * 2 ^ 32 ≤ (m : ℝ) + 1 := (abs_le_of_sq_le_sq' (by rw [← e]; exact_mod_cast m2.le) (by positivity)).2
  have M1 : (2 : ℝ) ^ 111 ≤ m := by linarith
  have m3 : 0 < m := by exact_mod_cast lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2 ^ 111) M1
  have v0 : (0 : ℝ) ≤ (2 ^ 232 / m : ℤ) := by exact_mod_cast Int.ediv_nonneg (by norm_num) m0
  have v1 := (Int.cast_le (R := ℝ)).2 (Int.ediv_mul_le (2 ^ 232) m3.ne')
  have v2 := (Int.cast_lt (R := ℝ)).2 (Int.lt_ediv_add_one_mul_self (2 ^ 232) m3)
  generalize (2 ^ 232 / m : ℤ) = v at *
  push_cast at v1 v2
  have a1 := mul_le_mul_of_nonneg_left n1 v0
  have a2 := mul_le_mul_of_nonneg_left n2 v0
  have a3 := mul_le_mul_of_nonneg_left M1 v0
  have n0 : 0 < ‖real z‖ := lt_of_lt_of_le (by norm_num) lo
  refine (norm_sub_le_norm_sub_add_norm_sub _ (((v : ℝ) / 2 ^ 120) • real z) _).trans ?_
  rw [← sub_smul, norm_smul, Real.norm_eq_abs, ← abs_norm (real z), ← abs_mul, abs_norm,
    show ((v : ℝ) / 2 ^ 120 - 2 ^ 80 * ‖real z‖⁻¹) * ‖real z‖ = v * ‖real z‖ / 2 ^ 120 - 2 ^ 80 by field_simp]
  have : |v * ‖real z‖ / 2 ^ 120 - 2 ^ 80| ≤ 0.01 := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

/-! ## The radius -/
theorem radiusAt_mem {s : ℕ} (h : s < 63) (u : Word 128) : 0 ≤ radiusAt s u ∧ radiusAt s u ≤ 23.6 := by
  have u0 : (0 : ℝ) ≤ u.val / 2 ^ 128 := by positivity
  have u1 : (u.val / 2 ^ 128 : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast u.isLt.le)
  have p := Prem.levelAt_pos h
  have a := mul_nonneg u0 p.le
  have b := mul_le_mul_of_nonneg_right u1 p.le
  have e := (Qty.endAt_mem (s := s + 1) h).2
  have c : (Qty.below (s + 1) : ℝ) ≤ 24162 := by
    exact_mod_cast (by decide +kernel : ∀ s < 63, Qty.below (s + 1) ≤ 24162) s h
  rw [radiusAt]
  generalize u.val / 2 ^ 128 * (levelAt (s + 1) - levelAt s) = y at a b
  have top : endAt (s + 1) ∈ {r | levelAt s + y ≤ (chiLaw 257).real (Set.Iic r)} := by
    rw [Set.mem_ofPred_eq, Prem.chi_Iic, (Prem.end_spec _).2]; linarith
  have low : (0 : ℝ) ∈ lowerBounds {r | levelAt s + y ≤ (chiLaw 257).real (Set.Iic r)} := fun r hr => not_lt.1 fun c => by
    rw [Set.mem_ofPred_eq, Prem.chi_Iic] at hr
    linarith [Pingo.Scores.Proof.tail_anti (n := 257) (by norm_num) c.le, Pingo.Scores.Proof.tail_zero (n := 257) (by norm_num),
      (Prem.levelAt_mem s).1]
  exact ⟨le_csInf ⟨_, top⟩ low, (csInf_le ⟨_, low⟩ top).trans (by linarith)⟩
end Latent
open Latent

theorem latentProgram : LatentProgram := by
  intro ρ σ sharp z long f
  have n6 := long.2
  have n0 : 0 < ‖normals z‖ := by linarith
  have one : ‖directionAt z‖ = 1 := by rw [directionAt, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0.ne']
  have scale (g : Fin 257 → ℤ) (v : Vec 257) : ‖at80 g - (2 ^ 80 : ℝ)⁻¹ • v‖ = (2 ^ 80 : ℝ)⁻¹ * ‖real g - v‖ := by
    rw [at80_eq, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  have dir : ‖at80 f - directionAt z‖ ≤ 2⁻¹ ^ 75 := by
    set w := fun t => σ.normal (z t)
    have a : ‖at80 w - normals z‖ ≤ 16.04 * 2⁻¹ ^ 78 := norm_le_of fun t => sharp.normal _ (long.1 t)
    have b : ‖normals z‖ ≤ 16.04 * 12 := norm_le_of fun t => normalAt_le (long.1 t)
    have c := abs_le.1 ((abs_norm_sub_norm_le _ _).trans a)
    have e : ‖at80 w‖ = (2 ^ 80 : ℝ)⁻¹ * ‖real w‖ := by rw [at80_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
    have d := direction_near (z := w) (by linarith [c.1]) (by linarith [c.2])
    have w0 : 0 < ‖at80 w‖ := by linarith [c.1]
    have u := (unit_near w0 n0).trans (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left a zero_le_two) (by norm_num) n6)
    have s := scale (Spec.direction w) ((2 ^ 80 * ‖real w‖⁻¹) • real w)
    rw [show (2 ^ 80 : ℝ)⁻¹ • (2 ^ 80 * ‖real w‖⁻¹) • real w = ‖at80 w‖⁻¹ • at80 w by
      rw [e, at80_eq, smul_smul, smul_smul, mul_inv, inv_inv, mul_comm]] at s
    refine (norm_sub_le_norm_sub_add_norm_sub (at80 (Spec.direction w)) (‖at80 w‖⁻¹ • at80 w) (‖normals z‖⁻¹ • normals z)).trans ?_
    linarith
  refine ⟨dir, fun ω s hs u => ?_⟩
  obtain ⟨r0, r1⟩ := radiusAt_mem hs u
  have rad := sharp.radius s hs u
  refine ⟨by rwa [norm_smul, LinearIsometryEquiv.norm_map, one, mul_one, Real.norm_of_nonneg r0], ?_⟩
  change ‖at80 (fun t => Spec.nearest (σ.radius s u * Spec.turned ω f t) 64) - _‖ ≤ _
  generalize σ.radius s u = R at rad
  generalize radiusAt s u = r at *
  generalize (show Fin 257 → ℤ from f) = f at *
  have a := scale (Spec.turned ω f) (Spec.exact ω (real f))
  rw [← map_smul, ← at80_eq] at a
  have b : ‖at80 (Spec.turned ω f) - Spec.exact ω (directionAt z)‖ ≤ 2119 * 2⁻¹ ^ 80 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Spec.exact ω (at80 f)) _).trans ?_
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    linarith [turned_near ω f]
  have c := norm_sub_norm_le (at80 (Spec.turned ω f)) (Spec.exact ω (directionAt z))
  rw [LinearIsometryEquiv.norm_map, one] at c
  generalize Spec.turned ω f = T at *
  have d := rounded_near (y := fun t => Spec.nearest (R * T t) 64) (z := T) (a := R / 2 ^ 64) fun t => by
    have := nearest_err (R * T t) (s := 64) (by norm_num)
    rwa [Int.cast_mul, mul_div_right_comm] at this
  have e := scale (fun t => Spec.nearest (R * T t) 64) (((R : ℝ) / 2 ^ 64) • real T)
  rw [smul_comm, ← at80_eq] at e
  refine (norm_sub_le_norm_sub_add_norm_sub _ (((R : ℝ) / 2 ^ 64) • at80 T) _).trans
    ((add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ (r • at80 T) _) _).trans ?_)
  rw [← sub_smul, ← smul_sub, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg r0]
  have p := mul_le_mul rad (show ‖at80 T‖ ≤ 1.001 by linarith) (norm_nonneg _) (by positivity)
  have q := mul_le_mul r1 b (norm_nonneg _) (by norm_num)
  linarith

end Glaze.Game.Fixed
