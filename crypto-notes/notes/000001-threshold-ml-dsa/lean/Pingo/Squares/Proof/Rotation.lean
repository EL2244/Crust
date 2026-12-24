import Pingo.Squares.Statement.Programs
import Pingo.Squares.Proof.Sizes
import Pingo.Relation.Proof.Scores

/-! # Reflections in integers: the computed rotation and the computed matrix -/
noncomputable section
namespace Pingo.Squares
open Finset Coin Relation
open scoped RealInnerProductSpace

variable {n : ℕ}

/-- The reflection of `y` that sends `a` to its negative. -/
def house (a y : Glaze.Vec n) : Glaze.Vec n := y - (2 * ⟪a, y⟫ / ‖a‖ ^ 2) • a

theorem reflection_eq (a y : Glaze.Vec n) : (ℝ ∙ a)ᗮ.reflection y = house a y := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, house, neg_sub, two_nsmul, ← add_smul]
  congr 2
  simp only [RCLike.ofReal_real_eq_id, id]; ring

theorem house_smul {c : ℝ} (hc : c ≠ 0) (a y : Glaze.Vec n) : house (c • a) y = house a y := by
  rw [house, house, real_inner_smul_left, norm_smul, smul_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  congr 2
  by_cases h : ‖a‖ = 0
  · simp [h]
  · field_simp

/-- Two reflections differ by at most twice the sine of the angle of their vectors. -/
theorem house_sub {a : Glaze.Vec n} (ha : a ≠ 0) (b y : Glaze.Vec n) : ‖house a y - house b y‖ ≤ 2 * ‖a - b‖ / ‖a‖ * ‖y‖ := by
  have a0 : 0 < ‖a‖ := norm_pos_iff.2 ha
  by_cases hb : b = 0
  · subst hb
    rw [show house 0 y = y by simp [house], sub_zero, mul_div_assoc, div_self a0.ne', mul_one, two_mul]
    exact (norm_sub_le _ _).trans_eq (by rw [← reflection_eq, LinearIsometryEquiv.norm_map])
  have b0 : 0 < ‖b‖ := norm_pos_iff.2 hb
  obtain ⟨A, hA⟩ : ∃ A, A = ‖a‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ‖b‖ ^ 2 := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA]; positivity
  have B0 : 0 < B := by rw [hB]; positivity
  have comb : ∀ s t : ℝ, ‖s • a + t • b‖ ^ 2 = s ^ 2 * A + 2 * s * t * ⟪a, b⟫ + t ^ 2 * B := fun s t => by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, hA, hB]; ring
  set p := ⟪a, y⟫
  set q := ⟪b, y⟫
  set g := ⟪a, b⟫
  obtain ⟨S, hS⟩ : ∃ S, S = p ^ 2 / A + q ^ 2 / B - 2 * p * q * g / (A * B) := ⟨_, rfl⟩
  have h1 : ‖house a y - house b y‖ ^ 2 = 4 * S := by
    rw [show house a y - house b y = (-(2 * p / A)) • a + (2 * q / B) • b by
      rw [house, house, ← hA, ← hB, neg_smul]; abel, comb, hS]
    field_simp; ring
  have h2 := real_inner_mul_inner_self_le (((p * B - g * q) / (A * B)) • a + ((q * A - g * p) / (A * B)) • b) y
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, comb, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    show (p * B - g * q) / (A * B) * p + (q * A - g * p) / (A * B) * q = S by rw [hS]; field_simp; ring,
    show ((p * B - g * q) / (A * B)) ^ 2 * A + 2 * ((p * B - g * q) / (A * B)) * ((q * A - g * p) / (A * B)) * g +
      ((q * A - g * p) / (A * B)) ^ 2 * B = (1 - g ^ 2 / (A * B)) * S by rw [hS]; field_simp; ring] at h2
  have h3 : 1 - g ^ 2 / (A * B) ≤ ‖a - b‖ ^ 2 / A := by
    rw [norm_sub_sq_real, ← hA, ← hB, le_div_iff₀ A0, show (1 - g ^ 2 / (A * B)) * A = A - 2 * g + B - (g - B) ^ 2 / B by
      field_simp; ring]
    exact sub_le_self _ (by positivity)
  have h4 : S ≤ ‖a - b‖ ^ 2 / A * ‖y‖ ^ 2 := by
    rcases le_or_gt S 0 with h | h
    · exact h.trans (by positivity)
    · refine le_of_mul_le_mul_right (h2.trans ?_) h
      rw [mul_right_comm]; gcongr
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [h1, mul_pow, div_pow, mul_pow, ← hA, mul_div_assoc, mul_assoc]
  linarith

theorem norm_real_sq (v : Fin n → ℤ) : ‖real v‖ ^ 2 = (∑ i, v i ^ 2 : ℤ) := by
  rw [EuclideanSpace.real_norm_sq_eq]; push_cast; rfl

/-- One reflection in integers errs by a part along its vector and by a rounding. -/
theorem step_near (k : ℕ) (w y : Fin n → ℤ) : ∃ (δ : ℝ) (ρ : Fin n → ℝ), |δ| ≤ 1 ∧ (∀ i, |ρ i| ≤ if w i = 0 then 0 else 1 / 2) ∧
    real (fun i => y i - ((2 ^ (k + 2) * ∑ j, w j * y j).tdiv (∑ j, w j ^ 2) * w i + 2 ^ k) / 2 ^ (k + 1)) =
      house (real w) (real y) + (δ / 2 ^ (k + 1)) • real w + WithLp.toLp 2 ρ := by
  set a := 2 ^ (k + 2) * ∑ j, w j * y j with ha
  set b := ∑ j, w j ^ 2 with hb
  have b0 : 0 ≤ b := sum_nonneg fun _ _ => sq_nonneg _
  have p0 : (0 : ℤ) < 2 ^ (k + 1) := by positivity
  refine ⟨(a : ℝ) / b - a.tdiv b, fun i => (a.tdiv b * w i : ℝ) / 2 ^ (k + 1) - ((a.tdiv b * w i + 2 ^ k) / 2 ^ (k + 1) : ℤ), ?_,
    fun i => ?_, ?_⟩
  · rcases b0.eq_or_lt with h | h
    · simp [← h]
    · have hR : (0 : ℝ) < b := by exact_mod_cast h
      have h1 : (a : ℝ) / b - a.tdiv b = (a.tmod b : ℤ) / b := by
        rw [eq_div_iff hR.ne', sub_mul, div_mul_cancel₀ _ hR.ne', Int.tmod_def]; push_cast; ring
      rw [h1, abs_div, abs_of_pos hR, div_le_one hR]
      have : (a.tmod b).natAbs < b.natAbs := by rw [Int.natAbs_tmod]; exact Nat.mod_lt _ (by omega)
      exact_mod_cast (by rw [abs_le]; omega : |a.tmod b| ≤ b)
  · beta_reduce
    split_ifs with h
    · rw [h, mul_zero, zero_add, Int.ediv_eq_zero_of_lt (by positivity) (pow_lt_pow_right₀ one_lt_two k.lt_succ_self)]; simp
    · generalize a.tdiv b = c
      have h1 : (((c * w i + 2 ^ k) / 2 ^ (k + 1) : ℤ) : ℝ) * 2 ^ (k + 1) ≤ c * w i + 2 ^ k := by
        exact_mod_cast Int.ediv_mul_le _ p0.ne'
      have h2 : (c * w i + 2 ^ k : ℝ) ≤ (((c * w i + 2 ^ k) / 2 ^ (k + 1) : ℤ) + 1) * 2 ^ (k + 1) := by
        exact_mod_cast (Int.lt_ediv_add_one_mul_self _ p0).le
      have h3 : (0 : ℝ) < 2 ^ k := by positivity
      rw [abs_le, neg_le_sub_iff_le_add', sub_le_iff_le_add', ← sub_le_iff_le_add', le_div_iff₀ (by positivity),
        div_le_iff₀ (by positivity)]
      have h4 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
      constructor <;> linarith
  · ext i
    have e : ⟪real w, real y⟫ = (∑ j, w j * y j : ℤ) := by rw [inner_eq]; push_cast; rfl
    simp only [house, e, norm_real_sq, ← hb, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    simp only [real]
    rw [Int.cast_sub, ha, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    field_simp; ring

theorem norm_le_card {s : Finset (Fin n)} {ρ : Fin n → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |ρ i| ≤ if i ∈ s then c else 0) :
    ‖(WithLp.toLp 2 ρ : Glaze.Vec n)‖ ≤ √(#s) * c := by
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← nsmul_eq_mul, ← sum_const, ← sum_ite_mem_eq s]
  refine sum_le_sum fun i _ => ?_
  have := pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  rw [sq_abs] at this
  split_ifs at this ⊢ <;> simpa using this

namespace Vectors
variable (T : Vectors)

theorem sign_mul (t : Fin 257) : 0 ≤ T.sign t * T.part t t ∧ T.sign t ^ 2 = 1 := by
  unfold sign part; rw [if_pos le_rfl]; split_ifs <;> omega

theorem square_nonneg (t : Fin 257) : 0 ≤ T.square t := sum_nonneg fun _ _ => sq_nonneg _

theorem mirror_low {t i : Fin 257} (h : ¬t ≤ i) : T.mirror t i = 0 := by
  rw [mirror, part, if_neg h, if_neg fun e => h e.ge, add_zero]

theorem eighth_low {t i : Fin 257} (h : ¬t ≤ i) : T.eighth t i = 0 := by rw [eighth, T.mirror_low h]; rfl

/-- The rounded norm. -/
def height (t : Fin 257) : ℤ := (isqrt (4 * T.square t) + 1) / 2

theorem height_mem (t : Fin 257) : 0 ≤ T.height t ∧ T.square t - T.height t ≤ T.height t ^ 2 ∧
    (T.height t : ℝ) ≤ √(T.square t) + 1 / 2 := by
  have h0 : 0 ≤ 4 * T.square t := by have := T.square_nonneg t; omega
  have h1 := isqrt_nonneg (4 * T.square t)
  have h2 := lt_isqrt_succ_sq h0
  have h3 : isqrt (4 * T.square t) + 1 ≤ 2 * T.height t + 1 := by unfold height; omega
  have h4 := pow_le_pow_left₀ (by omega) h3 2
  refine ⟨by unfold height; omega, by nlinarith, ?_⟩
  have h5 : (isqrt (4 * T.square t) : ℝ) / 2 ≤ √(T.square t) := Real.le_sqrt_of_sq_le (by
    rw [div_pow, div_le_iff₀ (by norm_num)]; exact_mod_cast (by have := isqrt_sq_le h0; omega : _ ≤ T.square t * 2 ^ 2))
  have h6 : (2 * T.height t : ℝ) ≤ isqrt (4 * T.square t) + 1 := by exact_mod_cast (by unfold height; omega)
  linarith

theorem mirror_sq (t : Fin 257) :
    ∑ i, T.mirror t i ^ 2 = T.square t + 2 * (T.sign t * T.part t t) * T.height t + T.height t ^ 2 := by
  have : ∀ i, T.mirror t i ^ 2 = T.part t i ^ 2 +
      if i = t then 2 * (T.sign t * T.part t t) * T.height t + T.sign t ^ 2 * T.height t ^ 2 else 0 := fun i => by
    rw [mirror, ← height]; split_ifs with h
    · rw [h]; ring
    · ring
  simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, if_true, (T.sign_mul t).2, square]; ring

theorem norm_mirror_le (t : Fin 257) : ‖real (T.mirror t)‖ ≤ 2 * √(T.square t) + 1 / 2 := by
  obtain ⟨h0, -, h1⟩ := T.height_mem t
  have s0 : (0 : ℝ) ≤ T.square t := by exact_mod_cast T.square_nonneg t
  have h2 : ((T.sign t * T.part t t : ℤ) : ℝ) ≤ √(T.square t) := Real.le_sqrt_of_sq_le (by
    have := sq_le_sum (T.part t) t
    exact_mod_cast (by rw [mul_pow, (T.sign_mul t).2, one_mul]; exact this : (T.sign t * T.part t t) ^ 2 ≤ T.square t))
  have h3 : (0 : ℝ) ≤ T.height t := by exact_mod_cast h0
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [norm_real_sq, mirror_sq, Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  have h4 := Real.sq_sqrt s0
  have h5 := Real.sqrt_nonneg (T.square t : ℝ)
  have h6 := mul_le_mul h2 h1 h3 h5
  have h7 := pow_le_pow_left₀ h3 h1 2
  nlinarith

theorem card_from (t : Fin 257) : (#(Ici t) : ℝ) = 257 - t.val := by
  rw [Fin.card_Ici, Nat.cast_sub t.2.le]; rfl

theorem le_norm_mirror (h : T.Long) (t : Fin 257) : 1.4142 * 2 ^ 27 * √(#(Ici t)) ≤ ‖real (T.mirror t)‖ := by
  obtain ⟨h0, h1, -⟩ := T.height_mem t
  have h2 := h t
  have h3 := mul_nonneg (T.sign_mul t).1 h0
  have h4 := t.2
  have h5 : 2 ^ 17 * T.height t ≤ T.square t + 2 ^ 40 := by
    have a0 : 0 ≤ 4 * T.square t := by have := T.square_nonneg t; omega
    have a1 := isqrt_sq_le a0
    have a2 : 2 * T.height t - 1 ≤ isqrt (4 * T.square t) := by unfold height; omega
    nlinarith [sq_nonneg (isqrt (4 * T.square t) - 2 ^ 18)]
  refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
  have h6 : (2 ^ 18 - 2) * 2 ^ 37 * (257 - t.val : ℤ) ≤ ∑ i, T.mirror t i ^ 2 := by
    rw [mirror_sq, mul_assoc 2]; omega
  have h7 : ((2 ^ 18 - 2) * 2 ^ 37 * (257 - t.val) : ℝ) ≤ (∑ i, T.mirror t i ^ 2 : ℤ) := by exact_mod_cast h6
  have h8 : (0 : ℝ) ≤ 257 - t.val := by rw [← card_from]; positivity
  rw [norm_real_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), card_from]
  refine le_trans (mul_le_mul_of_nonneg_right (by norm_num) h8) h7

theorem eighth_near (t : Fin 257) : ‖real (T.mirror t) - (8 : ℝ) • real (T.eighth t)‖ ≤ √(#(Ici t)) * 4 :=
  norm_le_card (ρ := fun i => (T.mirror t i : ℝ) - 8 * T.eighth t i) (by norm_num) fun i => by
    split_ifs with h
    · exact_mod_cast (by unfold eighth; rw [abs_le]; omega : |T.mirror t i - 8 * T.eighth t i| ≤ 4)
    · rw [T.mirror_low (mem_Ici.not.1 h), T.eighth_low (mem_Ici.not.1 h)]; simp

/-- The signs. -/
def signs : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257 := .piLpCongrRight 2 fun t => if T.sign t = 1 then .neg ℝ else .refl ℝ ℝ

theorem signs_apply (v : Glaze.Vec 257) (i : Fin 257) : T.signs v i = -T.sign i * v i := by
  show (if T.sign i = 1 then LinearIsometryEquiv.neg ℝ else .refl ℝ ℝ) (v i) = _
  unfold sign; split_ifs <;> simp_all

/-- The signs, then the exact reflections in the vectors `w t` along a list. -/
def along (w : Fin 257 → Fin 257 → ℤ) (l : List (Fin 257)) : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257 :=
  l.foldr (fun t O => O.trans (ℝ ∙ real (w t))ᗮ.reflection) T.signs

theorem along_cons (w : Fin 257 → Fin 257 → ℤ) (t : Fin 257) (l : List (Fin 257)) (v : Glaze.Vec 257) :
    T.along w (t :: l) v = house (real (w t)) (T.along w l v) := by
  rw [along, List.foldr_cons, LinearIsometryEquiv.trans_apply, reflection_eq, along]

theorem turn_eq : T.turn = T.along T.mirror (List.finRange 257) := by rw [turn, along, signs]

theorem house_dist (a y y' : Glaze.Vec n) : ‖house a y - house a y'‖ = ‖y - y'‖ := by
  rw [← reflection_eq, ← reflection_eq, ← map_sub, LinearIsometryEquiv.norm_map]

/-- The step from `v_t` to `w_t`. -/
theorem along_near (h : T.Long) (l : List (Fin 257)) (v : Glaze.Vec 257) :
    ‖T.along T.mirror l v - T.along T.eighth l v‖ ≤ l.length * (8 / (1.4142 * 2 ^ 27)) * ‖v‖ := by
  induction l with
  | nil => simp [along]
  | cons t l ih =>
    have h1 := T.le_norm_mirror h t
    have m0 : 0 < √(#(Ici t) : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast card_pos.2 ⟨t, mem_Ici.2 le_rfl⟩)
    have h2 : 0 < ‖real (T.mirror t)‖ := lt_of_lt_of_le (by positivity) h1
    have h3 := house_sub (norm_pos_iff.1 h2) ((8 : ℝ) • real (T.eighth t)) (T.along T.mirror l v)
    rw [house_smul (by norm_num), LinearIsometryEquiv.norm_map] at h3
    have h4 : 2 * ‖real (T.mirror t) - (8 : ℝ) • real (T.eighth t)‖ / ‖real (T.mirror t)‖ ≤ 8 / (1.4142 * 2 ^ 27) := by
      rw [div_le_div_iff₀ h2 (by norm_num)]
      nlinarith [T.eighth_near t]
    rw [along_cons, along_cons, List.length_cons, Nat.cast_succ]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (house (real (T.eighth t)) (T.along T.mirror l v)) _).trans ?_
    rw [house_dist]
    nlinarith [mul_le_mul_of_nonneg_right h4 (norm_nonneg v)]

/-- The columns after the reflections along a list. -/
def columns (l : List (Fin 257)) (j : Fin 257) : Fin 257 → ℤ :=
  l.foldr (fun t col => if t ≤ j then T.reflect t col else col) fun i => if i = j then -T.sign j * 2 ^ 40 else 0

/-- A matrix at 40 bits, given by its columns, applied to a vector. -/
def act (C : Fin 257 → Fin 257 → ℤ) (v : Glaze.Vec 257) : Glaze.Vec 257 := ∑ j, (v j / 2 ^ 40) • real (C j)

theorem column_eq : T.column = T.columns (List.finRange 257) := funext fun j => by rw [column, columns]

theorem columns_low {l : List (Fin 257)} {j : Fin 257} (h : ∀ t ∈ l, j < t) : T.columns l j = T.columns [] j := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [← ih fun t ht => h t (List.mem_cons_of_mem _ ht)]
    exact if_neg (h t List.mem_cons_self).not_ge

/-- The error of one reflection of all columns. -/
def slip (t : Fin 257) : ℝ := ‖real (T.eighth t)‖ * √(#(Ici t)) / 2 ^ 60 + #(Ici t) / 2 ^ 41

theorem columns_near (l : List (Fin 257)) (hl : l.Pairwise (· < ·)) (v : Glaze.Vec 257) :
    ‖act (T.columns l) v - T.along T.eighth l v‖ ≤ (l.map T.slip).sum * ‖v‖ := by
  induction l with
  | nil =>
    have : act (T.columns []) v = T.signs v := by
      ext i
      simp only [act, columns, List.foldr_nil, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, real, smul_eq_mul,
        signs_apply]
      rw [sum_eq_single i (fun j _ hj => by rw [if_neg hj.symm]; simp) (by simp), if_pos rfl]
      push_cast; ring
    simp [this, along]
  | cons t l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hl
    choose δ ρ hδ hρ e using fun j => step_near 19 (T.eighth t) (T.columns l j)
    have cs : ∀ (f : Fin 257 → ℝ) (c : ℝ), 0 ≤ c → (∀ j, |f j| ≤ c) →
        |∑ j, v j * if t ≤ j then f j else 0| ≤ ‖v‖ * (√(#(Ici t)) * c) := fun f c hc hf => by
      have := abs_real_inner_le_norm v (WithLp.toLp 2 fun j => if t ≤ j then f j else 0)
      rw [inner_eq] at this
      refine this.trans (mul_le_mul_of_nonneg_left (norm_le_card hc fun j => ?_) (norm_nonneg v))
      simp only [mem_Ici]; split_ifs
      exacts [hf j, abs_zero.le]
    have key : act (T.columns (t :: l)) v = house (real (T.eighth t)) (act (T.columns l) v) +
        ((∑ j, v j * if t ≤ j then δ j else 0) / 2 ^ 60) • real (T.eighth t) +
        WithLp.toLp 2 fun i => (∑ j, v j * if t ≤ j then ρ j i else 0) / 2 ^ 40 := by
      have col : ∀ j, real (T.columns (t :: l) j) = house (real (T.eighth t)) (real (T.columns l j)) +
          ((if t ≤ j then δ j else 0) / 2 ^ 20) • real (T.eighth t) + WithLp.toLp 2 fun i => if t ≤ j then ρ j i else 0 := fun j => by
        show real (if t ≤ j then T.reflect t (T.columns l j) else T.columns l j) = _
        split_ifs with hj
        · exact e j
        · have : ⟪real (T.eighth t), real (T.columns l j)⟫ = 0 := by
            rw [T.columns_low fun s hs => (not_le.1 hj).trans (h1 s hs), inner_eq]
            refine sum_eq_zero fun i _ => ?_
            by_cases hi : i = j
            · simp [real, hi, T.eighth_low hj]
            · simp [real, columns, hi]
          rw [house, this]
          ext i; simp
      simp only [act, col, smul_add, sum_add_distrib, ← reflection_eq, map_sum, map_smul, smul_smul, ← sum_smul, sum_div]
      congr 2
      · exact congrArg (· • _) (sum_congr rfl fun j _ => by ring)
      · ext i
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact sum_congr rfl fun j _ => by ring
    have n1 : ‖((∑ j, v j * if t ≤ j then δ j else 0) / 2 ^ 60) • real (T.eighth t)‖ ≤
        ‖real (T.eighth t)‖ * √(#(Ici t)) / 2 ^ 60 * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 60)]
      refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (cs δ 1 zero_le_one hδ) (by positivity))
        (norm_nonneg _)).trans_eq (by ring)
    have n2 : ‖(WithLp.toLp 2 fun i => (∑ j, v j * if t ≤ j then ρ j i else 0) / 2 ^ 40 : Glaze.Vec 257)‖ ≤
        #(Ici t) / 2 ^ 41 * ‖v‖ := by
      refine (norm_le_card (s := Ici t) (c := ‖v‖ * (√(#(Ici t)) * (1 / 2)) / 2 ^ 40) (by positivity) fun i => ?_).trans_eq ?_
      · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 40)]
        split_ifs with hi
        · exact div_le_div_of_nonneg_right (cs (ρ · i) _ (by norm_num) fun j => (hρ j i).trans (by split_ifs <;> norm_num))
            (by positivity)
        · have := cs (ρ · i) 0 le_rfl fun j => (hρ j i).trans_eq (if_pos (T.eighth_low (mem_Ici.not.1 hi)))
          exact div_nonpos_of_nonpos_of_nonneg (by simpa using this) (by positivity)
      · rw [show √(#(Ici t) : ℝ) * (‖v‖ * (√(#(Ici t)) * (1 / 2)) / 2 ^ 40) = √(#(Ici t)) ^ 2 / 2 ^ 41 * ‖v‖ by ring,
          Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [key, along_cons, List.map_cons, List.sum_cons, add_sub_right_comm, add_sub_right_comm]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [house_dist, slip]
    linarith [ih h2]

theorem slip_le (t : Fin 257) {c : ℝ} (hc : 0 < c) :
    T.slip t ≤ ((c * T.square t + #(Ici t) / c) / 8 + #(Ici t)) / 2 ^ 60 + #(Ici t) / 2 ^ 41 := by
  have h1 := norm_sub_norm_le ((8 : ℝ) • real (T.eighth t)) (real (T.mirror t))
  rw [norm_smul, norm_sub_rev, Real.norm_ofNat] at h1
  have h2 := T.eighth_near t
  have h3 := T.norm_mirror_le t
  have m1 : (1 : ℝ) ≤ #(Ici t) := by exact_mod_cast card_pos.2 ⟨t, mem_Ici.2 le_rfl⟩
  have m2 := Real.sq_sqrt (zero_le_one.trans m1)
  have m3 : 1 ≤ √(#(Ici t) : ℝ) := Real.one_le_sqrt.2 m1
  have s0 : (0 : ℝ) ≤ T.square t := by exact_mod_cast T.square_nonneg t
  have s1 := Real.sq_sqrt s0
  have am : 2 * (√(T.square t) * √(#(Ici t) : ℝ)) ≤ c * T.square t + #(Ici t) / c := by
    rw [← sub_nonneg, show c * T.square t + #(Ici t) / c - 2 * (√(T.square t) * √(#(Ici t) : ℝ)) =
      (c * √(T.square t) - √(#(Ici t) : ℝ)) ^ 2 / c by rw [sub_sq, mul_pow, s1, m2]; field_simp; ring]
    positivity
  have h4 := mul_le_mul_of_nonneg_right (show ‖real (T.eighth t)‖ ≤ √(T.square t) / 4 + 1 / 16 + √(#(Ici t) : ℝ) / 2 by linarith)
    (zero_le_one.trans m3)
  unfold slip
  gcongr
  nlinarith

/-- `O°` lies near the product of the exact reflections in the `w_t`, for each bound `S` on the sum of the squared norms. -/
theorem column_near {S c : ℝ} (hS : (∑ t, T.square t : ℤ) ≤ S) (hc : 0 < c) (v : Glaze.Vec 257) :
    ‖act T.column v - T.along T.eighth (List.finRange 257) v‖ ≤
      (((c * S + 33153 / c) / 8 + 33153) / 2 ^ 60 + 33153 / 2 ^ 41) * ‖v‖ := by
  rw [column_eq]
  refine (T.columns_near _ (List.pairwise_lt_finRange 257) v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
  rw [← Fin.sum_univ_def]
  refine (sum_le_sum fun t _ => T.slip_le t hc).trans ?_
  have m : ∑ t : Fin 257, (#(Ici t) : ℝ) = 33153 := by
    simp only [Fin.card_Ici]
    exact_mod_cast (by decide +kernel : ∑ t : Fin 257, (257 - t.val) = 33153)
  simp only [sum_add_distrib, ← sum_div, ← mul_sum, m]
  push_cast at hS
  gcongr

theorem act_eq (C : Fin 257 → Fin 257 → ℤ) (v : Glaze.Vec 257) :
    (WithLp.toLp 2 fun i => ∑ j, (C j i : ℝ) / 2 ^ 40 * v j) = act C v := by
  ext i
  simp only [act, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, real, smul_eq_mul]
  exact sum_congr rfl fun j _ => by ring

/-- Line 3 of `Latent` errs by at most ten units in each step. -/
theorem turned_near (h : ¬T.Void) (hat : Fin 257 → ℤ) : ‖real (T.turned hat) - T.turn (real hat)‖ ≤ 2570 := by
  have key : ∀ l : List (Fin 257), ‖real (l.foldr (fun t y i =>
      y i - ((2 ^ 41 * ∑ j, T.mirror t j * y j).tdiv (∑ j, T.mirror t j ^ 2) * T.mirror t i + 2 ^ 39) / 2 ^ 40)
      fun i => -T.sign i * hat i) - T.along T.mirror l (real hat)‖ ≤ l.length * 10 := by
    intro l
    induction l with
    | nil =>
      have : real (fun i => -T.sign i * hat i) = T.signs (real hat) := by ext i; rw [signs_apply]; simp [real]
      rw [List.foldr_nil, this]; simp [along]
    | cons t l ih =>
      rw [List.foldr_cons, along_cons, List.length_cons, Nat.cast_succ]
      generalize l.foldr _ _ = y at *
      obtain ⟨δ, ρ, hδ, hρ, e⟩ := step_near 39 (T.mirror t) y
      have n0 : √(T.square t : ℝ) ≤ 2 ^ 36 := Real.sqrt_le_iff.2 ⟨by positivity, by
        have := single_le_sum (f := T.square) (fun t _ => T.square_nonneg t) (mem_univ t)
        exact_mod_cast (by unfold Void at h; omega : T.square t ≤ (2 ^ 36) ^ 2)⟩
      have n1 : ‖(δ / 2 ^ (39 + 1)) • real (T.mirror t)‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (39 + 1))]
        have := mul_le_mul (div_le_div_of_nonneg_right hδ (by positivity : (0 : ℝ) ≤ 2 ^ (39 + 1)))
          ((T.norm_mirror_le t).trans (show _ ≤ (2 : ℝ) ^ 40 by linarith)) (norm_nonneg _) (by positivity)
        exact this.trans (by norm_num)
      have n2 := norm_le_card (s := univ) (ρ := ρ) (c := 1 / 2) (by norm_num) fun i => by
        rw [if_pos (mem_univ i)]; exact (hρ i).trans (by split_ifs <;> norm_num)
      have n3 : √(#(univ : Finset (Fin 257)) : ℝ) ≤ 17 := Real.sqrt_le_iff.2 ⟨by norm_num, by simp; norm_num⟩
      refine (congrArg (fun z => ‖z - _‖) e).trans_le ?_
      rw [add_sub_right_comm, add_sub_right_comm]
      refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
      rw [house_dist]
      linarith
  rw [turn_eq, turned]
  exact (key _).trans_eq (by rw [List.length_finRange]; norm_num)
end Vectors

theorem matrixNear_proof : MatrixNear := by
  intro T hl hv
  have key : ∀ v : Glaze.Vec 257, ‖(WithLp.toLp 2 fun i => ∑ j, (T.column j i : ℝ) / 2 ^ 40 * v j) - T.turn v‖ ≤
      13 / 10 ^ 6 * ‖v‖ := fun v => by
    have h1 := T.column_near (S := 37600 * 2 ^ 56) (c := 0.939 / 2 ^ 28) (by exact_mod_cast (not_le.1 hv).le) (by positivity) v
    have h2 := T.along_near hl (List.finRange 257) v
    rw [List.length_finRange, norm_sub_rev] at h2
    rw [Vectors.act_eq, T.turn_eq]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1 h2).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg v)
  refine ⟨fun v => (key v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)), fun v => ?_⟩
  · refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) ?_
    rw [← Real.rpow_natCast (2 ^ _), ← Real.rpow_mul (by norm_num), show (-16.2 : ℝ) * (5 : ℕ) = ((-81 : ℤ) : ℝ) by norm_num,
      Real.rpow_intCast]
    norm_num
  · refine (rounded_holds (1 / 2) _ T.matrix (fun i j => (T.column j i : ℝ) / 2 ^ 40) T.turn (fun i j => ?_) key v).trans
      (mul_le_mul_of_nonneg_right (by norm_num [close]) (norm_nonneg v))
    have h1 : ((2 ^ 16 * T.matrix i j : ℤ) : ℝ) ≤ (T.column j i + 2 ^ 15 : ℤ) := by
      exact_mod_cast (by unfold Vectors.matrix; omega : 2 ^ 16 * T.matrix i j ≤ T.column j i + 2 ^ 15)
    have h2 : ((T.column j i - 2 ^ 15 : ℤ) : ℝ) ≤ (2 ^ 16 * T.matrix i j : ℤ) := by
      exact_mod_cast (by unfold Vectors.matrix; omega : T.column j i - 2 ^ 15 ≤ 2 ^ 16 * T.matrix i j)
    push_cast at h1 h2
    rw [abs_le]; constructor <;> linarith

end Pingo.Squares
