import Glaze.Game.Proof.Line.ChainStart
/-! # The chain of reflections -/
noncomputable section
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open Real Classical JointTest Heavy Pingo.Scores
open Finset hiding image
open scoped RealInnerProductSpace
namespace Chain

variable {t : Fin 257}

theorem placed_near {Y : Ints 258} {y : Normals} {η : ℝ} (h : ∀ k, |Y k / S - y k| ≤ η) : ‖real (placedBy t Y) - placed t y‖ ≤ 17 * η :=
  norm_le fun i => by
    rw [PiLp.sub_apply, real_apply]
    by_cases c : t ≤ i
    · rw [show placedBy t Y i = _ from if_pos c, show placed t y i = _ from if_pos c]; exact h _
    · rw [show placedBy t Y i = 0 from if_neg c, show placed t y i = 0 from if_neg c, Int.cast_zero, zero_div, sub_zero, abs_zero]
      exact (abs_nonneg _).trans (h 0)

theorem placed_le {y : Normals} (h : ∀ k, |y k| ≤ 64) : ‖placed t y‖ ≤ 1100 :=
  (norm_le (c := 64) fun i => by
    by_cases c : t ≤ i
    · rw [show placed t y i = _ from if_pos c]; exact h _
    · rw [show placed t y i = 0 from if_neg c]; norm_num).trans (by norm_num)

theorem onward_near (Z : Ints 257) (z : Vec 257) : ‖real (onwardBy Z t) - onward z t‖ ≤ ‖real Z - z‖ :=
  norm_mono fun i => by
    rw [PiLp.sub_apply, real_apply]
    by_cases c : t ≤ i
    · rw [show onwardBy Z t i = _ from if_pos c, show onward z t i = _ from if_pos c]; rfl
    · rw [show onwardBy Z t i = 0 from if_neg c, show onward z t i = 0 from if_neg c, Int.cast_zero, zero_div, sub_zero, abs_zero]
      exact abs_nonneg _

theorem sum_step {M : Type} [AddCommMonoid M] (f : Fin 257 → M) (t : Fin 257) :
    ∑ i, (if t.val ≤ i.val then f i else 0) = f t + ∑ i, if t.val + 1 ≤ i.val then f i else 0 := by
  rw [← Fintype.sum_ite_eq' t f, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases c : i = t
  · subst c; rw [if_pos le_rfl, if_pos rfl, if_neg (by omega), add_zero]
  · have : i.val ≠ t.val := fun e => c (Fin.ext e)
    rw [if_neg c, zero_add]; exact if_congr (by omega) rfl rfl

theorem onward_sq (x : Vec 257) (t : Fin 257) : ‖onward x t‖ ^ 2 = ∑ i, if t.val ≤ i.val then x i ^ 2 else 0 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine sum_congr rfl fun i _ => ?_
  by_cases c : t ≤ i
  · rw [show onward x t i = _ from if_pos c, if_pos (show t.val ≤ i.val from c)]
  · rw [show onward x t i = 0 from if_neg c, if_neg (show ¬ t.val ≤ i.val from c), zero_pow two_ne_zero]

theorem onward_succ {x y : Vec 257} (ht : t.val + 1 < 257) (h : ‖onward x t‖ = ‖onward y t‖) (e : x t ^ 2 = y t ^ 2) :
    ‖onward x ⟨t + 1, ht⟩‖ = ‖onward y ⟨t + 1, ht⟩‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), onward_sq, onward_sq] at h ⊢
  rwa [sum_step (fun i => x i ^ 2), sum_step (fun i => y i ^ 2), e, add_right_inj] at h

theorem squares_nonneg (a : Ints 257) (n : ℕ) : 0 ≤ squares a n := sum_nonneg fun _ _ => by split_ifs <;> positivity
theorem squares_step (a : Ints 257) (t : Fin 257) : squares a t = a t ^ 2 + squares a (t + 1) := sum_step (fun i => a i ^ 2) t

theorem onward_scaled (a : Ints 257) (t : Fin 257) : ‖onward (scaled a) t‖ = √(squares a t) / 2 ^ 12 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), div_pow, sq_sqrt (by exact_mod_cast squares_nonneg a t), onward_sq, squares,
    Int.cast_sum, sum_div]
  refine sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [Int.cast_pow, ← div_pow]; rfl
  · rw [Int.cast_zero, zero_div]

theorem onward_pos {a : Ints 257} (h : squares a t ≠ 0) : 2⁻¹ ^ 12 ≤ ‖onward (scaled a) t‖ := by
  have : (1 : ℝ) ≤ squares a t := by exact_mod_cast (squares_nonneg a t).lt_of_ne' h
  rw [onward_scaled]; linarith [one_le_sqrt.2 this]

/-- The cosine and the sine of one step. -/
theorem cosine_near {a : Ints 257} (h : squares a t ≠ 0) {u : ℝ} (hu : u = scaled a t / ‖onward (scaled a) t‖) : |u| ≤ 1 ∧
    |((a t).sign * (a t ^ 2 * 4 ^ P / squares a t).sqrt : ℤ) / S - u| ≤ S⁻¹ ∧
    |(squares a (t + 1) * 4 ^ P / squares a t).sqrt / S - √(1 - u ^ 2)| ≤ S⁻¹ ∧
    (t = Fin.last 256 → (squares a (t + 1) * 4 ^ P / squares a t).sqrt = 0 ∧ u ^ 2 = 1) := by
  have q := (squares_nonneg a t).lt_of_ne' h
  have q' : (0 : ℝ) < squares a t := by exact_mod_cast q
  have r := sqrt_pos.2 q'
  have e : u = a t / √(squares a t) := by rw [hu, onward_scaled, show scaled a t = a t / 2 ^ 12 from rfl]; field_simp
  have st : (squares a t : ℝ) = a t ^ 2 + squares a (t + 1) := by exact_mod_cast squares_step a t
  have e2 : 1 - u ^ 2 = squares a (t + 1) / squares a t := by rw [e, div_pow, sq_sqrt q'.le, eq_div_iff q'.ne', sub_mul, div_mul_cancel₀ _ q'.ne']; linarith
  have n : (0 : ℝ) ≤ squares a (t + 1) := by exact_mod_cast squares_nonneg a _
  refine ⟨(sq_le_one_iff_abs_le_one _).1 (sub_nonneg.1 (e2 ▸ div_nonneg n q'.le)), ?_, e2 ▸ root_div (squares_nonneg a _) q, fun l => ?_⟩
  · have b := root_div (sq_nonneg (a t)) q
    rw [Int.cast_pow, sqrt_div (sq_nonneg _), sqrt_sq_eq_abs] at b
    rw [e, Int.cast_mul]
    generalize (a t ^ 2 * 4 ^ P / squares a t).sqrt = N at b ⊢
    rcases lt_trichotomy (a t) 0 with c | c | c
    · rw [abs_of_neg (show (a t : ℝ) < 0 by exact_mod_cast c)] at b
      rw [Int.sign_eq_neg_one_of_neg c, ← abs_neg]; convert b using 2; push_cast; ring
    · rw [c, Int.sign_zero, Int.cast_zero, zero_mul, zero_div, zero_div, sub_zero, abs_zero]; exact (inv_pos.2 S_pos).le
    · rw [abs_of_pos (show (0 : ℝ) < a t by exact_mod_cast c)] at b
      rwa [Int.sign_eq_one_of_pos c, Int.cast_one, one_mul]
  · have z : squares a (t + 1) = 0 := sum_eq_zero fun i _ => if_neg (by rw [l, Fin.val_last]; omega)
    rw [z, Int.cast_zero, zero_div, sub_eq_zero] at e2
    exact ⟨by rw [z, zero_mul, Int.zero_ediv]; rfl, e2.symm⟩

theorem aimed_near {a Z : Ints 257} {z : Vec 257} {G : Ints 258} {g : Normals} {δ : ℝ} (h : squares a t ≠ 0) (hz : ‖real Z - z‖ ≤ δ)
    (hn : ‖onward z t‖ = ‖onward (scaled a) t‖) (hg : ∀ k, Normal (G k) (g k))
    (off : t ≠ Fin.last 256 → onward z t ≠ 0 → Off (onward z t) (placed t g)) (e : S⁻¹ ≤ δ) (small : δ ≤ 2⁻¹ ^ 400) :
    (∀ k, |aimedBy a Z t G k / S - aimed (scaled a) z t g k| ≤ 2 ^ 286 * δ) ∧ ‖placed t (aimed (scaled a) z t g)‖ = ‖placed t g‖ ∧
      ⟪placed t (aimed (scaled a) z t g), z⟫ = ‖placed t g‖ * scaled a t := by
  have δ0 : 0 < δ := (inv_pos.2 S_pos).trans_le e
  have n := onward_pos h
  have n0 : 0 < ‖onward (scaled a) t‖ := lt_of_lt_of_le (by positivity) n
  have z0 : onward z t ≠ 0 := norm_pos_iff.1 (hn ▸ n0)
  obtain ⟨u, hu⟩ : ∃ u, u = scaled a t / ‖onward (scaled a) t‖ := ⟨_, rfl⟩
  obtain ⟨u1, c, s, l⟩ := cosine_near h hu
  have g0 (k) : |G k / S - g k| ≤ S⁻¹ := inv_S ▸ (hg k).1
  have g1 := placed_near (t := t) g0
  have g2 := placed_le (t := t) fun k => (hg k).2
  have d := unit_near ((onward_near (t := t) Z z).trans hz) e (by norm_num) (n.trans hn.ge) (by linarith)
  rw [inv_pow, div_inv_eq_mul] at d
  have o := (ne_or_eq t (Fin.last 256)).imp (off · z0) l
  have y := toward_near (δ := 2 ^ 17 * δ) z0 (d.trans (by linarith)) (g1.trans (by linarith)) g2 (c.trans (by linarith)) (s.trans (by linarith)) u1 o
    (by linarith) (by linarith)
  have n1 : ‖toward (onward z t) u (placed t g)‖ = 1 :=
    Orbit.norm_toward z0 ((sq_le_one_iff_abs_le_one _).2 u1) (o.symm.imp (·.2) off_ne)
  have ae : aimed (scaled a) z t g = Heavy.fill t (‖placed t g‖ • toward (onward z t) u (placed t g)) g := by
    rw [hu]; exact if_neg (norm_pos_iff.1 n0)
  have late := ((Orbit.late_tailOf (t := t) z).toward (Orbit.late_placed g) u).smul ‖placed t g‖
  rw [ae, Orbit.placed_fill, show tailOf t (‖placed t g‖ • toward (onward z t) u (placed t g)) = _ from late.tailOf]
  refine ⟨fun k => ?_, by rw [norm_smul, show ‖toward (tailOf t z) u (placed t g)‖ = 1 from n1, norm_norm, mul_one], ?_⟩
  · rw [aimedBy, if_neg h]
    generalize towardBy _ _ _ _ = Y at y
    show |((if h : t.val + k < 257 then len (placedBy t G) * Y ⟨t + k, h⟩ / 2 ^ P else G k : ℤ) : ℝ) / S - _| ≤ _
    rw [Heavy.fill]
    split_ifs with c
    · have b := real_scale (len (placedBy t G)) Y
      have f := smul_near (len_err g1) y ((abs_norm _).trans_le g2) n1.le (by linarith)
      exact (abs_le_norm ((real fun i => len (placedBy t G) * Y i / 2 ^ P) - ‖placed t g‖ • toward (onward z t) u (placed t g)) _).trans
        ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add b f).trans (by linarith)))
    · exact (g0 k).trans (by linarith)
  · rw [← late.inner_tailOf, real_inner_smul_left, Orbit.inner_eq_direction, Orbit.inner_toward (z := tailOf t z) z0,
      show ‖tailOf t z‖ = _ from hn, hu, mul_div_cancel₀ _ n0.ne']

theorem abs_of_sq {s : ℝ} (h : s ^ 2 = 1) : |s| = 1 := by rw [← sqrt_sq_eq_abs, h, sqrt_one]
theorem sign_sq (ω : Fin 257 → Fin 129 → Spec.Words) : (Spec.sign ω t : ℝ) ^ 2 = 1 := by unfold Spec.sign; split_ifs <;> norm_num

/-- On kept words the computed sign makes the mirror long. -/
theorem mirror_long {y : Normals} (rob : Robust y) (kept : ∀ j, 2 ^ 28 ≤ (words y j).1.val) (y0 : 0.49 ≤ ‖placed t y‖) (y1 : ‖placed t y‖ ≤ 1100) :
    1 / 4 ≤ ‖placed t y + EuclideanSpace.single t (Spec.sign (fun _ => words y) t * ‖placed t y‖)‖ := by
  have hw : Twist.InUnit (reals y) := fun j => by
    refine ⟨⟨(exp_pos _).le, lt_of_le_of_ne (exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) zero_le_two)) fun e => ?_⟩,
      Int.fract_nonneg _, Int.fract_lt_one _⟩
    have := (rob j).1 (2 ^ 64)
    rw [e, mul_one, Int.cast_pow, Int.cast_ofNat, sub_self, abs_zero] at this
    exact absurd this (not_le.2 (by positivity))
  obtain ⟨-, -, -, -, -, f⟩ := Twist.vector_facts (t := t) Twist.pairErr hw kept
  have m := (Twist.root_len t).2.1
  have s : ∑ j ∈ Twist.read t, Twist.gap (reals y j) ≤ 257 * Twist.root := by
    have r : 0 ≤ Twist.root := by unfold Twist.root; positivity
    refine (sum_le_card_nsmul _ _ _ fun j _ => mul_le_of_le_one_right r (min_le_left _ _)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Twist.card_read t).trans (Twist.len_mem t).2) r
  rw [Pairs.ideal_reals] at f
  have d : |Twist.hat t (reals y) t - placed t y t| ≤ 0.001 := (abs_le_norm (_ - _) t).trans (f.trans (by unfold Twist.root at s; linarith))
  have c : -0.001 ≤ Spec.sign (fun _ => words y) t * placed t y t := by
    rw [show Twist.hat t (reals y) t = Spec.vector t (words y) t / 2 ^ 28 from rfl, abs_le] at d
    unfold Spec.sign
    split_ifs with c
    · have : (0 : ℝ) ≤ Spec.vector t (words y) t := by exact_mod_cast c
      push_cast; linarith
    · have : (Spec.vector t (words y) t : ℝ) < 0 := by exact_mod_cast not_le.1 c
      push_cast; linarith
  refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
  rw [norm_add_sq_real, EuclideanSpace.norm_single, norm_eq_abs, sq_abs, mul_pow, sign_sq, EuclideanSpace.inner_single_right, conj_trivial]
  nlinarith [mul_le_mul_of_nonneg_left c (norm_nonneg (placed t y))]

/-- A reflection keeps the norm of the part from its place on, and its value there is the cosine. -/
theorem peel {y : Vec 257} (hy : Orbit.Late t y) {s : ℝ} (hs : s ^ 2 = 1) (z : Vec 257) :
    let w := (ℝ ∙ (y + EuclideanSpace.single t (s * ‖y‖)))ᗮ.reflection z
    ‖onward w t‖ = ‖onward z t‖ ∧ ⟪y, z⟫ ^ 2 = ‖y‖ ^ 2 * w t ^ 2 := by
  intro w
  have fx : Twist.Fixes t (ℝ ∙ (y + EuclideanSpace.single t (s * ‖y‖)))ᗮ.reflection := fun i hi => Twist.house_of_inner (by
    have l : i < t := hi
    rw [Orbit.inner_axis, PiLp.add_apply, hy i l, EuclideanSpace.single_apply, if_neg l.ne, add_zero])
  refine ⟨(congrArg norm (Orbit.tailOf_map fx z)).trans (LinearIsometryEquiv.norm_map _ _), ?_⟩
  have r : (ℝ ∙ (y + EuclideanSpace.single t (s * ‖y‖)))ᗮ.reflection y = -EuclideanSpace.single t (s * ‖y‖) := by
    rw [← sub_neg_eq_add]
    refine Submodule.reflection_sub ?_
    rw [norm_neg, EuclideanSpace.norm_single, norm_mul, norm_norm, norm_eq_abs, abs_of_sq hs, one_mul]
  rw [← (ℝ ∙ (y + EuclideanSpace.single t (s * ‖y‖)))ᗮ.reflection.inner_map_map, r, inner_neg_left, EuclideanSpace.inner_single_left, conj_trivial,
    neg_sq, mul_pow, mul_pow, hs, one_mul]

theorem step_near {Y : Ints 258} {y : Normals} {Z : Ints 257} {z : Vec 257} {σ : ℤ} {δ : ℝ} (hy : ∀ k, |Y k / S - y k| ≤ 2 ^ 286 * δ)
    (hz : ‖real Z - z‖ ≤ δ) (s2 : (σ : ℝ) ^ 2 = 1) (long : 1 / 4 ≤ ‖placed t y + EuclideanSpace.single t (σ * ‖placed t y‖)‖)
    (y1 : ‖placed t y‖ ≤ 1100) (z1 : ‖z‖ ≤ 2) (e : S⁻¹ ≤ δ) (small : δ ≤ 2⁻¹ ^ 1100) :
    ‖real (reflectBy (fun i => placedBy t Y i + if i = t then σ * len (placedBy t Y) else 0) Z) -
      (ℝ ∙ (placed t y + EuclideanSpace.single t (σ * ‖placed t y‖)))ᗮ.reflection z‖ ≤ 2 ^ 370 * δ := by
  have s1 := abs_of_sq s2
  have i0 := inv_pos.2 S_pos
  have p1 := placed_near (t := t) hy
  have p2 := len_err p1
  have v : real (fun i => placedBy t Y i + if i = t then σ * len (placedBy t Y) else 0) =
      real (placedBy t Y) + EuclideanSpace.single t (σ * (len (placedBy t Y) / S)) := by
    rw [real_add]; congr 1; ext i
    rw [real_apply, EuclideanSpace.single_apply]
    split_ifs
    · rw [Int.cast_mul, mul_div_assoc]
    · rw [Int.cast_zero, zero_div]
  refine (reflect_near (δ := 2 ^ 293 * δ) ?_ (hz.trans (by linarith)) long ?_ z1 (by linarith) (by linarith)).trans (by linarith)
  · rw [v, add_sub_add_comm, ← PiLp.single_sub]
    refine (norm_add_le _ _).trans ?_
    rw [EuclideanSpace.norm_single, ← mul_sub, norm_eq_abs, abs_mul, s1]
    linarith
  · refine (norm_add_le _ _).trans ?_
    rw [EuclideanSpace.norm_single, norm_eq_abs, abs_mul, s1, abs_norm]
    linarith

theorem norm_peeled (a z : Vec 257) (g : Fin 257 → Normals) : ∀ n, ‖peeled a z g n‖ = ‖z‖
  | 0 => rfl
  | n + 1 => (LinearIsometryEquiv.norm_map _ _).trans (norm_peeled a z g n)

variable {a Z : Ints 257} {z : Vec 257} {G : Fin 257 → Ints 258} {g : Fin 257 → Normals}
variable (a Z z G g) in
/-- What each step keeps while a part of the direction is left. -/
def Holds (t : Fin 257) : Prop := squares a t ≠ 0 → ‖real (peeledBy a Z G t) - peeled (scaled a) z g t‖ ≤ 2 ^ (400 + 370 * t.val) * S⁻¹ ∧
  ‖onward (peeled (scaled a) z g t) t‖ = ‖onward (scaled a) t‖

theorem unit_le (k : ℕ) : S⁻¹ ≤ 2 ^ k * S⁻¹ := le_mul_of_one_le_left (inv_pos.2 S_pos).le (one_le_pow₀ one_le_two)

theorem words_near (hW : WordsNear) (hg : ∀ k, Normal (G t k) (g t k)) (st : Steady (scaled a) z g) (h : Holds a Z z G g t) :
    extendedBy a Z G t = extended (scaled a) z g t := by
  refine hW _ _ (st t).1 fun k => within_iff.2 ?_
  by_cases q : squares a t = 0
  · have : onward (scaled a) t = 0 := by rw [← norm_eq_zero, onward_scaled, q, Int.cast_zero, sqrt_zero, zero_div]
    rw [aimedBy, if_pos q, aimed, if_pos this]
    exact (inv_S ▸ (hg k).1).trans ((unit_le 0).trans (tiny (by norm_num)))
  · have s := tiny (k := 400 + 370 * t.val) (m := 1100) (by omega)
    exact ((aimed_near q (h q).1 (h q).2 hg (st t).2 (unit_le _) (s.trans (by norm_num))).1 k).trans (by linarith)

theorem holds_succ (hW : WordsNear) (z2 : ‖z‖ ≤ 2) (hg : ∀ k, Normal (G t k) (g t k)) (g0 : 0.49 ≤ ‖placed t (g t)‖) (st : Steady (scaled a) z g)
    (h : Holds a Z z G g t) (kept : ∀ j, 2 ^ 28 ≤ (extended (scaled a) z g t j).1.val) (ht : t.val + 1 < 257) : Holds a Z z G g ⟨t + 1, ht⟩ := by
  intro q'
  have q : squares a t ≠ 0 := fun e => q' (by
    have := squares_step a t
    have := squares_nonneg a (t + 1)
    have := sq_nonneg (a t)
    show squares a (t + 1) = 0
    omega)
  have w : wordsBy (aimedBy a (peeledBy a Z G t) t (G t)) = words (aimed (scaled a) (peeled (scaled a) z g t) t (g t)) := words_near hW hg st h
  have s := tiny (k := 400 + 370 * t.val) (m := 1100) (by omega)
  have e := unit_le (400 + 370 * t.val)
  obtain ⟨h1, h2⟩ := h q
  obtain ⟨y1, y2, y3⟩ := aimed_near q h1 h2 hg (st t).2 e (s.trans (by norm_num))
  have g1 := placed_le (t := t) fun k => (hg k).2
  have long := mirror_long (t := t) (st t).1 kept (y2 ▸ g0) (y2 ▸ g1)
  have z1 := (norm_peeled (scaled a) z g t).trans_le z2
  have f : Fin.ofNat 257 t = t := Fin.ext (Nat.mod_eq_of_lt t.2)
  have s2 := sign_sq (t := t) fun _ => words (aimed (scaled a) (peeled (scaled a) z g t) t (g t))
  show ‖real (peeledBy a Z G (t + 1)) - peeled (scaled a) z g (t + 1)‖ ≤ 2 ^ (400 + 370 * (t.val + 1)) * S⁻¹ ∧
    ‖onward (peeled (scaled a) z g (t + 1)) _‖ = _
  rw [peeledBy, peeled, show 400 + 370 * (t.val + 1) = 370 + (400 + 370 * t.val) by ring, pow_add, mul_assoc]
  simp only [f, w]
  refine ⟨step_near y1 h1 s2 long (y2 ▸ g1) z1 e s, ?_⟩
  obtain ⟨p1, p2⟩ := peel (Orbit.late_placed (t := t) (aimed (scaled a) (peeled (scaled a) z g t) t (g t))) s2 (peeled (scaled a) z g t)
  rw [y3, mul_pow, ← y2, mul_right_inj' (pow_ne_zero 2 (by linarith : (0 : ℝ) < ‖placed t _‖).ne')] at p2
  exact onward_succ ht (p1.trans h2) p2.symm

end Chain
open Chain

theorem chainNear (hW : WordsNear) : ChainNear := by
  intro a Z z G g ha hz h0 hg st stays
  have all : ∀ n (hn : n < 257), Chain.Holds a Z z G g ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero =>
      have o (x : Vec 257) : onward x 0 = x := Orbit.Late.tailOf fun _ h => absurd h (Fin.not_lt_zero _)
      exact fun _ _ => ⟨inv_S ▸ h0, by rw [Fin.mk_zero, o, o]; exact hz⟩
    | succ n ih =>
      intro hn
      have h := ih (by omega)
      refine holds_succ hW (hz.trans_le (scaled_le ha)) (hg _).1 (hg _).2 st h ?_ hn
      rcases stays with s | s
      · exact (s _).1
      · rw [← words_near hW (hg _).1 st h]; exact (s _).1
  exact funext fun t => words_near hW (hg t).1 st (all t t.2)

end Glaze.Game.Line
