import Glaze.Game.Proof.Line.Plan
/-! # Errors of vectors held by integers -/
noncomputable section
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line.Chain
open Common hiding Vec
open Real Classical JointTest Heavy Spec Pingo.Scores
open Finset hiding image
open scoped RealInnerProductSpace

/-- The scale of the integers. -/
def S : ℝ := 2 ^ P
theorem S_pos : 0 < S := by unfold S; positivity
theorem cast_S : ((2 ^ P : ℤ) : ℝ) = S := by rw [S, Int.cast_pow, Int.cast_ofNat]
theorem cast_SS : ((4 ^ P : ℤ) : ℝ) = S ^ 2 := by rw [S, Int.cast_pow, Int.cast_ofNat, ← pow_mul, mul_comm, pow_mul]; norm_num
theorem inv_S : (2⁻¹ : ℝ) ^ P = S⁻¹ := inv_pow 2 P
theorem int_pos : (0 : ℤ) < 2 ^ P := by positivity
theorem real_apply (V : Ints 257) (i : Fin 257) : real V i = V i / S := rfl
theorem within_iff {d : ℝ} {b : ℤ} {x : ℝ} : Within d b x ↔ |b / S - x| ≤ d := Iff.rfl

theorem div_mem (a : ℤ) {b : ℤ} (h : 0 < b) : ((a / b : ℤ) : ℝ) ≤ a / b ∧ (a : ℝ) / b < (a / b : ℤ) + 1 := by
  have b0 : (0 : ℝ) < b := by exact_mod_cast h
  rw [le_div_iff₀ b0, div_lt_iff₀ b0]
  exact ⟨by exact_mod_cast Int.ediv_mul_le a h.ne', by exact_mod_cast Int.lt_ediv_add_one_mul_self a h⟩

theorem div_near (a : ℤ) {b : ℤ} (h : 0 < b) : |((a / b : ℤ) : ℝ) / S - a / b / S| ≤ S⁻¹ := by
  obtain ⟨h1, h2⟩ := div_mem a h
  rw [← sub_div, abs_div, abs_of_pos S_pos, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) S_pos.le

theorem root_near {N : ℤ} {x : ℝ} (h0 : 0 ≤ N) (h1 : N ≤ S ^ 2 * x) (h2 : S ^ 2 * x < N + 1) : |(N.sqrt : ℝ) / S - √x| ≤ S⁻¹ := by
  obtain ⟨a, b, c⟩ := Twist.root_err N
  rw [max_eq_left h0] at b c
  have a' : (0 : ℝ) ≤ N.sqrt := by exact_mod_cast a
  have b' : (N.sqrt : ℝ) ^ 2 ≤ N := by exact_mod_cast b
  have c' : (N : ℝ) + 1 ≤ (N.sqrt + 1) ^ 2 := by exact_mod_cast c
  have l : (N.sqrt : ℝ) ≤ √(S ^ 2 * x) := le_sqrt_of_sq_le (b'.trans h1)
  have u : √(S ^ 2 * x) ≤ N.sqrt + 1 := sqrt_le_iff.2 ⟨by linarith, by linarith⟩
  have p := S_pos
  rw [sqrt_mul (sq_nonneg S), sqrt_sq p.le] at l u
  rw [show (N.sqrt : ℝ) / S - √x = (N.sqrt - S * √x) / S by field_simp, abs_div, abs_of_pos p, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) p.le

theorem root_div {A Q : ℤ} (hA : 0 ≤ A) (hQ : 0 < Q) : |((A * 4 ^ P / Q).sqrt : ℝ) / S - √(A / Q)| ≤ S⁻¹ := by
  obtain ⟨h1, h2⟩ := div_mem (A * 4 ^ P) hQ
  rw [Int.cast_mul, cast_SS, mul_comm (A : ℝ), mul_div_assoc] at h1 h2
  exact root_near (Int.ediv_nonneg (mul_nonneg hA (by positivity)) hQ.le) h1 h2

theorem norm_mono {v w : Vec 257} (h : ∀ i, |v i| ≤ |w i|) : ‖v‖ ≤ ‖w‖ := by
  refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  exact sum_le_sum fun i _ => sq_le_sq.2 (h i)

theorem norm_le {w : Vec 257} {c : ℝ} (h : ∀ i, |w i| ≤ c) : ‖w‖ ≤ 17 * c := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (h 0)
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [EuclideanSpace.real_norm_sq_eq]
  refine (sum_le_sum (g := fun _ => c ^ 2) fun i _ => sq_le_sq' (abs_le.1 (h i)).1 (abs_le.1 (h i)).2).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; nlinarith [sq_nonneg c]

theorem abs_le_norm (w : Vec 257) (i : Fin 257) : |w i| ≤ ‖w‖ := PiLp.norm_apply_le w i

theorem real_div (A : Ints 257) {b : ℤ} (hb : 0 < b) : ‖real (fun i => A i / b) - (b : ℝ)⁻¹ • real A‖ ≤ 17 * S⁻¹ :=
  norm_le fun i => by
    rw [PiLp.sub_apply, PiLp.smul_apply, real_apply, real_apply, smul_eq_mul, ← mul_div_assoc, ← div_eq_inv_mul]
    exact div_near _ hb

theorem real_mul (c : ℤ) (V : Ints 257) : real (fun i => c * V i) = (c : ℝ) • real V := by
  ext i; rw [PiLp.smul_apply, real_apply, real_apply, Int.cast_mul, mul_div_assoc, smul_eq_mul]
theorem real_add (V W : Ints 257) : real (fun i => V i + W i) = real V + real W := by
  ext i; rw [PiLp.add_apply, real_apply, real_apply, real_apply, Int.cast_add, add_div]
theorem real_sub (V W : Ints 257) : real (fun i => V i - W i) = real V - real W := by
  ext i; rw [PiLp.sub_apply, real_apply, real_apply, real_apply, Int.cast_sub, sub_div]

theorem real_scale (c : ℤ) (V : Ints 257) : ‖real (fun i => c * V i / 2 ^ P) - (c / S) • real V‖ ≤ 17 * S⁻¹ := by
  have := real_div (fun i => c * V i) int_pos
  rwa [real_mul, cast_S, smul_smul, ← div_eq_inv_mul] at this

theorem inner_real (V W : Ints 257) : ⟪real V, real W⟫ = (∑ i, V i * W i : ℤ) / S ^ 2 := by
  rw [PiLp.inner_apply, Int.cast_sum, sum_div]
  exact sum_congr rfl fun i _ => by
    rw [real_apply, real_apply, Int.cast_mul, RCLike.inner_apply, conj_trivial]; ring

theorem norm_real (V : Ints 257) : ‖real V‖ ^ 2 = (∑ i, V i ^ 2 : ℤ) / S ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_real]; simp only [sq]

theorem len_near (V : Ints 257) : |len V / S - ‖real V‖| ≤ S⁻¹ := by
  have p := S_pos
  have e : S ^ 2 * ‖real V‖ ^ 2 = (∑ i, V i ^ 2 : ℤ) := by rw [norm_real]; field_simp
  have := root_near (N := ∑ i, V i ^ 2) (x := ‖real V‖ ^ 2) (sum_nonneg fun _ _ => sq_nonneg _) e.ge (by linarith)
  rwa [sqrt_sq (norm_nonneg _)] at this

theorem len_err {V : Ints 257} {v : Vec 257} {δ : ℝ} (h : ‖real V - v‖ ≤ δ) : |len V / S - ‖v‖| ≤ S⁻¹ + δ :=
  (abs_sub_le _ _ _).trans (add_le_add (len_near V) ((abs_norm_sub_norm_le _ _).trans h))

theorem norm_near {x x' : Vec 257} {β X : ℝ} (h : ‖x - x'‖ ≤ β) (hx : ‖x'‖ ≤ X) : ‖x‖ ≤ X + β := by
  linarith [norm_sub_norm_le x x']

theorem smul_near {a a' α A β X : ℝ} {x x' : Vec 257} (ha : |a - a'| ≤ α) (hx : ‖x - x'‖ ≤ β) (a1 : |a'| ≤ A) (x1 : ‖x'‖ ≤ X) (β1 : β ≤ 1) :
    ‖a • x - a' • x'‖ ≤ α * (X + 1) + A * β := by
  rw [show a • x - a' • x' = (a - a') • x + a' • (x - x') by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_eq_abs, norm_eq_abs]
  have := norm_near hx x1
  exact add_le_add (mul_le_mul ha (by linarith) (norm_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul a1 hx (norm_nonneg _) ((abs_nonneg _).trans a1))

theorem inner_near {α X β Y : ℝ} {x x' y y' : Vec 257} (hx : ‖x - x'‖ ≤ α) (hy : ‖y - y'‖ ≤ β) (x1 : ‖x'‖ ≤ X) (y1 : ‖y'‖ ≤ Y) (β1 : β ≤ 1) :
    |⟪x, y⟫ - ⟪x', y'⟫| ≤ α * (Y + 1) + X * β := by
  rw [show ⟪x, y⟫ - ⟪x', y'⟫ = ⟪x - x', y⟫ + ⟪x', y - y'⟫ by rw [inner_sub_left, inner_sub_right]; ring]
  have := norm_near hy y1
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul hx (by linarith) (norm_nonneg _) ((norm_nonneg _).trans hx)))
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul x1 hy (norm_nonneg _) ((norm_nonneg _).trans x1))))

theorem clip_near {w : Vec 257} (hw : ‖w‖ ≤ 2) (A : Ints 257) : ‖real (fun i => clip (A i)) - w‖ ≤ ‖real A - w‖ :=
  norm_mono fun i => by
    have p := S_pos
    obtain ⟨l, u⟩ := abs_le.1 ((abs_le_norm w i).trans hw)
    have e : (clip (A i) : ℝ) / S = max (-2) (min (A i / S) 2) := by
      rw [clip, Int.cast_max, Int.cast_min, Int.cast_neg, pow_succ, Int.cast_mul, cast_S, Int.cast_ofNat, ← max_div_div_right p.le,
        ← min_div_div_right p.le, neg_div, mul_div_cancel_left₀ _ p.ne']
    rw [PiLp.sub_apply, PiLp.sub_apply, real_apply, real_apply, e]
    generalize (A i : ℝ) / S = x
    generalize w i = y at *
    rcases le_total x 2 with a | a
    · rw [min_eq_left a]
      rcases le_total x (-2) with b | b
      · rw [max_eq_left b, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rw [max_eq_right b]
    · rw [min_eq_right a, max_eq_right (by norm_num), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

theorem unit_near {V : Ints 257} {v : Vec 257} {δ n : ℝ} (h : ‖real V - v‖ ≤ δ) (e : S⁻¹ ≤ δ) (n1 : n ≤ 1) (hn : n ≤ ‖v‖) (small : 4 * δ ≤ n) :
    ‖real (unitBy V) - direction v‖ ≤ 23 * δ / n := by
  have p := S_pos
  have δ0 : 0 < δ := (inv_pos.2 p).trans_le e
  have n0 : 0 < n := by linarith
  obtain ⟨l1, l2⟩ := abs_le.1 (len_err h)
  have L0 : 0 < len V / S := by linarith
  have l0 : 0 < len V := by exact_mod_cast (div_pos_iff_of_pos_right p).1 L0
  have a := real_div (fun i => 2 ^ P * V i) l0
  rw [real_mul, cast_S, smul_smul, show (len V : ℝ)⁻¹ * S = (len V / S)⁻¹ by rw [inv_div, div_eq_inv_mul]] at a
  have u : unitBy V = fun i => 2 ^ P * V i / len V := funext fun i => by rw [unitBy, max_eq_right l0, mul_comm]
  rw [u]
  generalize (len V : ℝ) / S = L at *
  have v0 : 0 < ‖v‖ := by linarith
  have b : ‖L⁻¹ • real V - direction v‖ ≤ 6 * δ / n := by
    rw [show L⁻¹ • real V - direction v = L⁻¹ • ((real V - v) + (‖v‖ - L) • direction v) by
      rw [sub_smul, Orbit.smul_direction, sub_add_sub_cancel, smul_sub, inv_smul_smul₀ L0.ne'], norm_smul, norm_eq_abs, abs_of_pos (inv_pos.2 L0),
      ← div_eq_inv_mul, div_le_div_iff₀ L0 n0]
    have c := norm_add_le (real V - v) ((‖v‖ - L) • direction v)
    rw [norm_smul, Orbit.norm_direction (norm_pos_iff.1 v0), mul_one, norm_eq_abs] at c
    have d : |‖v‖ - L| ≤ 2 * δ := abs_le.2 ⟨by linarith, by linarith⟩
    calc _ ≤ 3 * δ * n := mul_le_mul_of_nonneg_right (by linarith) n0.le
      _ ≤ _ := by nlinarith
  have c : 17 * δ ≤ 17 * δ / n := by rw [le_div_iff₀ n0]; nlinarith
  have := norm_sub_le_norm_sub_add_norm_sub (real fun i => 2 ^ P * V i / len V) (L⁻¹ • real V) (direction v)
  rw [show 23 * δ / n = 17 * δ / n + 6 * δ / n by ring]
  linarith

theorem toward_near {Z G : Ints 257} {U W : ℤ} {z g : Vec 257} {u δ : ℝ} (z0 : z ≠ 0) (hz : ‖real (unitBy Z) - direction z‖ ≤ δ)
    (hg : ‖real G - g‖ ≤ δ) (g1 : ‖g‖ ≤ 1100) (hu : |U / S - u| ≤ δ) (hw : |W / S - √(1 - u ^ 2)| ≤ δ) (u1 : |u| ≤ 1)
    (off : Off z g ∨ W = 0 ∧ u ^ 2 = 1) (e : S⁻¹ ≤ δ) (small : δ ≤ 2⁻¹ ^ 300) : ‖real (towardBy Z U W G) - toward z u g‖ ≤ 2 ^ 258 * δ := by
  have p := S_pos
  have δ0 : 0 < δ := (inv_pos.2 p).trans_le e
  have δ1 : δ ≤ 1 := small.trans (by norm_num)
  have d1 := (Orbit.norm_direction z0).le
  obtain ⟨d, hd⟩ : ∃ d, d = (∑ i, unitBy Z i * G i) / 2 ^ P := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = unitBy fun i => G i - d * unitBy Z i / 2 ^ P := ⟨_, rfl⟩
  rw [show towardBy Z U W G = fun i => (U * unitBy Z i + W * q i) / 2 ^ P by rw [hq, hd]; rfl, toward]
  generalize unitBy Z = Y at *
  generalize hx : direction z = x at *
  have a := real_div (fun i => U * Y i + W * q i) int_pos
  rw [real_add, real_mul, real_mul, cast_S, smul_add, smul_smul, smul_smul, ← div_eq_inv_mul, ← div_eq_inv_mul] at a
  have b := smul_near hu hz u1 d1 δ1
  have c : ‖(W / S) • real q - √(1 - u ^ 2) • direction (g - ⟪x, g⟫ • x)‖ ≤ δ * (1 + 1) + 1 * (2 ^ 257 * δ) := by
    rcases off with off | ⟨w0, u2⟩
    · rw [Off, hx] at off
      have i1 := inner_near hz hg d1 g1 δ1
      have i2 := div_near (∑ i, Y i * G i) int_pos
      rw [cast_S, div_div, ← sq, ← inner_real, ← hd] at i2
      have i3 : |d / S - ⟪x, g⟫| ≤ 1103 * δ := (abs_sub_le _ _ _).trans ((add_le_add i2 i1).trans (by linarith))
      have i4 : |⟪x, g⟫| ≤ 1100 := (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg x, norm_nonneg g])
      have i5 := smul_near i3 hz i4 d1 δ1
      have i6 := real_scale d Y
      have i7 : ‖real (fun i => G i - d * Y i / 2 ^ P) - (g - ⟪x, g⟫ • x)‖ ≤ 2 ^ 12 * δ := by
        rw [real_sub, sub_sub_sub_comm]
        have := norm_sub_le_norm_sub_add_norm_sub (real fun i => d * Y i / 2 ^ P) ((d / S) • real Y) (⟪x, g⟫ • x)
        exact (norm_sub_le _ _).trans (by linarith)
      have i8 := unit_near i7 (by linarith) (by norm_num) off (by linarith)
      rw [← hq] at i8
      have i9 : 23 * (2 ^ 12 * δ) / 2⁻¹ ^ 240 ≤ 2 ^ 257 * δ := by rw [inv_pow, div_inv_eq_mul]; linarith
      refine smul_near hw (i8.trans i9) ?_ (Orbit.norm_direction (norm_pos_iff.1 (lt_of_lt_of_le (by positivity) off))).le (by linarith)
      rw [abs_of_nonneg (sqrt_nonneg _)]; exact sqrt_le_one.2 (by linarith [sq_nonneg u])
    · rw [w0, u2, sub_self, sqrt_zero, Int.cast_zero, zero_div, zero_smul, zero_smul, sub_zero, norm_zero]; positivity
  have f := norm_add_le ((U / S) • real Y - u • x) ((W / S) • real q - √(1 - u ^ 2) • direction (g - ⟪x, g⟫ • x))
  rw [← add_sub_add_comm] at f
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((U / S) • real Y + (W / S) • real q) _).trans (by linarith)

theorem reflect_near {V Z : Ints 257} {v z : Vec 257} {δ : ℝ} (hv : ‖real V - v‖ ≤ δ) (hz : ‖real Z - z‖ ≤ δ) (v0 : 1 / 4 ≤ ‖v‖) (v1 : ‖v‖ ≤ 2200)
    (z1 : ‖z‖ ≤ 2) (e : S⁻¹ ≤ δ) (small : δ ≤ 1 / 8) : ‖real (reflectBy V Z) - (ℝ ∙ v)ᗮ.reflection z‖ ≤ 2300 * δ := by
  have p := S_pos
  have δ0 : 0 < δ := (inv_pos.2 p).trans_le e
  have V0 : 0 < ‖real V‖ := by linarith [norm_sub_norm_le v (real V), norm_sub_rev v (real V)]
  have V1 := norm_near hv v1
  have q0 : 0 < ∑ i, V i ^ 2 := by
    have := norm_real V ▸ pow_pos V0 2
    exact_mod_cast (div_pos_iff_of_pos_right (pow_pos p 2)).1 this
  obtain ⟨q, hq⟩ : ∃ q, q = 2 * (∑ i, V i * Z i) * 2 ^ P / ∑ i, V i ^ 2 := ⟨_, rfl⟩
  rw [show reflectBy V Z = fun i => clip (Z i - q * V i / 2 ^ P) by rw [hq, reflectBy, max_eq_right (show (1 : ℤ) ≤ ∑ i, V i ^ 2 from q0)]]
  refine (clip_near (by rwa [LinearIsometryEquiv.norm_map]) _).trans ?_
  have a : |q / S - 2 * ⟪real V, real Z⟫ / ‖real V‖ ^ 2| ≤ S⁻¹ := by
    have := div_near (2 * (∑ i, V i * Z i) * 2 ^ P) q0
    have c : (0 : ℝ) < (∑ i, V i ^ 2 : ℤ) := by exact_mod_cast q0
    rw [Int.cast_mul, Int.cast_mul, cast_S, Int.cast_ofNat] at this
    rw [inner_real, norm_real, hq]
    convert this using 2
    field_simp
  have b := real_scale q V
  have c : ‖(q / S) • real V - (2 * ⟪real V, real Z⟫ / ‖real V‖ ^ 2) • real V‖ ≤ δ * 2201 := by
    rw [← sub_smul, norm_smul, norm_eq_abs]; exact mul_le_mul (a.trans e) (by linarith) (norm_nonneg _) δ0.le
  have d : ‖real (fun i => Z i - q * V i / 2 ^ P) - Pingo.Squares.house (real V) (real Z)‖ ≤ 2218 * δ := by
    rw [real_sub, Pingo.Squares.house, sub_sub_sub_cancel_left, norm_sub_rev]
    exact (norm_sub_le_norm_sub_add_norm_sub _ ((q / S) • real V) _).trans (by linarith)
  have f := (Pingo.Squares.Vectors.house_dist (real V) (real Z) z).trans_le hz
  have g := Pingo.Squares.house_sub (norm_pos_iff.1 (by linarith : 0 < ‖v‖)) (real V) z
  have h : 2 * ‖v - real V‖ / ‖v‖ * ‖z‖ ≤ 8 * δ * 2 := by
    refine mul_le_mul ?_ z1 (norm_nonneg _) (by positivity)
    rw [div_le_iff₀ (by linarith), norm_sub_rev]; nlinarith
  rw [norm_sub_rev] at g
  rw [Pingo.Squares.reflection_eq]
  have i := norm_sub_le_norm_sub_add_norm_sub (real fun i => Z i - q * V i / 2 ^ P) (Pingo.Squares.house (real V) (real Z)) (Pingo.Squares.house v z)
  have j := norm_sub_le_norm_sub_add_norm_sub (Pingo.Squares.house (real V) (real Z)) (Pingo.Squares.house (real V) z) (Pingo.Squares.house v z)
  linarith

end Glaze.Game.Line.Chain
