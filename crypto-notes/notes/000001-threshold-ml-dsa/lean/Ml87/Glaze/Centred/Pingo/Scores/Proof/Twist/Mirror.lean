import Ml87.Glaze.Centred.Pingo.Scores.Proof.Twist.Plan
import Ml87.Glaze.Pingo.Squares.Proof.Rotation
-- A copy of `Glaze.Centred.Pingo.Scores.Proof.Twist.Mirror` at the constants of ML-DSA-87.
/-! # Lemma R: the computed vector against the exact one, and one reflection -/
noncomputable section
namespace Pingo.Scores.Twist
open Real Finset Classical Glaze Glaze.Game.Spec Pingo.Squares
open scoped RealInnerProductSpace
variable (t : Fin 257) (w : Reals)

/-- The pair that place `i` reads. -/
def slot (i : Fin 257) : Fin 129 := ⟨(i - t) / 2, by omega⟩
/-- The cosine or the sine of the angle of a pair. -/
def turnBy (j : Fin 129) (b : ℕ) : ℝ := if b = 0 then cos (2 * π * (w j).2) else sin (2 * π * (w j).2)
/-- The vector with the radii `f` and the exact angles. -/
def lay (f : Fin 129 → ℝ) : Vec 257 :=
  WithLp.toLp 2 fun i => if t ≤ i then f (slot t i) * turnBy w (slot t i) ((i.val - t) % 2) else 0
/-- The pairs that the vector reads. -/
def read : Finset (Fin 129) := {j | 2 * j.val < len t}
/-- The computed vector on the real scale. -/
def hat : Vec 257 := WithLp.toLp 2 fun i => (vector t (words w) i : ℝ) / 2 ^ 28

theorem ideal_eq_mirror : ideal t w = lay t w fun j => ray (w j) := by
  ext i
  simp only [ideal, lay, normals, turnBy, slot]
  split_ifs <;> rfl

theorem len_mem : 1 ≤ len t ∧ len t ≤ 257 := by unfold len; omega

theorem root_len : 1 ≤ √(len t) ∧ √(len t) ≤ 16.04 ∧ √(len t) ^ 2 = len t := by
  obtain ⟨a, b⟩ := len_mem t
  have a' : (1 : ℝ) ≤ len t := by exact_mod_cast a
  have b' : (len t : ℝ) ≤ 257 := by exact_mod_cast b
  exact ⟨one_le_sqrt.2 a', sqrt_le_iff.2 ⟨by norm_num, by linarith⟩, sq_sqrt (by linarith)⟩

theorem card_read : #(read t) ≤ len t := by
  rw [← card_range (len t)]
  exact card_le_card_of_injOn (·.val) (fun j hj => by
    have := (mem_filter.1 (mem_coe.1 hj)).2; exact mem_coe.2 (mem_range.2 (by simp only []; omega))) fun _ _ _ _ h => Fin.ext h

theorem card_from : #{i : Fin 257 | t ≤ i} = len t := by
  rw [show ({i : Fin 257 | t ≤ i} : Finset _) = Ici t from Finset.ext fun i => by simp, Fin.card_Ici, len]

theorem sum_pairs {φ : Fin 129 → ℝ} (h : ∀ j, 0 ≤ φ j) :
    ∑ i, (if t ≤ i then φ (slot t i) * turnBy w (slot t i) ((i.val - t) % 2) ^ 2 else 0) ≤ ∑ j ∈ read t, φ j := by
  let e : Fin 257 → Fin 129 × ℕ := fun i => (slot t i, (i.val - t) % 2)
  let g : Fin 129 × ℕ → ℝ := fun x => φ x.1 * turnBy w x.1 x.2 ^ 2
  have inj : Set.InjOn e ↑({i | t ≤ i} : Finset (Fin 257)) := fun i hi k hk h => by
    have a : t.val ≤ i.val := (mem_filter.1 (mem_coe.1 hi)).2
    have b : t.val ≤ k.val := (mem_filter.1 (mem_coe.1 hk)).2
    have c : (i.val - t) / 2 = (k.val - t) / 2 := congrArg (·.1.val) h
    have d : (i.val - t) % 2 = (k.val - t) % 2 := congrArg (·.2) h
    exact Fin.ext (by omega)
  rw [← sum_filter, ← sum_image (f := g) inj]
  refine (sum_le_sum_of_subset_of_nonneg (t := read t ×ˢ range 2) (fun x hx => ?_)
    fun x _ _ => mul_nonneg (h _) (sq_nonneg _)).trans_eq ?_
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    have a : t.val ≤ i.val := (mem_filter.1 hi).2
    have := i.2
    exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, by simp only [e, slot, len]; omega⟩, mem_range.2 (by simp only [e]; omega)⟩
  · rw [sum_product]
    refine sum_congr rfl fun j _ => ?_
    simp only [g, sum_range_succ, range_zero, sum_empty, turnBy, if_true, one_ne_zero, if_false, zero_add]
    rw [← mul_add, cos_sq_add_sin_sq, mul_one]

theorem norm_lay_sq (f : Fin 129 → ℝ) :
    ‖lay t w f‖ ^ 2 = ∑ i, if t ≤ i then f (slot t i) ^ 2 * turnBy w (slot t i) ((i.val - t) % 2) ^ 2 else 0 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact sum_congr rfl fun i _ => by simp only [lay]; split_ifs <;> ring

theorem norm_lay_le (f : Fin 129 → ℝ) : ‖lay t w f‖ ^ 2 ≤ ∑ j ∈ read t, f j ^ 2 :=
  (norm_lay_sq t w f).trans_le (sum_pairs t w fun _ => sq_nonneg _)

theorem lay_add (f g : Fin 129 → ℝ) : lay t w (fun j => f j + g j) = lay t w f + lay t w g := by
  ext i; simp only [lay, PiLp.add_apply]; split_ifs <;> ring
theorem lay_sub (f g : Fin 129 → ℝ) : lay t w f - lay t w g = lay t w fun j => f j - g j := by
  ext i; simp only [lay, PiLp.sub_apply]; split_ifs <;> ring
theorem lay_smul (c : ℝ) (f : Fin 129 → ℝ) : lay t w (fun j => c * f j) = c • lay t w f := by
  ext i; simp only [lay, PiLp.smul_apply, smul_eq_mul]; split_ifs <;> ring

theorem norm_lay_mono {f g : Fin 129 → ℝ} (h : ∀ j, |f j| ≤ g j) : ‖lay t w f‖ ≤ ‖lay t w g‖ := by
  refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
  rw [norm_lay_sq, norm_lay_sq]
  refine sum_le_sum fun i _ => ?_
  split_ifs
  · exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (h _)).1 (abs_le.1 (h _)).2) (sq_nonneg _)
  · exact le_rfl

theorem norm_lay_one : ‖lay t w fun _ => 1‖ ^ 2 ≤ len t := (norm_lay_le t w _).trans (by
  rw [sum_const, one_pow, nsmul_eq_mul, mul_one]; exact_mod_cast card_read t)

theorem norm_hat_sq : ‖hat t w‖ ^ 2 = (∑ i, (vector t (words w) i : ℝ) ^ 2) / 2 ^ 56 := by
  rw [EuclideanSpace.real_norm_sq_eq, sum_div]
  exact sum_congr rfl fun i _ => by simp only [hat]; rw [div_pow, ← pow_mul]

theorem gap_nonneg {u : ℝ × ℝ} : 0 ≤ gap u :=
  have r : 0 ≤ root := by unfold root; positivity
  mul_nonneg r (le_min zero_le_one (div_nonneg r (sqrt_nonneg _)))

theorem round_err (g : ℤ) : |(((g + 2 ^ 19) / 2 ^ 20 : ℤ) : ℝ) / 2 ^ 28 - g / 2 ^ 48| ≤ 1 / 2 ^ 29 := by
  obtain ⟨z, hz⟩ : ∃ z : ℤ, z = (g + 2 ^ 19) / 2 ^ 20 := ⟨_, rfl⟩
  have a : z * 1048576 ≤ g + 524288 ∧ g + 524288 ≤ (z + 1) * 1048576 := by omega
  have h1 := (Int.cast_le (R := ℝ)).2 a.1
  have h2 := (Int.cast_le (R := ℝ)).2 a.2
  push_cast at h1 h2
  rw [← hz, abs_le]; constructor <;> linarith

variable {t w}

/-- What the errors of the pairs give for a vector: `Y` is the norm of the vector with computed radii and exact angles. -/
theorem vector_facts (P : PairErr) (hw : InUnit w) (hb : ∀ j, w j ∈ big) : ∃ Y : ℝ, 0 ≤ Y ∧ Y ≤ 81 ∧
    |‖hat t w‖ - Y| ≤ √(len t) * (1.0005 / 2 ^ 29) ∧
    |Y ^ 2 - ‖ideal t w‖ ^ 2| ≤ len t * 2⁻¹ ^ 40 + 2⁻¹ ^ 32 * ‖ideal t w‖ ^ 2 ∧
    ‖hat t w - ideal t w‖ ≤ √(len t) * (1.0005 / 2 ^ 29) + ∑ j ∈ read t, gap (w j) + 2⁻¹ ^ 41 * √(len t) +
      2⁻¹ ^ 32 * ‖ideal t w‖ := by
  choose r r0 r1 e1 e2 e3 e4 using fun j => (P (w j) (hw j) (hb j)).2
  have a : ‖hat t w - lay t w r‖ ≤ √(len t) * (1.0005 / 2 ^ 29) := by
    rw [← card_from t]
    refine norm_le_card (ρ := fun i => (hat t w - lay t w r) i) (by positivity) fun i => ?_
    simp only [PiLp.sub_apply, hat, lay, vector, mem_filter, mem_univ, true_and]
    split_ifs with h h'
    all_goals try simp only [Int.cast_zero, zero_div, sub_zero, abs_zero, le_refl]
    · have x := abs_le.1 (round_err (pair (word (w (slot t i)))).1)
      have y := abs_le.1 (e3 (slot t i))
      rw [turnBy, if_pos h', abs_le]
      simp only [words, slot] at x y ⊢
      constructor <;> linarith [x.1, x.2, y.1, y.2]
    · have x := abs_le.1 (round_err (pair (word (w (slot t i)))).2)
      have y := abs_le.1 (e4 (slot t i))
      rw [turnBy, if_neg h', abs_le]
      simp only [words, slot] at x y ⊢
      constructor <;> linarith [x.1, x.2, y.1, y.2]
  have one := norm_lay_one t w
  refine ⟨‖lay t w r‖, norm_nonneg _, ?_, (abs_norm_sub_norm_le _ _).trans a, ?_, ?_⟩
  · refine (abs_le_of_sq_le_sq' ((norm_lay_le t w r).trans ?_) (by norm_num)).2
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _).trans
      ((sum_le_sum fun j _ => pow_le_pow_left₀ (r0 j) (r1 j) 2).trans ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  · refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_right one (by positivity)) _)
    rw [ideal_eq_mirror, norm_lay_sq, norm_lay_sq, norm_lay_sq, ← sum_sub_distrib, sum_mul, mul_sum, ← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    split_ifs
    · rw [← sub_mul, abs_mul, abs_sq]
      exact (mul_le_mul_of_nonneg_right (e2 _) (sq_nonneg _)).trans_eq (by ring)
    · simp
  · have b : ‖lay t w r - ideal t w‖ ≤ ∑ j ∈ read t, gap (w j) + 2⁻¹ ^ 41 * √(len t) + 2⁻¹ ^ 32 * ‖ideal t w‖ := by
      rw [ideal_eq_mirror, lay_sub]
      refine (norm_lay_mono t w (g := fun j => gap (w j) + 2⁻¹ ^ 41 * 1 + 2⁻¹ ^ 32 * ray (w j)) fun j => by
        rw [mul_one]; exact e1 j).trans ?_
      rw [lay_add, lay_add, lay_smul, lay_smul]
      refine norm_add₃_le.trans (add_le_add (add_le_add ?_ ?_) ?_)
      · exact (abs_le_of_sq_le_sq' ((norm_lay_le t w _).trans (sum_sq_le_sq_sum_of_nonneg fun _ _ => gap_nonneg))
          (sum_nonneg fun _ _ => gap_nonneg)).2
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le one) (by positivity)
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have := norm_sub_le_norm_sub_add_norm_sub (hat t w) (lay t w r) (ideal t w)
    linarith

theorem kept_iff : (257 - t.val : ℤ) * 2 ^ 56 ≤ 4 * ∑ i, vector t (words w) i ^ 2 ↔ √(len t) / 2 ≤ ‖hat t w‖ := by
  have e : ((257 - t.val : ℤ) : ℝ) = len t := by
    rw [len, Nat.cast_sub (by omega)]; push_cast; rfl
  rw [← abs_of_nonneg (norm_nonneg (hat t w)), ← abs_of_nonneg (show 0 ≤ √(len t) / 2 by positivity), ← sq_le_sq, div_pow,
    (root_len t).2.2, norm_hat_sq, ← Int.cast_le (R := ℝ), Int.cast_mul, e, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  constructor <;> intro h <;> linarith

theorem wide_of (P : PairErr) (hw : InUnit w) (hk : w ∈ keptSet t) : √(len t) / 2 * (1 - slack) ≤ ‖ideal t w‖ := by
  obtain ⟨Y, -, -, a, b, -⟩ := vector_facts (t := t) P hw hk.1
  obtain ⟨m1, -, m3⟩ := root_len t
  have k := kept_iff.1 hk.2
  rw [← m3] at b
  generalize √(len t : ℝ) = M at *
  have X0 := norm_nonneg (ideal t w)
  generalize ‖ideal t w‖ = X at *
  by_contra c
  have c1 : X ^ 2 ≤ (M / 2 * (1 - slack)) ^ 2 := pow_le_pow_left₀ X0 (not_le.1 c).le 2
  have c2 : (M / 2 * (1 - 2.001 / 2 ^ 29)) ^ 2 ≤ Y ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) (by norm_num)) (by linarith [(abs_le.1 a).2]) 2
  have c3 := (abs_le.1 b).2
  have M2 : 1 ≤ M ^ 2 := by nlinarith
  rw [mul_pow, div_pow] at c1 c2
  unfold slack at c1
  generalize M ^ 2 = N at *
  norm_num at c1 c2 c3
  linarith

theorem rule_of (P : PairErr) : Rule := by
  intro t w hw
  refine ⟨wide_of P hw, fun hb h => ⟨hb, kept_iff.2 ?_⟩, fun hb => ?_⟩
  · obtain ⟨Y, Y0, -, a, b, -⟩ := vector_facts (t := t) P hw hb
    obtain ⟨m1, -, m3⟩ := root_len t
    rw [← m3] at b
    generalize √(len t : ℝ) = M at *
    generalize ‖ideal t w‖ = X at *
    have c1 : (M / 2 * (1 + slack)) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (mul_nonneg (by linarith) (by unfold slack; norm_num)) h 2
    have c2 : (M / 2 * (1 + 2.001 / 2 ^ 29)) ^ 2 ≤ Y ^ 2 := by
      have c3 := (abs_le.1 b).1
      have M2 : 1 ≤ M ^ 2 := by nlinarith
      rw [mul_pow, div_pow] at c1 ⊢
      unfold slack at c1
      generalize M ^ 2 = N at *
      norm_num at c1 c3 ⊢
      linarith
    have := (abs_le_of_sq_le_sq' c2 Y0).2
    linarith [(abs_le.1 a).1]
  · obtain ⟨Y, Y0, Y1, a, b, -⟩ := vector_facts (t := t) P hw hb
    obtain ⟨-, m2, -⟩ := root_len t
    have m : (len t : ℝ) ≤ 257 := by exact_mod_cast (len_mem t).2
    have x : ‖ideal t w‖ ^ 2 ≤ ∑ j ∈ read t, ray (w j) ^ 2 := ideal_eq_mirror t w ▸ norm_lay_le t w _
    have z : ‖hat t w‖ ^ 2 ≤ (Y + 1 / 10 ^ 7) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by have := (abs_le.1 a).2; norm_num at this ⊢; linarith) 2
    have y : Y ^ 2 ≤ 81 ^ 2 := pow_le_pow_left₀ Y0 Y1 2
    obtain ⟨b1, b2⟩ := abs_le.1 b
    rw [← norm_hat_sq]
    change _ ≤ ∑ j ∈ read t, ray (w j) ^ 2 + _
    generalize ‖ideal t w‖ ^ 2 = X at *
    norm_num at b1 b2 z y ⊢
    nlinarith

theorem small_gap (P : PairErr) (hw : InUnit w) (hk : w ∈ keptSet t) (h : ¬ 3 ≤ len t) : ∑ j ∈ read t, gap (w j) ≤ 2⁻¹ ^ 40 := by
  have e : read t = {0} := Finset.ext fun j => by
    have := (len_mem t).1
    simp only [read, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, Fin.val_zero]; omega
  have x : ‖ideal t w‖ ^ 2 ≤ ∑ j ∈ read t, ray (w j) ^ 2 := ideal_eq_mirror t w ▸ norm_lay_le t w _
  have a := wide_of P hw hk
  have m := (root_len t).1
  rw [e, sum_singleton] at x ⊢
  have b : 0.49 ≤ ray (w 0) := by
    refine le_trans ?_ (abs_le_of_sq_le_sq' x (sqrt_nonneg _)).2
    unfold slack at a; norm_num at a ⊢; linarith
  have r : 0 ≤ root := by unfold root; positivity
  refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (div_le_div_of_nonneg_left r (by norm_num) b)) r).trans ?_
  unfold root; norm_num

theorem part_eq (ω : Fin 257 → Reals) (t i : Fin 257) : (computed ω).part t i = vector t (words (ω t)) i := by
  rw [Vectors.part]
  split_ifs with h
  · rfl
  · rw [vector, if_neg h]

theorem norms_near {M X Y : ℝ} (m1 : 1 ≤ M) (X1 : 0.49 * M ≤ X) (Y0 : 0 ≤ Y)
    (e2 : |Y ^ 2 - X ^ 2| ≤ M ^ 2 * 2⁻¹ ^ 40 + 2⁻¹ ^ 32 * X ^ 2) : |Y - X| ≤ 2.05 * 2⁻¹ ^ 40 * M + 2⁻¹ ^ 32 * X := by
  have Xp : 0 < X := by linarith
  refine le_of_mul_le_mul_right ?_ Xp
  have f : |Y - X| * X ≤ |Y ^ 2 - X ^ 2| := by
    rw [sq_sub_sq, abs_mul, abs_of_pos (by linarith : 0 < Y + X), mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have g : M ^ 2 * 2⁻¹ ^ 40 ≤ 2.05 * M * X * 2⁻¹ ^ 40 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  calc _ ≤ 2.05 * M * X * 2⁻¹ ^ 40 + 2⁻¹ ^ 32 * X ^ 2 := by linarith
    _ = _ := by ring

theorem mirror_long {Z N A : ℝ} (z : 1 / 2 ≤ Z) (n1 : |N - Z| ≤ 1 / 2 ^ 29) (big : Z ^ 2 + N ^ 2 ≤ A ^ 2) (A0 : 0 ≤ A) :
    1.4142 * Z ≤ A := by
  refine (abs_le_of_sq_le_sq' (le_trans ?_ big) A0).2
  have a : (0.99999 * Z) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (by linarith) (by have := (abs_le.1 n1).1; norm_num at this; linarith) 2
  nlinarith [sq_nonneg Z]

theorem numbers {M X Y Z N D A Δ S G : ℝ} (m1 : 1 ≤ M) (k : M / 2 ≤ Z) (lo : M / 2 * (1 - slack) ≤ X) (Y0 : 0 ≤ Y)
    (e1 : |Z - Y| ≤ M * (1.0005 / 2 ^ 29)) (e2 : |Y ^ 2 - X ^ 2| ≤ M ^ 2 * 2⁻¹ ^ 40 + 2⁻¹ ^ 32 * X ^ 2)
    (e3 : D ≤ M * (1.0005 / 2 ^ 29) + S + 2⁻¹ ^ 41 * M + 2⁻¹ ^ 32 * X) (n1 : |N - Z| ≤ 1 / 2 ^ 29) (big : Z ^ 2 + N ^ 2 ≤ A ^ 2)
    (A0 : 0 ≤ A) (diff : Δ ≤ D + |N - X|) (G1 : 0 ≤ G) (G2 : S ≤ G + 2⁻¹ ^ 40) :
    0 < A ∧ 2 * Δ / A ≤ 2.83 / M * G + (6.05 + 2.83 / M) / 2 ^ 29 := by
  have X1 : 0.49 * M ≤ X := by unfold slack at lo; norm_num at lo ⊢; linarith
  have yx := norms_near m1 X1 Y0 e2
  have V := mirror_long (by linarith) n1 big A0
  have a0 : 0 < A := by linarith
  refine ⟨a0, ?_⟩
  rw [div_le_iff₀ a0]
  have c : 2 ≤ 2.83 / M * (1.4142 * Z) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; linarith
  have c0 : 0 ≤ 2.83 / M := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left V (by positivity))
  have c1 := mul_le_mul_of_nonneg_right c G1
  have nx : |N - X| ≤ |N - Z| + |Z - Y| + |Y - X| := (abs_sub_le N Y X).trans (add_le_add_left (abs_sub_le N Z Y) _)
  obtain ⟨y1, -⟩ := abs_le.1 yx
  obtain ⟨z1, -⟩ := abs_le.1 e1
  have e : (2.83 / M * G + (6.05 + 2.83 / M) / 2 ^ 29) * (1.4142 * Z) =
      2.83 / M * (1.4142 * Z) * G + 6.05 * 1.4142 / 2 ^ 29 * Z + 2.83 / M * (1.4142 * Z) / 2 ^ 29 := by ring
  rw [e]
  generalize 2.83 / M * (1.4142 * Z) = K at c c1 ⊢
  generalize K * G = L at c1 ⊢
  clear e V c0 big e2 lo
  linarith

theorem mirrorErr_of (P : PairErr) : MirrorErr := by
  intro ω t hw hk v
  set T := computed ω
  set N : ℝ := T.height t / 2 ^ 28 with hN
  set a : Vec 257 := hat t (ω t) + EuclideanSpace.single t (T.sign t * N) with ha
  have scale : Relation.real (T.mirror t) = (2 ^ 28 : ℝ) • a := by
    ext i
    simp only [Relation.real, Vectors.mirror, ha, hat, hN, part_eq, T, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      EuclideanSpace.single_apply, Vectors.height]
    split_ifs <;> push_cast <;> field_simp <;> ring
  obtain ⟨Y, Y0, -, e1, e2, e3⟩ := vector_facts (t := t) P hw hk.1
  obtain ⟨m1, -, m3⟩ := root_len t
  have k := kept_iff.1 hk.2
  have lo := wide_of P hw hk
  obtain ⟨s1, s2⟩ := T.sign_mul t
  have s2' : |(T.sign t : ℝ)| = 1 := by
    have : (T.sign t : ℝ) ^ 2 = 1 := by exact_mod_cast s2
    rw [← sqrt_sq_eq_abs, this, sqrt_one]
  have sq : √(T.square t) = 2 ^ 28 * ‖hat t (ω t)‖ := by
    rw [sqrt_eq_iff_mul_self_eq (by exact_mod_cast T.square_nonneg t) (by positivity), mul_mul_mul_comm, ← sq ‖_‖, norm_hat_sq,
      Vectors.square]
    simp only [part_eq, T]; push_cast; field_simp
  obtain ⟨h0, h1, h2⟩ := T.height_mem t
  have h0' : (0 : ℝ) ≤ T.height t := by exact_mod_cast h0
  have h3 : √(T.square t) ≤ T.height t + 1 / 2 := sqrt_le_iff.2 ⟨by positivity, by
    have : (T.square t : ℝ) - T.height t ≤ T.height t ^ 2 := by exact_mod_cast h1
    nlinarith⟩
  have n1 : |N - ‖hat t (ω t)‖| ≤ 1 / 2 ^ 29 := by
    rw [sq] at h2 h3
    rw [hN, abs_le]; constructor <;> linarith
  have N0 : 0 ≤ N := by positivity
  have cross : 0 ≤ (T.sign t : ℝ) * hat t (ω t) t := by
    have : (0 : ℝ) ≤ T.sign t * vector t (words (ω t)) t := by rw [← part_eq]; exact_mod_cast s1
    simp only [hat]; rw [← mul_div_assoc]; positivity
  have big : ‖hat t (ω t)‖ ^ 2 + N ^ 2 ≤ ‖a‖ ^ 2 := by
    rw [ha, norm_add_sq_real, EuclideanSpace.norm_single, Real.norm_eq_abs, abs_mul, s2', one_mul, sq_abs,
      EuclideanSpace.inner_single_right]
    simp only [conj_trivial]
    nlinarith [mul_nonneg cross N0]
  have diff : ‖a - mirror' ω t‖ ≤ ‖hat t (ω t) - ideal t (ω t)‖ + |N - ‖ideal t (ω t)‖| := by
    have e : EuclideanSpace.single t ((T.sign t : ℝ) * N) - EuclideanSpace.single t (T.sign t * ‖ideal t (ω t)‖) =
        (EuclideanSpace.single t (T.sign t * N - T.sign t * ‖ideal t (ω t)‖) : Vec 257) := by
      ext i; simp only [PiLp.sub_apply, EuclideanSpace.single_apply]; split_ifs <;> simp
    rw [ha, mirror', add_sub_add_comm, e]
    refine (norm_add_le _ _).trans_eq ?_
    rw [EuclideanSpace.norm_single, ← mul_sub, Real.norm_eq_abs, abs_mul, s2', one_mul]
  have G0 : 0 ≤ ∑ j ∈ read t, gap (ω t j) := sum_nonneg fun _ _ => gap_nonneg
  have wt : ∃ G' : ℝ, 0 ≤ G' ∧ ∑ j ∈ read t, gap (ω t j) ≤ G' + 2⁻¹ ^ 40 ∧ weight t (ω t) = 2.83 / √(len t) * G' := by
    rw [weight]
    split_ifs with h
    · exact ⟨_, G0, le_add_of_nonneg_right (by positivity), rfl⟩
    · exact ⟨0, le_rfl, by rw [zero_add]; exact small_gap P hw hk h, (mul_zero _).symm⟩
  obtain ⟨G, G1, G2, G3⟩ := wt
  rw [← m3] at e2
  rw [reflection_eq, reflection_eq, scale, house_smul (by positivity), G3]
  obtain ⟨a0, fin⟩ := numbers m1 k lo Y0 e1 e2 e3 n1 big (norm_nonneg a) diff G1 G2
  exact (house_sub (norm_pos_iff.1 a0) _ v).trans (mul_le_mul_of_nonneg_right fin (norm_nonneg v))

end Pingo.Scores.Twist
