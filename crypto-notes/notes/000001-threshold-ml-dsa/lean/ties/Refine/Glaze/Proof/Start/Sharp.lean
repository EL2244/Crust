import Refine.Glaze.Statement.Parts.Start
import Refine.Glaze.Proof.Listed.Roots
import Refine.Glaze.Proof.Start.Real
/-! # The starts have 21 bits -/
noncomputable section
namespace Refine.Glaze.Start
open Finset Real Common.Spectrum _root_.Glaze _root_.Glaze.Proof
open Listed (cosine atRoot weight atRoot_near cos_err)

/-- The element with 96 bits after the point. -/
abbrev real (a : Wide) : Elt := fun t => a t / 2 ^ 96
theorem within_eq {x low high : ℤ} (a : low ≤ x) (b : x ≤ high) : within x low high = x := by unfold within; omega
theorem fold (f : ℕ → ℝ) : ∑ t : Fin 128, twice t * f t = f 0 + 2 * ∑ t ∈ Ico 1 128, f t := by
  have : ∑ t : Fin 128, twice t * f t = ∑ t ∈ range 128, (if t = 0 then 1 else 2) * f t := by
    rw [← Fin.sum_univ_eq_sum_range fun t => (if t = 0 then 1 else 2) * f t]
    exact sum_congr rfl fun t _ => by simp only [twice, Fin.ext_iff, Fin.val_zero]
  rw [this, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by norm_num), if_pos rfl, one_mul, mul_sum]
  exact congrArg _ (sum_congr rfl fun t ht => by rw [if_neg (by have := (mem_Ico.1 ht).1; omega)])

variable {a : Wide}
theorem half_near (h : ∀ t, |sym (real a) t| ≤ 2.5) (t : Fin 128) : |(half a t : ℝ) - 2 ^ 56 * sym (real a) t| ≤ 1 := by
  have b := abs_le.1 (h t)
  suffices ∀ x : ℤ, |(x : ℝ) - 2 ^ 56 * sym (real a) t| ≤ 1 → |(within x (-2 ^ 58) (2 ^ 58) : ℝ) - 2 ^ 56 * sym (real a) t| ≤ 1 by
    refine this _ ?_
    unfold sym real
    split_ifs
    · obtain ⟨c, d⟩ := floor_near (a 0) (2 ^ 40) (by norm_num)
      push_cast at c d; rw [abs_le]; constructor <;> linarith
    · obtain ⟨c, d⟩ := floor_near (a (.ofNat 256 t)) (2 ^ 41) (by norm_num)
      obtain ⟨e, f⟩ := floor_near (a (.ofNat 256 (256 - t))) (2 ^ 41) (by norm_num)
      push_cast at c d e f ⊢; rw [abs_le]; constructor <;> linarith
  intro x hx
  have c := abs_le.1 hx
  rwa [within_eq (by exact_mod_cast (by linarith : (-2 ^ 58 : ℝ) ≤ x)) (by exact_mod_cast (by linarith : (x : ℝ) ≤ 2 ^ 58))]
/-- The way to the roots. -/
theorem there (h : ∀ z, 0 ≤ vals (sym (real a)) z ∧ vals (sym (real a)) z ≤ 2.5) (z : Fin 128) :
    |((atRoot (half a) z / 2 ^ 40 : ℤ) : ℝ) - 2 ^ 64 * vals (sym (real a)) z| ≤ 429 * 2 ^ 16 := by
  obtain ⟨each, all⟩ := sizes h
  let A (t : ℕ) : ℝ := 2 ^ 56 * sym (real a) (.ofNat 128 t)
  have eA (t : Fin 128) : A t = 2 ^ 56 * sym (real a) t := by simp only [A, Fin.ofNat_val_eq_self]
  have near (t : Fin 128) : |(half a t : ℝ) - A t| ≤ 1 := eA t ▸ half_near each t
  have n := atRoot_near (half a) A 1 (fun t ht => near ⟨t, ht⟩) z
  have v : A 0 + 2 * ∑ t ∈ Ico 1 128, A t * cos (π * t * (2 * (z : ℕ) + 1) / 256) = 2 ^ 56 * vals (sym (real a)) z := by
    have := fold fun t => A t * cos (π * t * (2 * (z : ℕ) + 1) / 256)
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, cos_zero, mul_one] at this
    rw [← this, vals, mul_sum]
    exact sum_congr rfl fun t _ => by rw [eA, cs_eq]; ring
  have w : (weight (half a) : ℝ) ≤ 2 ^ 56 * 22.5 + 256 := by
    have := fold fun t => |(half a t : ℝ)|
    rw [weight]; push_cast; rw [← this]
    refine (sum_le_sum (g := fun t => 2 ^ 56 * (twice t * |sym (real a) t|) + 2) fun t _ => ?_).trans ?_
    · have b : |(half a t : ℝ)| ≤ 2 ^ 56 * |sym (real a) t| + 1 := by
        have := abs_sub_abs_le_abs_sub (half a t : ℝ) (A t)
        rw [eA, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 56), ← eA] at this
        linarith [near t]
      unfold twice; split_ifs <;> linarith
    · rw [sum_add_distrib, ← mul_sum]; simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; linarith
  rw [v, abs_le] at n
  obtain ⟨c, d⟩ := floor_near (atRoot (half a) z) (2 ^ 40) (by norm_num)
  push_cast at c d
  rw [abs_le]; constructor <;> linarith [n.1, n.2]
/-- The way back. -/
theorem home (rooted : Bool) {M : ℝ} (h : ∀ z : Fin 128, |(image rooted a z : ℝ)| ≤ M * 2 ^ 48) (j : Fin 256) : ∃ y : ℝ,
    value (real (start rooted a)) j = y ∧ |y - image rooted a (twin j) / 2 ^ 48| ≤ 255 * (19 * M / 2 ^ 48 + 2⁻¹ ^ 96) := by
  have adj : SelfAdjoint (real (start rooted a)) := fun m hm => by
    have m0 : m.val ≠ 0 := fun e => hm (Fin.ext e)
    have e : (-m).val = 256 - m.val := by rw [Fin.val_neg, if_neg hm]
    have := m.2
    simp only [real, start, e]
    split_ifs <;> first | omega | (rw [show 256 - (256 - m.val) = m.val by omega]; push_cast; ring) | (push_cast; ring)
  refine ⟨_, (Complex.conj_eq_iff_re.1 (conj_value adj j)).symm, ?_⟩
  rw [value_re, ← congrFun (vals_coef fun z => (image rooted a z : ℝ) / 2 ^ 48) (twin j)]
  refine vals_near (fun t => ?_) _
  have e : sym (real (start rooted a)) t = back rooted a t / 2 ^ 96 := by
    have := t.2
    unfold sym real start
    by_cases h0 : t.val = 0
    · simp [h0]
    · simp only [if_neg h0, Fin.val_ofNat, Nat.mod_eq_of_lt (show t.val < 256 by omega), Nat.mod_eq_of_lt (show 256 - t.val < 256 by omega)]
      rw [if_pos this, if_neg (by omega), if_neg (by omega), show 256 - (256 - t.val) = t.val by omega]; push_cast; ring
  have n : |((∑ z ∈ range 128, image rooted a z * cosine t z : ℤ) : ℝ) - ∑ z : Fin 128, image rooted a z * (2 ^ 48 * cs t z)| ≤
      128 * (M * 2 ^ 48 * 19) := by
    push_cast
    rw [← Fin.sum_univ_eq_sum_range fun z => (image rooted a z : ℝ) * cosine t z, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (M * 2 ^ 48 * 19) fun z _ => ?_).trans (by simp))
    rw [← mul_sub, abs_mul, cs_eq]
    exact mul_le_mul (h z) (cos_err t z) (abs_nonneg _) ((abs_nonneg _).trans (h z))
  have s : ∑ z : Fin 128, (image rooted a z : ℝ) * (2 ^ 48 * cs t z) = 2 ^ 96 * ∑ z : Fin 128, image rooted a z / 2 ^ 48 * cs t z := by
    rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
  obtain ⟨c, d⟩ := floor_near (∑ z ∈ range 128, image rooted a z * cosine t z) (2 ^ 7) (by norm_num)
  rw [s, abs_le] at n
  rw [e, back, coef, abs_le]
  simp only [Int.cast_pow, Int.cast_ofNat] at c d
  constructor <;> linarith [n.1, n.2]

theorem image_reciprocal {z : ℕ} {v : ℝ} (v0 : 2⁻¹ ^ 11 ≤ v) (v1 : v ≤ 2.5) (h : |((atRoot (half a) z / 2 ^ 40 : ℤ) : ℝ) - 2 ^ 64 * v| ≤ 429 * 2 ^ 16) :
    |v * (image false a z / 2 ^ 48) - 1| ≤ 2⁻¹ ^ 27 ∧ |(image false a z : ℝ)| ≤ 2051 * 2 ^ 48 := by
  have b := abs_le.1 h
  norm_num at v0
  have := quotient_near (e := 2⁻¹ ^ 28) (M := 2051) v1 (by norm_num) (by norm_num) (h.trans (by linarith)) (by norm_num) (by linarith)
  simp only [image, Bool.false_eq_true, if_false]
  have low : (2 : ℤ) ^ 44 ≤ atRoot (half a) z / 2 ^ 40 := by exact_mod_cast (by linarith : (2 ^ 44 : ℝ) ≤ (atRoot (half a) z / 2 ^ 40 : ℤ))
  rw [if_neg (by omega), within_eq low
    (by exact_mod_cast (by linarith : ((atRoot (half a) z / 2 ^ 40 : ℤ) : ℝ) ≤ 2 ^ 66))]
  exact ⟨this.1.trans (by norm_num), this.2⟩
theorem image_root {z : ℕ} {v : ℝ} (v0 : 2⁻¹ ^ 19 ≤ v) (v1 : v ≤ 2.5) (h : |((atRoot (half a) z / 2 ^ 40 : ℤ) : ℝ) - 2 ^ 64 * v| ≤ 429 * 2 ^ 16) :
    |√v * (image true a z / 2 ^ 48) - 1| ≤ 0.85 * 2⁻¹ ^ 21 ∧ |(image true a z : ℝ)| ≤ 1026 * 2 ^ 48 := by
  have b := abs_le.1 h
  norm_num at v0
  simp only [image, if_true]
  have low : (2 : ℤ) ^ 44 ≤ atRoot (half a) z / 2 ^ 40 := by exact_mod_cast (by linarith : (2 ^ 44 : ℝ) ≤ (atRoot (half a) z / 2 ^ 40 : ℤ))
  rw [if_neg (by omega), within_eq low
    (by exact_mod_cast (by linarith : ((atRoot (half a) z / 2 ^ 40 : ℤ) : ℝ) ≤ 2 ^ 66))]
  generalize atRoot (half a) z / 2 ^ 40 = V at b ⊢
  have V0 : 0 ≤ V * 2 ^ 64 := by exact_mod_cast (by linarith : (0 : ℝ) ≤ V * 2 ^ 64)
  have n : (((V * 2 ^ 64).toNat : ℕ) : ℝ) = V * 2 ^ 64 := by exact_mod_cast Int.toNat_of_nonneg V0
  have s1 : (((V * 2 ^ 64).sqrt : ℤ) : ℝ) ≤ √(V * 2 ^ 64) := n ▸ Real.nat_sqrt_le_real_sqrt
  have s2 : √(V * 2 ^ 64) ≤ (((V * 2 ^ 64).sqrt : ℤ) : ℝ) + 1 := n ▸ Real.real_sqrt_le_nat_sqrt_succ
  have u0 : 1 / 1024 ≤ √v := le_sqrt_of_sq_le (by linarith)
  have sq := sq_sqrt (show 0 ≤ v by linarith)
  have up : √(V * 2 ^ 64) ≤ 2 ^ 64 * √v * (1 + 0.84 / 2 ^ 21) := sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, mul_pow, sq]; linarith⟩
  have down : 2 ^ 64 * √v * (1 - 0.84 / 2 ^ 21) ≤ √(V * 2 ^ 64) := le_sqrt_of_sq_le (by rw [mul_pow, mul_pow, sq]; linarith)
  have near : |(((V * 2 ^ 64).sqrt : ℤ) : ℝ) - 2 ^ 64 * √v| ≤ 2 ^ 64 * √v * (0.841 / 2 ^ 21) := by
    generalize (((V * 2 ^ 64).sqrt : ℤ) : ℝ) = s, √(V * 2 ^ 64) = r, √v = u at s1 s2 up down u0 ⊢
    rw [abs_le]; norm_num at up down ⊢; constructor <;> linarith
  have := quotient_near (s := (V * 2 ^ 64).sqrt) (u := √v) (e := 0.841 / 2 ^ 21) (M := 1026)
    (sqrt_le_iff.2 ⟨by norm_num, by linarith⟩) (by norm_num) (by norm_num) near (by norm_num) (by linarith)
  exact ⟨this.1.trans (by norm_num), this.2⟩

/-- Both errors together, at the weight u of the root. -/
theorem joined {u y w : ℝ} {x : ℂ} {e f : ℝ} (u0 : 0 ≤ u) (hx : x = y) (h1 : |y - w| ≤ e) (h2 : |u * w - 1| ≤ f) : ‖u * x - 1‖ ≤ u * e + f := by
  rw [hx, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    show u * y - 1 = u * (y - w) + (u * w - 1) by ring]
  exact (abs_add_le _ _).trans (add_le_add (by rw [abs_mul, abs_of_nonneg u0]; exact mul_le_mul_of_nonneg_left h1 u0) h2)
theorem sharp : Sharp := by
  intro a v
  have range {low : ℝ} (h : ∀ j, low ≤ (v a j).re ∧ (v a j).re ≤ 2.5) (z : Fin 128) : low ≤ vals (sym (real a)) z ∧ vals (sym (real a)) z ≤ 2.5 := by
    have := h (z.castLE (by norm_num)); rwa [value_re, twin_low] at this
  refine ⟨fun h j => ?_, fun h j => ?_⟩
  · have r := range h
    have i (z : Fin 128) := image_reciprocal (r z).1 (r z).2 (there (fun z => ⟨le_trans (by positivity) (r z).1, (r z).2⟩) z)
    obtain ⟨y, e, n⟩ := home false (fun z => (i z).2) j
    have := joined (le_trans (by positivity) (r (twin j)).1) e n (i (twin j)).1
    rw [← value_re] at this
    exact this.trans (by have := (h j).2; norm_num at this ⊢; linarith)
  · have r := range h
    have i (z : Fin 128) := image_root (r z).1 (r z).2 (there (fun z => ⟨le_trans (by positivity) (r z).1, (r z).2⟩) z)
    obtain ⟨y, e, n⟩ := home true (fun z => (i z).2) j
    have := joined (sqrt_nonneg _) e n (i (twin j)).1
    rw [← value_re] at this
    have s : √(value (real a) j).re ≤ 1.6 := sqrt_le_iff.2 ⟨by norm_num, (h j).2.trans (by norm_num)⟩
    exact this.trans (by norm_num at s ⊢; linarith)

end Refine.Glaze.Start
