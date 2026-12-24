import LowerBounds.Joint.Statement.ShortPieces

/-! # Images of finite weights, their distances, and tails -/

open Finset

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint

open Real MeasureTheory Set.Notation
variable {Ω Ω' T U : Type} [Fintype Ω] [Fintype Ω']

/-- The image of the weights `w` under `g`. -/
noncomputable abbrev img (w : Ω → ℝ) (g : Ω → T) (t : T) : ℝ := pr w fun ω => g ω = t

theorem img_nonneg {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (g : Ω → T) (t : T) : 0 ≤ img w g t :=
  sum_nonneg fun ω _ => by split_ifs; exacts [hw ω, le_rfl]

theorem img_mono {w w' : Ω → ℝ} (h : ∀ ω, w ω ≤ w' ω) (g : Ω → T) (t : T) : img w g t ≤ img w' g t :=
  sum_le_sum fun ω _ => by split_ifs; exacts [h ω, le_rfl]

theorem img_zero (w : Ω → ℝ) {g : Ω → T} {S : Finset T} (h : ∀ ω, g ω ∈ S) {t : T} (ht : t ∉ S) : img w g t = 0 :=
  sum_eq_zero fun ω _ => if_neg fun (e : g ω = t) => ht (e ▸ h ω)

theorem sum_img (w : Ω → ℝ) {g : Ω → T} {S : Finset T} (h : ∀ ω, g ω ∈ S) (ψ : T → ℝ) :
    ∑ t ∈ S, ψ t * img w g t = ∑ ω, w ω * ψ (g ω) := by
  classical
  simp only [img, pr, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [sum_eq_single (g ω) (fun t _ c => by rw [if_neg c.symm, mul_zero]) (fun c => absurd (h ω) c), if_pos rfl, mul_comm]

/-- The distance of two images for a cost. -/
noncomputable def dist' (cost : ℝ → ℝ → ℝ) (w : Ω → ℝ) (g : Ω → T) (w' : Ω' → ℝ) (g' : Ω' → T) : ℝ :=
  ∑ᶠ t, cost (img w g t) (img w' g' t)

theorem dist'_eq {cost : ℝ → ℝ → ℝ} (c0 : cost 0 0 = 0) (w : Ω → ℝ) (w' : Ω' → ℝ) {g : Ω → T} {g' : Ω' → T} {S : Finset T}
    (h : ∀ ω, g ω ∈ S) (h' : ∀ ω, g' ω ∈ S) : dist' cost w g w' g' = ∑ t ∈ S, cost (img w g t) (img w' g' t) :=
  finsum_eq_sum_of_support_subset _ fun t ht => by
    by_contra c
    exact ht (by simp only [img_zero w h c, img_zero w' h' c, c0])

/-- A cost that merging outcomes does not raise. -/
structure Merges (cost : ℝ → ℝ → ℝ) : Prop where
  zero : cost 0 0 = 0
  sum : ∀ {T : Type} (S : Finset T) (x y : T → ℝ), (∀ t, 0 ≤ x t) → (∀ t, 0 ≤ y t) →
    cost (∑ t ∈ S, x t) (∑ t ∈ S, y t) ≤ ∑ t ∈ S, cost (x t) (y t)

theorem merges_H : Merges costH := ⟨by simp [costH], fun S x y hx hy => by
  have := Real.sum_sqrt_mul_sqrt_le S hx hy
  simp only [costH, sub_sq, sq_sqrt (hx _), sq_sqrt (hy _), sq_sqrt (sum_nonneg fun t _ => hx t),
    sq_sqrt (sum_nonneg fun t _ => hy t), sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum]
  linarith⟩

theorem merges_L : Merges costL := ⟨by simp [costL], fun S x y _ _ => by
  rw [costL, ← sum_sub_distrib]; exact abs_sum_le_sum_abs _ _⟩

theorem dist'_map {cost : ℝ → ℝ → ℝ} (hc : Merges cost) {w : Ω → ℝ} {w' : Ω' → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (hw' : ∀ ω, 0 ≤ w' ω) (g : Ω → T) (g' : Ω' → T) (φ : T → U) :
    dist' cost w (fun ω => φ (g ω)) w' (fun ω => φ (g' ω)) ≤ dist' cost w g w' g' := by
  classical
  set S := univ.image g ∪ univ.image g'
  have h : ∀ ω, g ω ∈ S := fun ω => by simp [S]
  have h' : ∀ ω, g' ω ∈ S := fun ω => by simp [S]
  have e : ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (g : Ω → T), (∀ ω, g ω ∈ S) → ∀ u,
      img w (fun ω => φ (g ω)) u = ∑ t ∈ S.filter (φ · = u), img w g t := fun w g h u => by
    rw [sum_filter, sum_congr rfl fun t _ => show _ = (if φ t = u then 1 else 0) * img w g t by split_ifs <;> simp,
      sum_img w h]
    exact sum_congr rfl fun ω _ => by split_ifs <;> simp
  rw [dist'_eq hc.zero w w' h h', dist'_eq hc.zero w w' (S := S.image φ) (fun ω => mem_image_of_mem φ (h ω))
    fun ω => mem_image_of_mem φ (h' ω), ← sum_fiberwise_of_maps_to (t := S.image φ) (g := φ) fun t => mem_image_of_mem φ]
  exact sum_le_sum fun u _ => by
    rw [e w g h, e w' g' h']; exact hc.sum _ _ _ (img_nonneg hw g) (img_nonneg hw' g')

/-- A value and its shift by one are far apart in Hellinger distance. -/
theorem shift_H {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (X : Ω → ℝ) (t : ℝ) :
    2 * t * ∑ ω, w ω - t ^ 2 * (∑ ω, w ω + 4 * ∑ ω, w ω * X ω ^ 2) ≤ dist' costH w X w fun ω => X ω + 1 := by
  classical
  set S := univ.image X ∪ univ.image fun ω => X ω + 1
  have h : ∀ ω, X ω ∈ S := fun ω => by simp [S]
  have h' : ∀ ω, X ω + 1 ∈ S := fun ω => by simp [S]
  rw [dist'_eq merges_H.zero w w h h']
  have := sum_le_sum (s := S) fun u _ => show (2 * t * (u - 1 / 2) - 2 * t ^ 2 * (u - 1 / 2) ^ 2) * img w (fun ω => X ω + 1) u -
      (2 * t * (u - 1 / 2) + 2 * t ^ 2 * (u - 1 / 2) ^ 2) * img w X u ≤ costH (img w X u) (img w (fun ω => X ω + 1) u) by
    have a := sq_sqrt (img_nonneg hw X u); have b := sq_sqrt (img_nonneg hw (fun ω => X ω + 1) u)
    unfold costH
    generalize √(img w X u) = x at *; generalize √(img w (fun ω => X ω + 1) u) = y at *
    rw [← a, ← b]
    nlinarith [sq_nonneg (y - x - t * (u - 1 / 2) * (x + y)), sq_nonneg (t * (u - 1 / 2) * (x - y))]
  rw [sum_sub_distrib, sum_img w h', sum_img w h, ← sum_sub_distrib] at this
  refine le_trans (le_of_eq ?_) this
  simp only [mul_sum, mul_add, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun ω _ => by ring

theorem ramp (s t : ℝ) (h : s ≤ t) : (3 * t - t ^ 3) - (3 * s - s ^ 3) ≤
    (3 * max (-1) (min t 1) - max (-1) (min t 1) ^ 3) - (3 * max (-1) (min s 1) - max (-1) (min s 1) ^ 3) := by
  have up : ∀ x y : ℝ, 1 ≤ x → x ≤ y → 3 * y - y ^ 3 ≤ 3 * x - x ^ 3 := fun x y a b => by
    nlinarith [mul_nonneg (sub_nonneg.2 b) (show 0 ≤ x ^ 2 + x * y + y ^ 2 - 3 by nlinarith)]
  have dn : ∀ x y : ℝ, y ≤ -1 → x ≤ y → 3 * y - y ^ 3 ≤ 3 * x - x ^ 3 := fun x y a b => by
    nlinarith [mul_nonneg (sub_nonneg.2 b) (show 0 ≤ x ^ 2 + x * y + y ^ 2 - 3 by nlinarith)]
  rcases le_total t 1 with a | a <;> rcases le_total s 1 with b | b <;> rcases le_total (-1) t with c | c <;>
    rcases le_total (-1) s with d | d <;> simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, a, b, c, d,
      show (-1 : ℝ) ≤ 1 by norm_num] <;>
    first | linarith | linarith [dn s t c h] | linarith [dn s (-1) le_rfl d] | linarith [up s t b h] |
      linarith [up 1 t le_rfl a] | linarith [up 1 t le_rfl a, dn s (-1) le_rfl d] |
      exact le_of_eq (by rw [le_antisymm c (d.trans h)]) | exact le_of_eq (by rw [le_antisymm (h.trans a) b])

/-- A value and its shift by one are far apart in `L¹` distance. -/
theorem shift_L (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (X : Ω → ℝ) {r : ℝ} (hr : 0 < r) :
    3 / (2 * r ^ 3) * ((r ^ 2 - 1 / 12) * ∑ ω, w ω - ∑ ω, w ω * X ω ^ 2) ≤ dist' costL w X w fun ω => X ω + 1 := by
  classical
  set S := univ.image X ∪ univ.image fun ω => X ω + 1
  have h : ∀ ω, X ω ∈ S := fun ω => by simp [S]
  have h' : ∀ ω, X ω + 1 ∈ S := fun ω => by simp [S]
  let φ : ℝ → ℝ := fun u => (3 * max (-1) (min ((u - 1 / 2) / r) 1) - max (-1) (min ((u - 1 / 2) / r) 1) ^ 3) / 2
  have b : ∀ u, |φ u| ≤ 1 := fun u => by
    have l : -1 ≤ max (-1) (min ((u - 1 / 2) / r) 1) := le_max_left _ _
    have g : max (-1) (min ((u - 1 / 2) / r) 1) ≤ 1 := max_le (by norm_num) (min_le_right _ _)
    simp only [φ]
    generalize max (-1) (min ((u - 1 / 2) / r) 1) = x at *
    rw [abs_le]; constructor <;> nlinarith [mul_nonneg (sq_nonneg (x + 1)) (sub_nonneg.2 g), mul_nonneg (sq_nonneg (x - 1)) (neg_le_iff_add_nonneg.1 l)]
  rw [dist'_eq merges_L.zero w w h h']
  have := sum_le_sum (s := S) fun u _ => show φ u * img w (fun ω => X ω + 1) u - φ u * img w X u ≤
      costL (img w X u) (img w (fun ω => X ω + 1) u) by
    rw [← mul_sub, costL, abs_sub_comm]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (b u))
  rw [sum_sub_distrib, sum_img w h', sum_img w h, ← sum_sub_distrib] at this
  refine le_trans ?_ this
  rw [mul_sum, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun ω _ => ?_
  have := ramp ((X ω - 1 / 2) / r) ((X ω + 1 - 1 / 2) / r) (div_le_div_of_nonneg_right (by linarith) hr.le)
  have e : 3 / (2 * r ^ 3) * ((r ^ 2 - 1 / 12) * w ω - w ω * X ω ^ 2) = w ω * (((3 * ((X ω + 1 - 1 / 2) / r) -
      ((X ω + 1 - 1 / 2) / r) ^ 3) - (3 * ((X ω - 1 / 2) / r) - ((X ω - 1 / 2) / r) ^ 3)) / 2) := by field_simp; ring
  rw [e, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by simp only [φ]; linarith) (hw ω)

/-- Sub-Gaussian tails bound the excess of the square over any level. -/
theorem excess_le {w : Ω → ℝ} {X : Ω → ℝ} {v s : ℝ} (v0 : 0 < v) (s0 : 0 ≤ s)
    (h : ∀ r, 0 ≤ r → pr w (fun ω => r < |X ω|) ≤ 2 * exp (-r ^ 2 / (2 * v))) :
    ∑ ω, w ω * max 0 (X ω ^ 2 - s) ≤ 4 * v * exp (-s / (2 * v)) := by
  classical
  have one : ∀ y : ℝ, IntegrableOn ((Set.Iio y).indicator fun _ => (1 : ℝ)) (Set.Ioi s) ∧
      ∫ t in Set.Ioi s, (Set.Iio y).indicator (fun _ => (1 : ℝ)) t = max 0 (y - s) := fun y => by
    have e : Set.Iio y ∩ Set.Ioi s = Set.Ioo s y := by ext; simp [and_comm]
    refine ⟨(integrable_indicator_iff measurableSet_Iio).2 ?_, ?_⟩
    · rw [IntegrableOn, Measure.restrict_restrict measurableSet_Iio, e]; exact integrableOn_const (by simp)
    · rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, e]; simp [max_comm]
  have c : -(2 * v)⁻¹ < 0 := by simpa using v0
  have i2 := integrableOn_exp_mul_Ioi c s
  rw [sum_congr rfl fun ω _ => by rw [← (one _).2, ← integral_const_mul],
    ← integral_finset_sum _ fun ω _ => (one _).1.const_mul _]
  refine (setIntegral_mono_on (integrable_finset_sum _ fun ω _ => (one _).1.const_mul _) (i2.const_mul 2)
    measurableSet_Ioi fun t ht => ?_).trans (le_of_eq ?_)
  · have t0 : 0 ≤ t := s0.trans (le_of_lt ht)
    have := h (√t) (sqrt_nonneg t)
    rw [sq_sqrt t0] at this
    refine le_trans (le_of_eq (sum_congr rfl fun ω _ => ?_)) (this.trans (le_of_eq (by congr 2; ring)))
    simp only [Set.indicator, Set.mem_Iio, sqrt_lt' , ← sqrt_sq_eq_abs, sqrt_lt_sqrt_iff t0]
    split_ifs <;> simp
  · rw [integral_const_mul, integral_exp_mul_Ioi c]
    field_simp; ring_nf

end LowerBounds.Joint
