import Quantum.Proof.OpensAddressBase
/-! # The mean over secrets, and the blocks of a map that reads one key -/
noncomputable section
namespace Quantum.Opened.Addr
open Classical Finset Function
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
variable {Y J K C B B' : Type} [Fintype Y] [Fintype J] [Fintype K] [Fintype B] [Fintype B']

variable (c : Ctx J K Y C) (Θ : Set J)
/-- The secrets that fit under k and have the cells of y on Θ. -/
def cls (k : J → K) (y : Y) : Finset Y := univ.filter fun y' => c.fit (k, y') ∧ c.same Θ y' y
theorem cnd_apply (f : Vc J K Y B) (w b) :
    c.cnd Θ f w b = if c.fit w then (∑ y ∈ cls c Θ w.1 w.2, f (w.1, y) b) / (cls c Θ w.1 w.2).card else 0 := rfl
theorem cls_congr {k y y'} (h : c.same Θ y' y) : cls c Θ k y' = cls c Θ k y :=
  filter_congr fun _ _ => and_congr_right fun _ =>
    ⟨fun a j hj => (a j hj).trans (h j hj), fun a j hj => (a j hj).trans (h j hj).symm⟩
theorem cls_card {k y} (h : c.fit (k, y)) : ((cls c Θ k y).card : ℂ) ≠ 0 := by
  have m : y ∈ cls c Θ k y := mem_filter.2 ⟨mem_univ _, h, fun _ _ => rfl⟩
  exact_mod_cast (card_pos.2 ⟨y, m⟩).ne'
theorem cnd_add (f g : Vc J K Y B) : c.cnd Θ (f + g) = c.cnd Θ f + c.cnd Θ g := by
  funext w b
  simp only [cnd_apply, Pi.add_apply]
  split_ifs <;> simp [sum_add_distrib, add_div]
theorem cnd_zero : c.cnd Θ (0 : Vc J K Y B) = 0 := by funext w b; simp [cnd_apply]
theorem cnd_fix {f : Vc J K Y B} (h0 : ∀ w, ¬ c.fit w → f w = 0)
    (h : ∀ k y y', c.fit (k, y') → c.fit (k, y) → c.same Θ y' y → f (k, y') = f (k, y)) : c.cnd Θ f = f := by
  funext w b
  rw [cnd_apply]
  split_ifs with hw
  · rw [sum_congr rfl fun y hy => congrFun (h w.1 w.2 y (mem_filter.1 hy).2.1 hw (mem_filter.1 hy).2.2) b, sum_const,
      nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (cls_card c Θ hw)
  · simp [h0 w hw]
theorem cnd_inv {j : J} (hc : ∀ (w : (J → K) × Y) κ, c.fit (update w.1 j κ, w.2) ↔ c.fit w) {f : Vc J K Y B} (h : Inv j f) :
    Inv j (c.cnd Θ f) := fun w κ => by
  funext b
  have e : cls c Θ (update w.1 j κ) w.2 = cls c Θ w.1 w.2 := filter_congr fun y _ => and_congr_left fun _ => hc (w.1, y) κ
  simp only [cnd_apply, hc w κ, e]
  congr 2
  exact sum_congr rfl fun y _ => congrFun (h (w.1, y) κ) b
theorem ip_cnd (f : Vc J K Y B) : ip (c.cnd Θ f) (f - c.cnd Θ f) = 0 := by
  rw [ip, Fintype.sum_prod_type]
  refine sum_eq_zero fun k _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun b _ => ?_
  let g : Y → Θ → C := fun y j => c.cell y j
  rw [← sum_filter_add_sum_filter_not univ fun y => c.fit (k, y), sum_eq_zero (s := univ.filter fun y => ¬ c.fit (k, y))
    fun y hy => by simp [cnd_apply, (mem_filter.1 hy).2], add_zero,
    ← sum_fiberwise_of_maps_to (g := g) (t := (univ.filter fun y => c.fit (k, y)).image g) fun _ h => mem_image_of_mem g h]
  refine sum_eq_zero fun t ht => ?_
  obtain ⟨y₀, h₀, rfl⟩ := mem_image.1 ht
  have e : (univ.filter fun y => c.fit (k, y)).filter (fun y => g y = g y₀) = cls c Θ k y₀ := by
    rw [filter_filter]
    exact filter_congr fun y _ => and_congr_right fun _ =>
      ⟨fun a j hj => congrFun a ⟨j, hj⟩, fun a => funext fun j => a j.1 j.2⟩
  have m : ∀ y ∈ cls c Θ k y₀, c.cnd Θ f (k, y) b = (∑ y ∈ cls c Θ k y₀, f (k, y) b) / (cls c Θ k y₀).card := fun y hy => by
    rw [cnd_apply, if_pos (mem_filter.1 hy).2.1, cls_congr c Θ (mem_filter.1 hy).2.2]
  rw [e, sum_congr rfl fun y hy => by rw [Pi.sub_apply, Pi.sub_apply, m y hy], ← mul_sum, sum_sub_distrib, sum_const,
    nsmul_eq_mul, mul_div_cancel₀ _ (cls_card c Θ (mem_filter.1 h₀).2), sub_self, mul_zero]
theorem sq_cnd (f : Vc J K Y B) : sq f = sq (c.cnd Θ f) + sq (f - c.cnd Θ f) := by
  rw [← sq_add_of_ip (ip_cnd c Θ f), add_sub_cancel]
theorem sq_cnd_le (f : Vc J K Y B) : sq (c.cnd Θ f) ≤ sq f := by linarith [sq_cnd c Θ f, sq_nonneg' (f - c.cnd Θ f)]
theorem nm_cnd_rest (f : Vc J K Y B) : nm (f - c.cnd Θ f) ≤ nm f :=
  nm_mono (by linarith [sq_cnd c Θ f, sq_nonneg' (c.cnd Θ f)])

/-! ## Maps -/
def ap (O : Maps J K Y B B') (f : Vc J K Y B) : Vc J K Y B' := fun w => O w (f w)
theorem ap_add (O : Maps J K Y B B') (f g : Vc J K Y B) : ap O (f + g) = ap O f + ap O g := funext fun _ => map_add ..
theorem ap_sub (O : Maps J K Y B B') (f g : Vc J K Y B) : ap O (f - g) = ap O f - ap O g := funext fun _ => map_sub ..
theorem ap_smul (O : Maps J K Y B B') (r : ℂ) (f : Vc J K Y B) : ap O (r • f) = r • ap O f := 
  funext fun w => (O w).map_smul r (f w)
theorem ap_zero (O : Maps J K Y B B') : ap O (0 : Vc J K Y B) = 0 := funext fun _ => map_zero _
theorem nm_ap {O : Maps J K Y B B'} (h : ∀ w, Shrinks (O w)) (f : Vc J K Y B) : nm (ap O f) ≤ nm f :=
  nm_mono (sum_le_sum fun w _ => h w _)
theorem inv_ap {j : J} (O₀ : (B → ℂ) →ₗ[ℂ] (B' → ℂ)) {f : Vc J K Y B} (h : Inv j f) : Inv j (ap (fun _ => O₀) f) :=
  fun w κ => congrArg O₀ (h w κ)
theorem E_vec (j : J) (f : Vc J K Y B) (w) : E j f w = (Fintype.card K : ℂ)⁻¹ • ∑ κ, f (update w.1 j κ, w.2) := by
  funext b; simp [E, Finset.sum_apply, div_eq_inv_mul]
theorem E_ap (j : J) (O₀ : (B → ℂ) →ₗ[ℂ] (B' → ℂ)) (f : Vc J K Y B) : E j (ap (fun _ => O₀) f) = ap (fun _ => O₀) (E j f) := by
  funext w; simp only [E_vec, ap, map_smul, map_sum]
theorem shrinks_sub {O O₀ : (B → ℂ) →ₗ[ℂ] (B' → ℂ)} (h : Shrinks O) (h₀ : Shrinks O₀) (v : B → ℂ) :
    ∑ b, ‖(O v - O₀ v) b‖ ^ 2 ≤ 4 * ∑ b, ‖v b‖ ^ 2 := by
  have : ∑ b, ‖(O v - O₀ v) b‖ ^ 2 ≤ ∑ b, (2 * ‖O v b‖ ^ 2 + 2 * ‖O₀ v b‖ ^ 2) := sum_le_sum fun b _ => by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (O v b) (O₀ v b)) 2
    rw [Pi.sub_apply]; nlinarith [sq_nonneg (‖O v b‖ - ‖O₀ v b‖)]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at this
  linarith [h v, h₀ v]
variable [Nonempty K] {j : J} {A : Finset K}
/-- A state that vanishes off the keys of A keeps a share |A|/|K| of its weight under the mean. -/
theorem sq_E_on {g : Vc J K Y B} (hg : ∀ w, w.1 j ∉ A → g w = 0) : sq (E j g) ≤ A.card / Fintype.card K * sq g := by
  have p (w : (J → K) × Y) (b) : ‖E j g w b‖ ^ 2 ≤
      A.card / (Fintype.card K : ℝ) ^ 2 * ∑ κ, ‖g (update w.1 j κ, w.2) b‖ ^ 2 := by
    have e : ∑ κ, g (update w.1 j κ, w.2) b = ∑ κ ∈ A, g (update w.1 j κ, w.2) b :=
      (sum_subset (subset_univ _) fun κ _ hκ => by rw [hg _ (by simpa using hκ)]; rfl).symm
    have a := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le A fun κ => g (update w.1 j κ, w.2) b) 2
    have a' := sq_sum_le_card_mul_sum_sq (s := A) (f := fun κ => ‖g (update w.1 j κ, w.2) b‖)
    have a'' : ∑ κ ∈ A, ‖g (update w.1 j κ, w.2) b‖ ^ 2 ≤ ∑ κ, ‖g (update w.1 j κ, w.2) b‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    rw [E, e, norm_div, div_pow, Complex.norm_natCast, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (a.trans (a'.trans (mul_le_mul_of_nonneg_left a'' (by positivity)))) (by positivity)
  have s := sum_update' j fun w => ∑ b, ‖g w b‖ ^ 2
  have k := card_pos' (K := K)
  calc sq (E j g) ≤ ∑ w : (J → K) × Y, ∑ b, A.card / (Fintype.card K : ℝ) ^ 2 * ∑ κ, ‖g (update w.1 j κ, w.2) b‖ ^ 2 :=
        sum_le_sum fun w _ => sum_le_sum fun b _ => p w b
    _ = A.card / (Fintype.card K : ℝ) ^ 2 * ∑ w : (J → K) × Y, ∑ κ, ∑ b, ‖g (update w.1 j κ, w.2) b‖ ^ 2 := by
        rw [mul_sum]; exact sum_congr rfl fun w _ => by rw [← mul_sum, sum_comm]
    _ = _ := by rw [s, nsmul_eq_mul, sq]; field_simp
/-- A state that does not read the key has a share |A|/|K| of its weight on the keys of A. -/
theorem sq_on {u : Vc J K Y B} (hu : Inv j u) :
    ∑ w : (J → K) × Y, (if w.1 j ∈ A then ∑ b, ‖u w b‖ ^ 2 else 0) = A.card / Fintype.card K * sq u := by
  have s := sum_update' j fun w => if w.1 j ∈ A then ∑ b, ‖u w b‖ ^ 2 else 0
  have k := card_pos' (K := K)
  simp only [update_self, hu _ _, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, ← mul_sum] at s
  rw [sq, div_mul_eq_mul_div, s]; field_simp
end Quantum.Opened.Addr
