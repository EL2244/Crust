import ExactSeeds.Proof.WidePlan
/-! # Coordinates for the middle run

A coefficient of the nonce is a first coin if that is near, and else a second coin on the far interval. A coefficient of
`w` is a uniform value plus its mask. The second coins and the masks that do not show can be drawn again with no change
of the view. -/
noncomputable section
namespace ExactSeeds.Proof.Wide
open Classical Finset Common Common.Regularity
open scoped BigOperators

/-! ## One coefficient -/

theorem far_iff (z : Fin 1048576) : kindY (-524287 + (z.val : ℤ)) = .far ↔ 512 ≤ z.val ∧ z.val < 1048064 := by
  have := z.isLt
  unfold kindY distY
  split_ifs <;> simp only [false_iff, true_iff] <;> omega
/-- The first coin if it is near, and else the far value that the second coin names. -/
def pick (z : Fin 1048576) (a : Fin 1047552) : Fin 1048576 :=
  if 512 ≤ z.val ∧ z.val < 1048064 then ⟨512 + a.val, by have := a.isLt; omega⟩ else z
/-- The coin that is left over. -/
def back (z : Fin 1048576) (a : Fin 1047552) : Fin 1047552 :=
  if h : 512 ≤ z.val ∧ z.val < 1048064 then ⟨z.val - 512, by omega⟩ else a
theorem pick_far (z : Fin 1048576) (a : Fin 1047552) :
    512 ≤ (pick z a).val ∧ (pick z a).val < 1048064 ↔ 512 ≤ z.val ∧ z.val < 1048064 := by
  have := a.isLt
  unfold pick
  split_ifs with h
  · exact iff_of_true (by dsimp only; omega) h
  · rfl
theorem pick_pick (z : Fin 1048576) (a : Fin 1047552) : pick (pick z a) (back z a) = z := by
  by_cases h : 512 ≤ z.val ∧ z.val < 1048064
  · rw [pick, if_pos ((pick_far z a).2 h)]
    exact Fin.ext (by simp only [back, dif_pos h]; omega)
  · rw [pick, if_neg fun e => h ((pick_far z a).1 e), pick, if_neg h]
theorem back_back (z : Fin 1048576) (a : Fin 1047552) : back (pick z a) (back z a) = a := by
  by_cases h : 512 ≤ z.val ∧ z.val < 1048064
  · rw [back, dif_pos ((pick_far z a).2 h)]
    exact Fin.ext (by simp only [pick, if_pos h]; omega)
  · rw [back, dif_neg fun e => h ((pick_far z a).1 e), back, dif_neg h]

/-- Inside the far values of a cell, another mask moves the low part and nothing else. -/
theorem both_shift (c : Fq) (a b : Fin 1024)
    (h : 512 ≤ kappa (c + a.val) + a.val - 1023 ∧ kappa (c + a.val) + a.val ≤ G - 513) :
    both (c + b.val) = both (c + a.val) + 16 * ((a.val : ℤ) - b.val) := by
  have ha := a.isLt
  have hb := b.isLt
  unfold kappa at h
  have e : both (c + a.val) = (((4190208 : Fq) - 16 * (c + a.val)).val : ℤ) := by
    unfold both at h ⊢
    dsimp only at h ⊢
    split_ifs at h ⊢ with h1
    · omega
    · rfl
  have lo : 0 ≤ both (c + a.val) + 16 * ((a.val : ℤ) - b.val) := by omega
  have hi : both (c + a.val) + 16 * ((a.val : ℤ) - b.val) < 8380416 := by simp only [G] at h; omega
  have cast : ((both (c + a.val) + 16 * ((a.val : ℤ) - b.val) : ℤ) : Fq) = 4190208 - 16 * (c + b.val) := by
    rw [e]
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  have val : ((((4190208 : Fq) - 16 * (c + b.val)).val : ℕ) : ℤ) = both (c + a.val) + 16 * ((a.val : ℤ) - b.val) := by
    rw [← cast, ZMod.val_intCast]
    exact Int.emod_eq_of_lt lo (by simp only [q]; omega)
  conv_lhs => unfold both
  dsimp only
  rw [val, if_neg (by simp only [q]; omega)]
theorem view_shift (c : Fq) (a b : Fin 1024)
    (h : 512 ≤ kappa (c + a.val) + a.val - 1023 ∧ kappa (c + a.val) + a.val ≤ G - 513) :
    top (c + b.val) = top (c + a.val) ∧ kappa (c + b.val) + b.val = kappa (c + a.val) + a.val := by
  have e := both_shift c a b h
  refine ⟨?_, by unfold kappa; omega⟩
  unfold top
  rw [e]
  push_cast
  rw [show (16 : ZMod 16) = 0 from rfl, zero_mul, add_zero]

/-! ## The run -/

/-- The first coins, and `w` less its mask. -/
abbrev Base := Coins × Vec 6 Fq
/-- The second coins, and the masks. -/
abbrev Masks := Vec 5 (Fin 1047552) × Gate
def coinsAt (v : Base) (m : Masks) : Coins := fun i => pick (v.1 i) (m.1 i)
def lowAt (v : Base) (m : Masks) : Vec 6 Fq := fun k => v.2 k + (m.2 k).val
def viewAt (D : Sets) (v : Base) (m : Masks) : Finer := finer D (value (coinsAt v m), lowAt v m) m.2

/-- The change of coordinates. -/
def turn : Base × Masks ≃ Base × Masks where
  toFun o := ((coinsAt o.1 o.2, lowAt o.1 o.2), (fun i => back (o.1.1 i) (o.2.1 i), o.2.2))
  invFun o := ((coinsAt o.1 o.2, fun k => o.1.2 k - (o.2.2 k).val), (fun i => back (o.1.1 i) (o.2.1 i), o.2.2))
  left_inv o := by
    refine Prod.ext (Prod.ext (funext fun i => pick_pick _ _) (funext fun k => add_sub_cancel_right _ _))
      (Prod.ext (funext fun i => back_back _ _) rfl)
  right_inv o := by
    refine Prod.ext (Prod.ext (funext fun i => pick_pick _ _) (funext fun k => sub_add_cancel _ _))
      (Prod.ext (funext fun i => back_back _ _) rfl)

theorem expect_prod {α β E : Type} [Fintype α] [Fintype β] [AddCommMonoid E] [Module ℚ≥0 E] (f : α × β → E) :
    𝔼 o, f o = 𝔼 a, 𝔼 b, f (a, b) := by
  rw [← univ_product_univ, expect_product]

theorem expect_turn {α β γ δ E : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Nonempty γ] [AddCommMonoid E]
    [Module ℚ≥0 E] (e : (α × β) × γ × δ ≃ (α × β) × γ × δ) (F : α → β → δ → E) :
    𝔼 v, 𝔼 m, F (e (v, m)).1.1 (e (v, m)).1.2 (e (v, m)).2.2 = 𝔼 a, 𝔼 b, 𝔼 d, F a b d := by
  have h := Fintype.expect_equiv e (fun o => F (e o).1.1 (e o).1.2 (e o).2.2) (fun o => F o.1.1 o.1.2 o.2.2) fun _ => rfl
  rw [expect_prod] at h
  rw [h, expect_prod, expect_prod]
  refine expect_congr rfl fun z _ => expect_congr rfl fun w _ => ?_
  rw [expect_prod]
  exact Fintype.expect_const (ι := γ) (𝔼 d, F z w d)
theorem expect_shift {α β γ E : Type} [Fintype α] [Fintype β] [Fintype γ] [Nonempty β] [AddGroup β] [AddCommMonoid E]
    [Module ℚ≥0 E] (s : γ → β) (g : α → β → γ → E) :
    𝔼 v : α × β, 𝔼 m, g v.1 (v.2 + s m) m = 𝔼 v : α × β, 𝔼 m, 𝔼 u, g v.1 u m := by
  rw [expect_prod, expect_prod]
  refine expect_congr rfl fun z _ => ?_
  dsimp only
  rw [Fintype.expect_const (ι := β), expect_comm]
  exact expect_congr rfl fun m _ => Fintype.expect_equiv (Equiv.addRight (s m)) _ _ fun _ => rfl

/-- In these coordinates the nonce, `w` and the masks are uniform and independent. -/
theorem expect_run {E : Type} [AddCommMonoid E] [Module ℚ≥0 E] (F : Coins → Vec 6 Fq → Gate → E) :
    𝔼 v : Base, 𝔼 m : Masks, F (coinsAt v m) (lowAt v m) m.2 = 𝔼 z, 𝔼 w, 𝔼 m, F z w m := expect_turn turn F
theorem mid_run (D : Sets) (T : Finer → ℝ) : 𝔼 v, 𝔼 m, T (viewAt D v m) = midMean D T := by
  unfold viewAt midMean
  exact expect_run fun z w m => T (finer D (value z, w) m)
/-- For each choice of coins and masks, `w` is uniform. -/
theorem flat_run (g : Coins → Vec 6 Fq → Masks → ℂ) :
    𝔼 v : Base, 𝔼 m : Masks, g v.1 (lowAt v m) m = 𝔼 v : Base, 𝔼 m : Masks, 𝔼 u, g v.1 u m :=
  expect_shift (fun (m : Masks) k => ((m.2 k).val : Fq)) g

theorem hiddenY_iff {v : Finer} {i : Fin (5 * 256)} : i ∉ shownY v ↔ v.1 i = none := by
  simp only [shownY, mem_filter, mem_univ, true_and, not_not]
theorem hiddenW_iff {v : Finer} {k : Fin (6 * 256)} : k ∉ shownW v ↔ v.2.2.2 k = none := by
  simp only [shownW, mem_filter, mem_univ, true_and, not_not]
attribute [local irreducible] shownY shownW

/-- A place of the nonce that does not show has a far first coin. -/
theorem far_of_hidden {D : Sets} {v : Base} {m : Masks} {i : Fin (5 * 256)} (h : i ∉ shownY (viewAt D v m)) :
    512 ≤ (v.1 i).val ∧ (v.1 i).val < 1048064 := by
  have e := hiddenY_iff.1 h
  simp only [viewAt, finer, value, coinsAt, far_iff, pick_far] at e
  exact by_contra fun n => by rw [if_neg n] at e; cases e

/-- The view does not read the second coins, nor the masks that do not show. -/
theorem viewAt_eq (D : Sets) (v : Base) (m m' : Masks) (h : ∀ k ∈ shownW (viewAt D v m), m.2 k = m'.2 k) :
    viewAt D v m' = viewAt D v m := by
  have hid (k) : k ∉ shownW (viewAt D v m) ↔ ¬ (¬ (512 ≤ kappa (lowAt v m k) + (m.2 k).val - 1023 ∧
      kappa (lowAt v m k) + (m.2 k).val ≤ G - 513) ∨ kappa (lowAt v m k) + (m.2 k).val ∈ D (tops (lowAt v m)) k) := by
    rw [hiddenW_iff]
    simp only [viewAt, finer]
    split_ifs with f
    · exact iff_of_false not_false (not_not.2 f)
    · exact iff_of_true rfl f
  have one (k) : top (lowAt v m' k) = top (lowAt v m k) ∧
      kappa (lowAt v m' k) + (m'.2 k).val = kappa (lowAt v m k) + (m.2 k).val := by
    by_cases hk : k ∈ shownW (viewAt D v m)
    · simp only [lowAt, h k hk, and_self]
    · exact view_shift (v.2 k) (m.2 k) (m'.2 k) (by_contra fun n => (hid k).1 hk (Or.inl n))
  have t : tops (lowAt v m') = tops (lowAt v m) := funext fun k => (one k).1
  refine Prod.ext (funext fun i => ?_) (Prod.ext t (Prod.ext (funext fun k => (one k).2) (funext fun k => ?_)))
  · simp only [viewAt, finer, value, coinsAt, far_iff, pick_far]
    split_ifs with f
    · rfl
    · simp only [pick, if_neg f]
  · simp only [viewAt, finer, t, (one k).2]
    split_ifs with f
    · exact congrArg some (h k (by_contra fun n => (hid k).1 n f)).symm
    · rfl
end ExactSeeds.Proof.Wide
