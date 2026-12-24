import MoulinTracked.Proof.Lines35.LibNamesTrB

open Finset
open scoped BigOperators Classical

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs35.Names

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] {XS : ℕ}
variable {W : ι → Finset (Fin XS) → ℝ} {om : ι → Fin XS → Fin XS → ℝ} {M cl : Fin XS → Fin XS → ℝ}
  {G : PLines ι Pt XS} {D : ℕ}

lemma sum_le_of_uniq {α : Type} (s : Finset α) (f : α → ℝ) {c : ℝ} (hc : 0 ≤ c) (hf : ∀ t ∈ s, f t ≤ c)
    (hu : ∀ t ∈ s, ∀ t' ∈ s, f t ≠ 0 → f t' ≠ 0 → t = t') : ∑ t ∈ s, f t ≤ c := by
  by_cases h : ∃ t ∈ s, f t ≠ 0
  · obtain ⟨t, ht, h0⟩ := h
    rw [sum_eq_single_of_mem t ht fun t' ht' hne => by_contra fun h' => hne (hu t' ht' t ht h' h0)]
    exact hf t ht
  · rw [sum_eq_zero fun t ht => by_contra fun h' => h ⟨t, ht, h'⟩]; exact hc

lemma cw_zero (hG : Geo8 G D) (a1 : ι) {x0 x1 : Fin XS} : cw G om a1 x0 0 a1 x1 = 0 := by
  refine sum_eq_zero fun b hb => sum_eq_zero fun y hy => ?_
  rw [if_neg, mul_zero]
  rintro ⟨h1, h2⟩
  obtain rfl : y = x0 := hG.pos _ _ _ _ h1
  exact h2 (hG.once b a1 x1 y (Ne.symm (mem_erase.1 hy).1) (mem_filter.1 hb).2.2 h1)

lemma cw_one (hG : Geo8 G D) (a1 : ι) {x0 x1 : Fin XS} : cw G om a1 x0 1 a1 x1 = 0 := by
  refine sum_eq_zero fun b hb => sum_eq_zero fun y hy => ?_
  rw [show cw G om a1 x0 0 b y = 0 from ?_, mul_zero]
  refine sum_eq_zero fun c hc => sum_eq_zero fun z _ => ?_
  rw [if_neg, mul_zero]
  rintro ⟨h1, h2⟩
  obtain rfl : z = x0 := hG.pos _ _ _ _ h1
  obtain ⟨-, b1, b2⟩ := mem_filter.1 hb
  obtain ⟨-, c1, c2⟩ := mem_filter.1 hc
  exact (mem_erase.1 hy).1 (hG.tri a1 b c x1 y z b1.symm c1.symm (Ne.symm h2) b2.symm c2.symm h1).symm

lemma cl_nonneg (hP : Peel W om M cl) (a : ι) (x y : Fin XS) : 0 ≤ cl x y :=
  (mul_nonneg (hP.omn a x x) (hP.omn a y x)).trans (hP.hcl a a x x y)

lemma close_le (hG : Geo8 G D) (hP : Peel W om M cl) (a1 a : ι) (x1 x : Fin XS) :
    ∑ x0 ∈ univ.erase x1, om a1 x0 x1 * cw G om a1 x0 0 a x ≤ cl x1 x := by
  simp only [cw, mul_sum]
  rw [← sum_product' (f := fun x0 b => ∑ y ∈ univ.erase x,
    om a1 x0 x1 * (om b x y * if G.pt b y = G.pt a1 x0 ∧ b ≠ a1 then 1 else 0))]
  rw [← sum_product' (f := fun (t : Fin XS × ι) y =>
    om a1 t.1 x1 * (om t.2 x y * if G.pt t.2 y = G.pt a1 t.1 ∧ t.2 ≠ a1 then 1 else 0))]
  have key : ∀ t ∈ ((univ.erase x1) ×ˢ nb G a x) ×ˢ (univ.erase x),
      om a1 t.1.1 x1 * (om t.1.2 x t.2 * if G.pt t.1.2 t.2 = G.pt a1 t.1.1 ∧ t.1.2 ≠ a1 then 1 else 0) ≠ 0 →
      G.pt t.1.2 t.2 = G.pt a1 t.1.1 ∧ t.1.2 ≠ a1 := fun t _ h => by
    by_contra h'; rw [if_neg h'] at h; simp at h
  refine sum_le_of_uniq _ _ (cl_nonneg hP a1 x1 x) (fun t _ => ?_) fun t ht t' ht' h h' => ?_
  · split_ifs with h
    · obtain ⟨⟨x0, b⟩, y⟩ := t
      obtain rfl : y = x0 := hG.pos _ _ _ _ h.1
      rw [mul_one]; exact hP.hcl a1 b y x1 x
    · simpa using cl_nonneg hP a1 x1 x
  · obtain ⟨k1, k2⟩ := key t ht h
    obtain ⟨k1', k2'⟩ := key t' ht' h'
    obtain ⟨⟨x0, b⟩, y⟩ := t
    obtain ⟨⟨x0', b'⟩, y'⟩ := t'
    obtain rfl : y = x0 := hG.pos _ _ _ _ k1
    obtain rfl : y' = x0' := hG.pos _ _ _ _ k1'
    simp only [mem_product, mem_erase, nb, mem_filter] at ht ht'
    have hb : G.pt b x = G.pt b' x := ht.1.2.2.2.trans ht'.1.2.2.2.symm
    dsimp only at k1 k1' k2 k2'
    by_cases e : y = y'
    · subst e
      rw [hG.once b b' x y (Ne.symm ht.2.1) hb (k1.trans k1'.symm)]
    · exfalso
      by_cases e' : b = b'
      · subst e'; exact k2 (hG.once b a1 y y' e k1 k1')
      · exact ht.2.1 (hG.tri b' b a1 x y y' (Ne.symm e') k2 k2' hb.symm k1 k1'.symm).symm

lemma card_nb (hG : Geo8 G D) (a : ι) (x : Fin XS) : ((nb G a x).card : ℝ) ≤ (D : ℝ) - 1 := by
  have e : nb G a x = (univ.filter fun b => G.pt b x = G.pt a x).erase a := by
    ext b; simp [nb]
  have hm : a ∈ univ.filter fun b => G.pt b x = G.pt a x := by simp
  have h1 := hG.deg (G.pt a x) x
  have h2 := card_erase_add_one hm
  rw [e]
  have : (((univ.filter fun b => G.pt b x = G.pt a x).erase a).card : ℝ) + 1 ≤ D := by
    exact_mod_cast h2.le.trans h1
  linarith

lemma walk_le (hD : 1 ≤ D) (hG : Geo8 G D) (hP : Peel W om M cl) (a1 : ι) (x1 : Fin XS) : ∀ (j : ℕ) (a : ι) (x : Fin XS),
    ∑ x0 ∈ univ.erase x1, om a1 x0 x1 * cw G om a1 x0 j a x ≤
      ((D : ℝ) - 1) ^ j * ∑ y, ((Matrix.of M) ^ j) x y * cl x1 y := by
  have hD' : (0 : ℝ) ≤ (D : ℝ) - 1 := by have : (1 : ℝ) ≤ D := by exact_mod_cast hD
                                         linarith
  intro j
  induction j with
  | zero =>
    intro a x
    simpa [Matrix.one_apply] using close_le hG hP a1 a x1 x
  | succ j ih =>
    intro a x
    set R : Fin XS → ℝ := fun y => ((D : ℝ) - 1) ^ j * ∑ z, ((Matrix.of M) ^ j) y z * cl x1 z with hR
    have hR0 : ∀ y, 0 ≤ R y := fun y =>
      (sum_nonneg fun x0 _ => mul_nonneg (hP.omn a1 x0 x1) (cw_nonneg hP a1 x0 j a y)).trans (ih a y)
    have hM0 : ∀ y, 0 ≤ M x y := fun y => (hP.omn a x y).trans (hP.hM a x y)
    calc ∑ x0 ∈ univ.erase x1, om a1 x0 x1 * cw G om a1 x0 (j + 1) a x
        = ∑ b ∈ nb G a x, ∑ y ∈ univ.erase x, om b x y * ∑ x0 ∈ univ.erase x1, om a1 x0 x1 * cw G om a1 x0 j b y := by
          simp only [cw, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun b _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun y _ => sum_congr rfl fun x0 _ => by ring
      _ ≤ ∑ b ∈ nb G a x, ∑ y, M x y * R y := by
          refine sum_le_sum fun b _ => le_trans (sum_le_sum fun y _ => ?_)
            (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun y _ _ => mul_nonneg (hM0 y) (hR0 y))
          exact mul_le_mul (hP.hM b x y) (ih b y)
            (sum_nonneg fun x0 _ => mul_nonneg (hP.omn a1 x0 x1) (cw_nonneg hP a1 x0 j b y)) (hM0 y)
      _ ≤ ((D : ℝ) - 1) * ∑ y, M x y * R y := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (card_nb hG a x) (sum_nonneg fun y _ => mul_nonneg (hM0 y) (hR0 y))
      _ = _ := by
          simp only [hR, pow_succ' (Matrix.of M), Matrix.mul_apply, Matrix.of_apply, sum_mul, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by ring

theorem trailBound (G : PLines ι Pt XS) : TrailBound G := by
  intro D W om M cl hD hG hP L
  rcases L with _ | n
  · simp
  have h1 : 2 * ((n + 1 : ℕ) : ℝ) * ZW G W (n + 1) =
      ∑ a1, ∑ x0, ∑ S ∈ (Ev G (n + 1)).filter (fun S => x0 ∈ S a1), pw W S := by
    rw [ZW_eq, mul_sum, ← sum_product', univ_product_univ]
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun S hS => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have : (univ.filter fun e : ι × Fin XS => e.2 ∈ S e.1).card = 2 * (n + 1) := (mem_filter.1 hS).2.2
    rw [this]; push_cast; ring
  have h2 : ∀ a1 x0, ∑ S ∈ (Ev G (n + 1)).filter (fun S => x0 ∈ S a1), pw W S ≤
      ∑ y ∈ univ.erase x0, om a1 x0 y * ∑ j ∈ range n, cw G om a1 x0 j a1 y * ZW G W (n - 1 - j) := by
    intro a1 x0
    refine (fam_peel hP _ a1 x0 (fun y => Fam G a1 x0 a1 y n) (fun S hS => (mem_filter.1 hS).2)
      fun S hS y hy => ?_).trans (sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
        (fam_le hG hP a1 x0 n a1 y fun h => (mem_erase.1 hy).1 (hG.pos _ _ _ _ h)) (hP.omn a1 x0 y))
    obtain ⟨hS, hx⟩ := mem_filter.1 hS
    obtain ⟨c1, c2⟩ := (mem_filter.1 hS).2
    have hc := card_rm hx hy
    refine mem_filter.2 ⟨mem_univ _, by omega, by simp [rm], by simp [rm], fun p => ?_⟩
    have h3 : Even (dg G S p) := c1 p
    have := dg_rm G hx hy p
    rw [Nat.even_iff] at *
    omega
  have h3 : ∀ j, ∑ a1, ∑ x0, ∑ y ∈ univ.erase x0, om a1 x0 y * cw G om a1 x0 j a1 y ≤
      if 2 ≤ j then Rl (Fintype.card ι) D M cl (j + 2) else 0 := by
    intro j
    split_ifs with hj
    · have e : ∀ a1, ∑ x0, ∑ y ∈ univ.erase x0, om a1 x0 y * cw G om a1 x0 j a1 y =
          ∑ y, ∑ x0 ∈ univ.erase y, om a1 x0 y * cw G om a1 x0 j a1 y := fun a1 =>
        sum_comm' fun x0 y => by simp only [mem_univ, mem_erase, and_true, true_and]; exact ne_comm
      simp only [e]
      refine (sum_le_sum fun a1 _ => sum_le_sum fun y _ => walk_le hD hG hP a1 y j a1 y).trans (le_of_eq ?_)
      rw [sum_const, card_univ, nsmul_eq_mul, Rl, Nat.add_sub_cancel, ← mul_sum, mul_assoc]
    · have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl <;> simp [cw_zero hG, cw_one hG]
  rw [h1]
  refine (sum_le_sum fun a1 _ => sum_le_sum fun x0 _ => h2 a1 x0).trans ?_
  have e : ∑ a1, ∑ x0, ∑ y ∈ univ.erase x0, om a1 x0 y * ∑ j ∈ range n, cw G om a1 x0 j a1 y * ZW G W (n - 1 - j) =
      ∑ j ∈ range n, (∑ a1, ∑ x0, ∑ y ∈ univ.erase x0, om a1 x0 y * cw G om a1 x0 j a1 y) * ZW G W (n - 1 - j) := by
    simp only [mul_sum, sum_mul, mul_assoc]
    rw [sum_comm (s := range n)]
    refine sum_congr rfl fun a1 _ => ?_
    rw [sum_comm (s := range n)]
    exact sum_congr rfl fun x0 _ => sum_comm
  rw [e]
  refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h3 j) (ZW_nonneg hP _)).trans (le_of_eq ?_)
  simp only [ite_mul, zero_mul]
  rw [← sum_filter]
  refine sum_bij (fun j _ => j + 2) (fun j hj => ?_) (fun j _ j' _ h => by omega) (fun l hl => ?_) fun j _ => ?_
  · simp only [mem_filter, mem_range, mem_Icc] at *; omega
  · exact ⟨l - 2, by simp only [mem_filter, mem_range, mem_Icc] at *; omega, by simp only [mem_Icc] at hl; omega⟩
  · rw [show n + 1 - (j + 2) = n - 1 - j by omega]

end MoulinTracked.Proof.Signs35.Names
