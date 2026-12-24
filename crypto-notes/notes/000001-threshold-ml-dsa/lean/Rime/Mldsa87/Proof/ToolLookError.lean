import Quantum.Proof.RangeDepthCount
import Rime.Mldsa87.Proof.ToolLookPlan
noncomputable section
set_option linter.unusedSectionVars false
namespace Quantum.Deep.Looks.Erring
open Classical Matrix Finset Function Quantum.Deep.Count
variable {n B C V Y U A : Type} [Fintype n] [Fintype B] [Fintype C] [Fintype V] [Fintype Y] [Fintype U] [Fintype A]

theorem sq_len (v : n → ℂ) : len v ^ 2 = ∑ i, ‖v i‖ ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
theorem len_le {m : Type} [Fintype m] {u : n → ℂ} {v : m → ℂ} (h : ∑ i, ‖u i‖ ^ 2 ≤ ∑ i, ‖v i‖ ^ 2) : len u ≤ len v :=
  Real.sqrt_le_sqrt h
theorem cut_le (P : n → Prop) (v : n → ℂ) : len (cut P v) ≤ len v :=
  len_le (sum_le_sum fun i _ => by unfold cut; split_ifs <;> simp)
theorem len_add_le (u v : n → ℂ) : len (u + v) ≤ len u + len v := by
  have e (w : n → ℂ) : len w = ‖(WithLp.toLp 2 w : EuclideanSpace ℂ n)‖ := by rw [EuclideanSpace.norm_eq]; rfl
  simp only [e, WithLp.toLp_add]; exact norm_add_le _ _
theorem sum_real (f : Real B C Y U A → ℝ) : ∑ i, f i = ∑ b, ∑ Γ, ∑ D, f (b, D, Γ) := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun b _ => by rw [Fintype.sum_prod_type, sum_comm]
theorem opened_le [Nonempty V] (hS : Shrinks) (x : C) (w : DB C V → ℂ) : ∑ D, ‖opened x w D‖ ^ 2 ≤ ∑ D, ‖w D‖ ^ 2 := by
  simpa [cut] using hS C V x w (fun _ => True) fun _ _ => Iff.rfl
theorem openR_le [Nonempty Y] (hS : Shrinks) (x : C) (v : Real B C Y U A → ℂ) : len (openR x v) ≤ len v := by
  refine len_le ?_
  rw [sum_real, sum_real]
  exact sum_le_sum fun b _ => sum_le_sum fun Γ _ => opened_le hS x fun D => v (b, D, Γ)
theorem openI_le [Nonempty Y] [Nonempty U] (hS : Shrinks) (x : C) (ω : Ideal B C Y U → ℂ) : len (openI x ω) ≤ len ω := by
  refine (cut_le _ _).trans (len_le ?_)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact sum_le_sum fun b _ => opened_le hS x fun E => ω (b, E)
theorem thin_openI {m : ℕ} {ω : Ideal B C Y U → ℂ} (hω : Thin m ω) (x : C) : Thin (m + 1) (openI x ω) := by
  rintro ⟨b, E⟩ hj
  unfold openI cut at hj
  split_ifs at hj with hA
  swap
  · exact absurd rfl hj
  obtain ⟨o, ho⟩ : ∃ o, ω (b, update E x o) ≠ 0 := by
    by_contra hn
    push Not at hn
    have h0 : ω (b, E) = 0 := by simpa using hn (E x)
    simp [opened, hn, h0] at hj
  refine ⟨hA, le_trans (card_le_card fun c hc => ?_) ((card_insert_le x _).trans (Nat.add_le_add_right (hω _ ho).2 1))⟩
  by_cases e : c = x
  · exact e ▸ mem_insert_self _ _
  · simp only [mem_filter, mem_univ, true_and, mem_insert] at hc ⊢
    exact .inr ⟨hc.1, by rw [update_of_ne e]; exact hc.2⟩

variable (a : C → Y → A) (ω : Ideal B C Y U → ℂ) (x : C)
def small (i : Real B C Y U A) : ℂ := if i.2.1 x = none then 0 else tt Y * right a ω i.1 (update i.2.1 x none) i.2.2 x
variable {a ω}
theorem small_le [Nonempty Y] [Nonempty U] (ha : Addr a) {m : ℕ} (hω : Thin m ω) :
    len (small a ω x) ≤ len ω / √(Fintype.card Y) := by
  have pos : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have one (b : B) (Γ : A → U) : ∑ D, ‖small a ω x (b, D, Γ)‖ ^ 2 = ∑ D, ‖right a ω b D Γ x‖ ^ 2 := by
    have e (D : DB C Y) : ‖small a ω x (b, D, Γ)‖ ^ 2 =
        if D x = none then 0 else (Fintype.card Y : ℝ)⁻¹ * ‖right a ω b (update D x none) Γ x‖ ^ 2 := by
      unfold small
      split_ifs
      · simp
      · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, tt_sq]
    simp only [e]
    rw [sum_filled]
    refine sum_congr rfl fun D _ => ?_
    split_ifs with h
    · have e0 : update D x none = D := by rw [← h, update_eq_self]
      simp only [update_idem, e0, sum_const, card_univ, nsmul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ pos.ne', one_mul]
    · simp [right, h]
  unfold len
  rw [← Real.sqrt_div' _ pos.le, sum_real, Fintype.sum_prod_type, sum_div]
  refine Real.sqrt_le_sqrt (sum_le_sum fun b _ => ?_)
  simp only [one]
  rw [sum_comm, div_eq_inv_mul]
  exact right_cell ha hω x
omit [Fintype B] [Fintype Y] [Fintype U] [Fintype A] in
theorem not_apart {D : DB C Y} (h : One ∅ (update D x none)) (Γ : A → U) (o : Option (Y × U)) :
    ¬ Apart (update (lift a D Γ) x o) := fun hA => by
  obtain ⟨c, c', u, -, ne, hc, hc'⟩ := h
  have e : c ≠ x := by rintro rfl; simp at hc
  have e' : c' ≠ x := by rintro rfl; simp at hc'
  rw [update_of_ne e] at hc; rw [update_of_ne e'] at hc'
  exact ne (hA c c' (u, Γ (a c u)) (u, Γ (a c' u)) (by simp [update_of_ne e, lift, hc]) (by simp [update_of_ne e', lift, hc']) rfl)
omit [Fintype B] [Fintype Y] [Fintype U] [Fintype A] in
theorem apart_lift {D : DB C Y} (h : ¬ One ∅ (update D x none)) (h' : ¬ Clash x D) (Γ : A → U) : Apart (lift a D Γ) := by
  intro c c' p p' hc hc' e
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hc
  obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.1 hc'
  obtain rfl : u = u' := e
  by_contra ne
  by_cases k : c = x
  · subst k; exact h' ⟨h, c', u, fun e => ne e.symm, hu', hu⟩
  by_cases k' : c' = x
  · subst k'; exact h' ⟨h, c, u, ne, hu, hu'⟩
  exact h ⟨c, c', u, notMem_empty c, ne, by rwa [update_of_ne k], by rwa [update_of_ne k']⟩
theorem pointwise [Nonempty Y] [Nonempty U] {m : ℕ} (hω : Thin m ω) (i : Real B C Y U A) (h : ¬ Clash x i.2.1) :
    openR x (iota a *ᵥ ω) i - (iota a *ᵥ openI x ω) i = small a ω x i := by
  obtain ⟨b, D, Γ⟩ := i
  have hU : (Fintype.card U : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have sq : ((√(Fintype.card U) : ℝ) : ℂ) * (√(Fintype.card U) : ℝ) = Fintype.card U := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; simp
  have tp : (tt Y : ℂ) = tt (Y × U) * (√(Fintype.card U) : ℝ) := by rw [← tt_prod (U := U)]; simp
  by_cases h0 : D x = none
  · simp [openR, openI, opened, small, cut, iota_apply, h0, (lift_none D Γ x).2 h0]
  have l0 : lift a D Γ x ≠ none := mt (lift_none D Γ x).1 h0
  by_cases h1 : One ∅ (update D x none)
  · have z (o : Option (Y × U)) : ω (b, update (lift a D Γ) x o) = 0 := by
      by_contra e; exact not_apart x h1 Γ o (hω _ e).1
    have z0 : ω (b, lift a D Γ) = 0 := by simpa using z (lift a D Γ x)
    have n0 : ¬ Apart (lift a D Γ) := by simpa using not_apart (a := a) x h1 Γ (lift a D Γ x)
    simp [openR, openI, opened, small, cut, iota_apply, right, bit, mid, lift_update, z, z0, n0]
  · have put (y : Y) : wt U A (update D x (some y)) = √(Fintype.card U) * wt U A (update D x none) := by
      rw [← wt_put (D := update D x none) (x := x) (by simp) y, update_idem]
    have t1 : (((√(Fintype.card Y))⁻¹ : ℝ) : ℂ) = tt Y := rfl
    have t2 : (((√(Fintype.card (Y × U)))⁻¹ : ℝ) : ℂ) = tt (Y × U) := rfl
    simp only [openR, openI, opened, small, cut, iota_apply, right, bit, mid, lift_update, h0, l0, apart_lift x h1 h Γ,
      if_true, if_false, update_self, update_idem, put, wt_drop (U := U) (A := A) h0, t1, t2, Option.map_none,
      Option.map_some, sum_sub_distrib, Fintype.sum_prod_type, ← sum_div, ← mul_sum, tp]
    push_cast
    field_simp
    linear_combination -(wt U A (update D x none) * tt (Y × U) ^ 2 *
      ∑ y, ∑ u, ω (b, update (lift a D Γ) x (some (y, u)))) * sq
end Quantum.Deep.Looks.Erring

namespace Quantum.Deep.Looks
open Classical Matrix Finset Quantum.Deep.Looks.Erring
theorem error (hS : Shrinks) : Error := by
  intro B C Y U _ _ _ _ _ _ x m ω hω
  refine ⟨thin_openI hω x, openI_le hS x ω, fun A _ a ψ ha => ?_⟩
  let δ := ψ - iota a *ᵥ ω
  have lin (i : Real B C Y U A) : openR x ψ i = openR x δ i + openR x (iota a *ᵥ ω) i := by
    simp only [openR, opened, δ, Pi.sub_apply, sum_sub_distrib]
    split_ifs <;> ring
  have e (i : Real B C Y U A) : ‖(openR x ψ - iota a *ᵥ openI x ω) i‖ ^ 2 =
      ‖cut (fun i => ¬ Clash x i.2.1) (openR x δ + small a ω x) i‖ ^ 2 + ‖cut (fun i => Clash x i.2.1) (openR x ψ) i‖ ^ 2 := by
    by_cases h : Clash x i.2.1
    · obtain ⟨-, c, u, ne, hc, hx⟩ := id h
      have n : ¬ Apart (lift a i.2.1 i.2.2) := fun hA =>
        ne (hA c x (u, i.2.2 (a c u)) (u, i.2.2 (a x u)) (by simp [lift, hc]) (by simp [lift, hx]) rfl)
      simp [cut, h, Count.iota_apply, openI, n]
    · rw [Pi.sub_apply, lin, add_sub_assoc, pointwise x hω i h]
      simp [cut, h]
  rw [sq_len, size, sq_len (cut _ (openR x ψ))]
  simp only [e, sum_add_distrib]
  refine add_le_add ?_ le_rfl
  rw [← sq_len]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) ((cut_le _ _).trans ((len_add_le _ _).trans
    (add_le_add (openR_le hS x δ) (small_le x ha hω)))) 2
end Quantum.Deep.Looks
