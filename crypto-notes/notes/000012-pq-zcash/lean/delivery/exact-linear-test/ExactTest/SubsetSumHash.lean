import ExactTest.Units

/-! Subset sums are a universal hash; the leftover-hash bound. -/
open Finset
open scoped Classical
namespace ExactLinearTest

/-- Subset sums over a finite abelian group: two different subsets collide for exactly a 1/|G|
share of the pools. -/
theorem subset_card {G : Type*} [AddCommGroup G] [Fintype G] {M : ℕ} (S S' : Finset (Fin M))
    (hne : S ≠ S') : #{a : Fin M → G | ∑ i ∈ S, a i = ∑ i ∈ S', a i} * Fintype.card G
      = Fintype.card (Fin M → G) := by
  let f : (Fin M → G) →+ G := AddMonoidHom.mk' (fun a => ∑ i ∈ S, a i - ∑ i ∈ S', a i)
    fun a b => by simp only [Pi.add_apply, sum_add_distrib]; abel
  have hf : Function.Surjective f := fun g => by
    obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ S ↔ i ∈ S') := by
      by_contra h; push Not at h; exact hne (Finset.ext h)
    by_cases h : i ∈ S
    · have h' : i ∉ S' := fun h' => hi ⟨fun _ => h', fun _ => h⟩
      exact ⟨Pi.single i g, by simp [f, sum_pi_single', h, h']⟩
    · have h' : i ∈ S' := by
        by_contra h'; exact hi ⟨fun a => (h a).elim, fun a => (h' a).elim⟩
      exact ⟨Pi.single i (-g), by simp [f, sum_pi_single', h, h']⟩
  have := card_fiber f hf 0
  simp only [f, AddMonoidHom.mk'_apply, sub_eq_zero] at this
  convert this

section LHL
variable {K X G : Type*} [Fintype K] [Fintype X] [Fintype G]

/-- Statistical distance of (a, H a x) from (a, g), for a, x, g uniform and independent. -/
noncomputable def sdist (H : K → X → G) : ℝ :=
  1 / 2 * ∑ a, ∑ g, |(#{x | H a x = g} : ℝ) / (Fintype.card K * Fintype.card X)
    - 1 / (Fintype.card K * Fintype.card G)|

theorem sum_sq_card (H : K → X → G) :
    ∑ a, ∑ g, (#{x | H a x = g} : ℝ) ^ 2 = ∑ x, ∑ x', (#{a | H a x' = H a x} : ℝ) := by
  have h1 : ∀ a, ∑ g, (#{x | H a x = g} : ℝ) ^ 2 = ∑ x, (#{x' | H a x' = H a x} : ℝ) := fun a => by
    rw [← sum_fiberwise univ (H a) fun x => (#{x' | H a x' = H a x} : ℝ)]
    refine sum_congr rfl fun g _ => ?_
    rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]]
    simp [sq]
  simp only [h1]
  simp only [natCast_card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_comm

/-- **Leftover hash lemma** for a flat source. -/
theorem leftover [Nonempty K] [Nonempty X] [Nonempty G] (H : K → X → G)
    (hu : ∀ x x', x' ≠ x → #{a | H a x' = H a x} * Fintype.card G ≤ Fintype.card K) :
    sdist H ≤ 1 / 2 * √(Fintype.card G / Fintype.card X) := by
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  set κ : ℝ := (Fintype.card K : ℝ) with hκ
  set N : ℝ := (Fintype.card X : ℝ) with hN
  set Γ : ℝ := (Fintype.card G : ℝ) with hΓ
  have s1 : ∀ a, ∑ g, (#{x | H a x = g} : ℝ) = N := fun a => by
    rw [hN, ← card_univ, card_eq_sum_card_fiberwise (f := H a) (s := univ) (t := univ) (by simp)]
    simp
  have s2 : ∑ a, ∑ g, (#{x | H a x = g} : ℝ) ^ 2 ≤ N * (κ + N * (κ / Γ)) := by
    rw [sum_sq_card]
    refine (sum_le_sum fun x _ => sum_le_sum (g := fun x' => (if x' = x then κ else 0) + κ / Γ)
      fun x' _ => ?_).trans (by simp [sum_add_distrib, ← hN, mul_add])
    by_cases h : x' = x
    · have : 0 ≤ κ / Γ := by positivity
      simp [h, ← hκ, this]
    · simp only [h, ite_false, zero_add]
      rw [le_div_iff₀ hG, hκ, hΓ]; exact_mod_cast hu x x' h
  have s3 : ∑ a, ∑ g, |(#{x | H a x = g} : ℝ) / (κ * N) - 1 / (κ * Γ)| ^ 2
      = (∑ a, ∑ g, (#{x | H a x = g} : ℝ) ^ 2) / (κ * N) ^ 2 - 1 / (κ * Γ) := by
    have : ∀ c : ℝ, |c / (κ * N) - 1 / (κ * Γ)| ^ 2
        = c ^ 2 / (κ * N) ^ 2 - 2 / (κ * N * (κ * Γ)) * c + 1 / (κ * Γ) ^ 2 := fun c => by
      rw [sq_abs]; field_simp; ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_div, s1, sum_const,
      card_univ, nsmul_eq_mul, ← hκ, ← hΓ]
    field_simp; ring
  have s4 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (K × G)))
    (f := fun y => |(#{x | H y.1 x = y.2} : ℝ) / (κ * N) - 1 / (κ * Γ)|)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, s3, card_univ, Fintype.card_prod, Nat.cast_mul,
    ← hκ, ← hΓ] at s4
  refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (s4.trans ?_)) (by norm_num)
  have s5 := div_le_div_of_nonneg_right s2 (by positivity : 0 ≤ (κ * N) ^ 2)
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_right s5 _) (by positivity)).trans (le_of_eq ?_)
  field_simp; ring

/-- sdist bounds the advantage of every test E of (a, value). -/
theorem adv_le_sdist [Nonempty K] [Nonempty X] [Nonempty G] (H : K → X → G) (E : K → G → Prop) :
    |(prob (fun y : K × X => E y.1 (H y.1 y.2)) : ℝ) - prob (fun y : K × G => E y.1 y.2)|
      ≤ sdist H := by
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  set d : K → G → ℝ := fun a g => (#{x | H a x = g} : ℝ) / (Fintype.card K * Fintype.card X)
    - 1 / (Fintype.card K * Fintype.card G) with hd
  have key : ∀ F : K → G → Prop,
      (prob (fun y : K × X => F y.1 (H y.1 y.2)) : ℝ) - prob (fun y : K × G => F y.1 y.2)
        = ∑ a, ∑ g, if F a g then d a g else 0 := fun F => by
    have e : ∀ a, ∑ x, (if F a (H a x) then (1 : ℝ) else 0)
        = ∑ g, if F a g then (#{x | H a x = g} : ℝ) else 0 := fun a => by
      rw [← sum_fiberwise univ (H a)]
      refine sum_congr rfl fun g _ => ?_
      rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]]
      split_ifs <;> simp
    rw [prob_eq, prob_eq]
    push_cast
    rw [natCast_card_filter, natCast_card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [e, sum_div, ← sum_sub_distrib, Fintype.card_prod, Nat.cast_mul]
    refine sum_congr rfl fun a _ => sum_congr rfl fun g _ => ?_
    split_ifs <;> simp [hd]
  have z : ∑ a, ∑ g, d a g = 0 := by
    have := key fun _ _ => True
    simp only [ite_true] at this
    rw [← this, prob_eq, prob_eq]; simp
  have t : ∀ a g, |(if E a g then d a g else 0) - d a g / 2| = |d a g| / 2 := fun a g => by
    split_ifs
    · rw [show d a g - d a g / 2 = d a g / 2 by ring, abs_div, abs_two]
    · rw [zero_sub, abs_neg, abs_div, abs_two]
  have u : (∑ a, ∑ g, if E a g then d a g else 0)
      = ∑ a, ∑ g, ((if E a g then d a g else 0) - d a g / 2) := by
    simp only [sum_sub_distrib, ← sum_div, z]; simp
  rw [key, u]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ => abs_sum_le_sum_abs _ _).trans ?_)
  simp only [t, ← sum_div, sdist]
  apply le_of_eq; ring
end LHL

end ExactLinearTest
