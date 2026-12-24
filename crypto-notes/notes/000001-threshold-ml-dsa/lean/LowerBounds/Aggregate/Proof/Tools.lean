import LowerBounds.Aggregate.Proof.Hedged
/-! # More tools: Markov, Chebyshev for sample means, images of uniform values, and the returned value -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function Finset

section
variable {Z Z' : Type} [Fintype Z] [Fintype Z']

theorem Ex_nonneg {g : Z → ℝ} (h : ∀ z, 0 ≤ g z) : 0 ≤ Ex g := div_nonneg (sum_nonneg fun z _ => h z) (by positivity)

theorem Ex_sum {ι : Type} (s : Finset ι) (g : ι → Z → ℝ) : Ex (fun z => ∑ i ∈ s, g i z) = ∑ i ∈ s, Ex (g i) := by
  unfold Ex; rw [sum_comm, sum_div]

theorem Ex_const_mul (c : ℝ) (g : Z → ℝ) : Ex (fun z => c * g z) = c * Ex g := by
  unfold Ex; rw [← mul_sum, mul_div_assoc]

theorem Ex_comm (g : Z → Z' → ℝ) : (Ex fun z => Ex (g z)) = Ex fun z' => Ex fun z => g z z' := by
  unfold Ex; simp only [← sum_div]; rw [sum_comm, div_right_comm]

/-- Markov's inequality. -/
theorem Pr_markov {g : Z → ℝ} (hg : ∀ z, 0 ≤ g z) {c : ℝ} (hc : 0 < c) : (Pr fun z => c ≤ g z) ≤ Ex g / c := by
  rw [Pr_eq_Ex, div_eq_mul_inv, ← Ex_mul_const]
  refine Ex_mono fun z => ?_
  split_ifs with h
  · rwa [← div_eq_mul_inv, one_le_div hc]
  · exact mul_nonneg (hg z) (by positivity)

theorem Pr_equiv (e : Z ≃ Z') (E : Z' → Prop) : (Pr fun z => E (e z)) = Pr E := by
  unfold Pr
  rw [Fintype.card_congr e]
  congr 2
  exact card_bij (fun z _ => e z) (by simp) (by simp) fun z hz => ⟨e.symm z, by simpa using hz, by simp⟩

theorem Lens.Ex_get {B : Type} [Fintype B] [Nonempty Z] [Nonempty B] (l : Lens Z B) (g : B → ℝ) :
    (Ex fun z => g (l.get z)) = Ex g := by
  rw [l.Ex_set]; simp only [l.get_set]; exact Ex_const _

/-- One coordinate of a table. -/
def Lens.at {I T : Type} [DecidableEq I] (i : I) : Lens (I → T) T := ⟨fun g => g i, fun g t => update g i t, by simp, by simp, by simp⟩

/-- The coordinates of a table that an injective map names. -/
def Lens.sub {α β γ : Type} {f : α → β} (hf : Injective f) : Lens (β → γ) (α → γ) where
  get s := fun a => s (f a)
  set s b := extend f b s
  get_set s b := funext fun a => hf.extend_apply _ _ a
  set_get s := funext fun x => by
    by_cases h : ∃ a, f a = x
    · obtain ⟨a, rfl⟩ := h; rw [hf.extend_apply]
    · rw [extend_apply' _ _ _ h]
  set_set s b b' := funext fun x => by
    by_cases h : ∃ a, f a = x
    · obtain ⟨a, rfl⟩ := h; rw [hf.extend_apply, hf.extend_apply]
    · rw [extend_apply' _ _ _ h, extend_apply' _ _ _ h, extend_apply' _ _ _ h]

/-- An event that holds at one value at most. -/
theorem Pr_le_inv {E : Z → Prop} (h : ∀ a b, E a → E b → a = b) : Pr E ≤ 1 / Fintype.card Z := by
  unfold Pr
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast card_le_one.2 fun a ha b hb => h a b (by simpa using ha) (by simpa using hb)

/-- A surjective additive map sends a uniform value to a uniform value. -/
theorem Pr_hom [AddCommGroup Z] [AddCommGroup Z'] (φ : Z →+ Z') (hφ : Surjective φ) (E : Z' → Prop) :
    (Pr fun g => E (φ g)) = Pr E := by
  have h1 : ∀ h : Z', (Pr fun g => E (φ g + h)) = Pr fun g => E (φ g) := fun h => by
    obtain ⟨a, rfl⟩ := hφ h
    rw [← Pr_bij (Equiv.addRight a).bijective fun g => E (φ g)]
    simp
  have h2 : ∀ g : Z, (Pr fun h => E (φ g + h)) = Pr E := fun g => Pr_bij (Equiv.addLeft (φ g)).bijective E
  calc (Pr fun g => E (φ g)) = Ex fun h : Z' => Pr fun g => E (φ g + h) := by simp only [h1, Ex_const]
    _ = Ex fun g : Z => Pr fun h => E (φ g + h) := by
      simp only [Pr_eq_Ex]; exact Ex_comm fun (h : Z') (g : Z) => if E (φ g + h) then 1 else 0
    _ = Pr E := by simp only [h2, Ex_const]
end

/-- **Chebyshev's inequality for a sample mean.** The mean of `f` over the entries of a uniform table passes the mean of
`f` by `γ` with probability at most `B² / (|I| γ²)`. -/
theorem Pr_sample {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [Nonempty I] [Nonempty T] {f : T → ℝ} {B γ : ℝ}
    (h0 : ∀ t, 0 ≤ f t) (hB : ∀ t, f t ≤ B) (hγ : 0 < γ) :
    (Pr fun g : I → T => Ex f + γ ≤ Ex fun i => f (g i)) ≤ B ^ 2 / (Fintype.card I * γ ^ 2) := by
  let ψ : T → ℝ := fun t => f t - Ex f
  have hI : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have m0 : Ex ψ = 0 := by
    have := Ex_add ψ fun _ => Ex f
    simp only [ψ, sub_add_cancel, Ex_const] at this ⊢; linarith
  have m2 : ∀ t, ψ t * ψ t ≤ B ^ 2 := fun t => by
    have h1 : 0 ≤ Ex f := Ex_nonneg h0
    have h2 : Ex f ≤ B := Ex_le_of_le hB
    have := h0 t; have := hB t
    simp only [ψ]; nlinarith
  have cross : ∀ i i' : I, (Ex fun g : I → T => ψ (g i) * ψ (g i')) ≤ if i = i' then B ^ 2 else 0 := fun i i' => by
    split_ifs with h
    · subst h; exact Ex_le_of_le fun g => m2 _
    · rw [(Lens.at i).Ex_set]
      refine Ex_le_of_le fun g => le_of_eq ?_
      simp only [Lens.at, update_self, update_of_ne (Ne.symm h)]
      rw [Ex_mul_const, m0, zero_mul]
  calc _ ≤ Pr fun g : I → T => (Fintype.card I * γ) ^ 2 ≤ (∑ i, ψ (g i)) ^ 2 := by
        refine Pr_mono fun g hg => pow_le_pow_left₀ (by positivity) ?_ 2
        simp only [ψ, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
        have hg' : (Ex f + γ) * Fintype.card I ≤ ∑ i, f (g i) := (le_div_iff₀ hI).1 hg
        linarith
    _ ≤ (Ex fun g : I → T => (∑ i, ψ (g i)) ^ 2) / (Fintype.card I * γ) ^ 2 :=
        Pr_markov (fun _ => sq_nonneg _) (by positivity)
    _ ≤ (Fintype.card I * B ^ 2) / (Fintype.card I * γ) ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        simp only [sq (∑ i, _), sum_mul_sum, Ex_sum]
        exact (sum_le_sum fun i _ => sum_le_sum fun i' _ => cross i i').trans (by simp)
    _ = _ := by field_simp

/-- If one attempt gives a signature with the property `T` with probability at most `μ`, and attempts pass at rate at
least `α`, then signing gives such a signature with probability at most `μ / α`. -/
theorem Signer.Pr_sign {K P Y W C S : Type} (G : Signer K P Y W C S) [Fintype Y] [Nonempty Y] (k : K) (h : W → C)
    (T : S → Prop) {μ α : ℝ} (hα : 0 < α) (hr : α ≤ G.rate k h)
    (hμ : (Pr fun y => ∃ s, G.attempt k h y = some s ∧ T s) ≤ μ) :
    ∀ L : ℕ, (Pr fun ys : Fin L → Y => ∃ s, G.sign k h ys = some s ∧ T s) ≤ μ / α
  | 0 => by
    rw [Pr_congr (F := fun _ => False) fun ys => by simp [Signer.sign, first], Pr_false]
    exact div_nonneg ((Pr_nonneg _).trans hμ) hα.le
  | L + 1 => by
    have ih := G.Pr_sign k h T hα hr hμ L
    let l : Lens (Fin (L + 1) → Y) (Fin L → Y) :=
      ⟨fun ys => Fin.tail ys, fun ys t => Fin.cons (ys 0) t, by simp, by simp, by simp⟩
    have hfail : (Pr fun y : Y => ¬ (G.attempt k h y).isSome) ≤ 1 - α := by rw [Pr_not]; exact sub_le_sub_left hr 1
    have step : ∀ ys : Fin (L + 1) → Y, (Pr fun t => ∃ s, G.sign k h (l.set ys t) = some s ∧ T s) ≤
        (if ∃ s, G.attempt k h (ys 0) = some s ∧ T s then 1 else 0) +
          (if ¬ (G.attempt k h (ys 0)).isSome then 1 else 0) * (μ / α) := fun ys => by
      simp only [Signer.sign, first_succ, l, Fin.cons_zero, Fin.cons_succ]
      cases h0 : G.attempt k h (ys 0) with
      | none => simpa [Signer.sign] using ih
      | some s =>
        by_cases hT : T s
        · simpa [hT] using Pr_le_one _
        · simp [hT, Pr_false]
    rw [l.Pr_set]
    refine (Ex_mono step).trans ?_
    rw [Ex_add, Ex_mul_const]
    have e1 := (Lens.at (I := Fin (L + 1)) (T := Y) 0).Pr_get fun y => ∃ s, G.attempt k h y = some s ∧ T s
    have e2 := (Lens.at (I := Fin (L + 1)) (T := Y) 0).Pr_get fun y => ¬ (G.attempt k h y).isSome
    rw [Pr_eq_Ex] at e1 e2
    have h0 : 0 ≤ μ / α := div_nonneg ((Pr_nonneg _).trans hμ) hα.le
    calc _ = (Pr fun y => ∃ s, G.attempt k h y = some s ∧ T s) + (Pr fun y => ¬ (G.attempt k h y).isSome) * (μ / α) := by
          rw [← e1, ← e2]; congr!
      _ ≤ μ + (1 - α) * (μ / α) := add_le_add hμ (mul_le_mul_of_nonneg_right hfail h0)
      _ = μ / α := by field_simp; ring
end LowerBounds.Aggregate
