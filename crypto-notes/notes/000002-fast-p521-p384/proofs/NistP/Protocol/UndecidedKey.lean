import NistP.Protocol.UndecidedCount

/-!
# The relations of a chain for numbers in lowest terms

Let `U P + V Q + t G = 0` be the true equation, with `U` and `V` coprime. A relation `a₀ P + a₁ Q + g G = 0` near its numbers divided by
`2^p` names `P`, unless `V a₀ - U a₁` vanishes modulo `n`. This number is small, so it vanishes outright, and `(a₀, a₁)` is a
multiple of `(U, V)`: zero at the top of the chain, or the equation itself at its end.
-/
namespace NistP.Vartime
open Finset Curve

private theorem multiple_cases {U V a₀ a₁ τ₀ τ₁ : ℤ} {E p l w p₁ n : ℕ} (b₀ : |U + τ₀| ≤ 2 ^ l) (b₁ : |V + τ₁| ≤ 2 ^ l)
    (t₀ : |τ₀| ≤ 1) (t₁ : |τ₁| ≤ 1) (m₀ : Near E (U + τ₀) p a₀) (m₁ : Near E (V + τ₁) p a₁) (hco : IsCoprime U V)
    (hw : 2 ^ w ≤ |U| ∨ 2 ^ w ≤ |V|) (n1 : 2 * ((2 ^ l + 1) * (E + 1)) < n) (n2 : E * 2 ^ p₁ + 2 * E + 2 < 2 ^ w)
    (z : (n : ℤ) ∣ V * a₀ - U * a₁) :
    ∃ j, a₀ = j * U ∧ a₁ = j * V ∧ ¬ (n : ℤ) ∣ V ∧ (j = 0 ∧ p₁ ≤ p ∨ p = 0 ∧ j = 1) := by
  have n1' : 2 * (((2 : ℤ) ^ l + 1) * (E + 1)) < n := by exact_mod_cast n1
  have n2' : (E : ℤ) * 2 ^ p₁ + 2 * E + 2 < 2 ^ w := by exact_mod_cast n2
  have hE := Int.natCast_nonneg E
  have hp0 : (1 : ℤ) ≤ 2 ^ p := one_le_pow₀ one_le_two
  have hl0 : (1 : ℤ) ≤ 2 ^ l := one_le_pow₀ one_le_two
  have h1 : (0 : ℤ) ≤ E * 2 ^ p₁ := by positivity
  have size {x τ : ℤ} (b : |x + τ| ≤ 2 ^ l) (t : |τ| ≤ 1) : |x| ≤ 2 ^ l + 1 := by
    rw [abs_le] at *; omega
  have rest {x τ a : ℤ} (m : Near E (x + τ) p a) (t : |τ| ≤ 1) : |x - 2 ^ p * a| ≤ E * 2 ^ p + 1 := by
    rw [Near] at m
    generalize 2 ^ p * a = y at *
    generalize (E : ℤ) * 2 ^ p = y at *
    rw [abs_le] at *; omega
  have bU := size b₀ t₀
  have bV := size b₁ t₁
  have r₀ := rest m₀ t₀
  have r₁ := rest m₁ t₁
  clear size rest b₀ b₁ t₀ t₁ m₀ m₁ n1 n2
  have z0 : V * a₀ - U * a₁ = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd z (lt_of_le_of_lt (le_of_mul_le_mul_left (a := 2 ^ p) ?_ (by positivity)) n1')
    have s : (E : ℤ) * 2 ^ p + 1 ≤ 2 ^ p * (E + 1) := by linarith
    calc 2 ^ p * |V * a₀ - U * a₁| = |U * (V - 2 ^ p * a₁) - V * (U - 2 ^ p * a₀)| := by
          rw [show U * (V - 2 ^ p * a₁) - V * (U - 2 ^ p * a₀) = 2 ^ p * (V * a₀ - U * a₁) by ring, abs_mul,
            abs_of_pos (show (0 : ℤ) < 2 ^ p by positivity)]
      _ ≤ |U| * |V - 2 ^ p * a₁| + |V| * |U - 2 ^ p * a₀| := by rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ (2 ^ l + 1) * (2 ^ p * (E + 1)) + (2 ^ l + 1) * (2 ^ p * (E + 1)) :=
          add_le_add (mul_le_mul bU (r₁.trans s) (abs_nonneg _) (by positivity))
            (mul_le_mul bV (r₀.trans s) (abs_nonneg _) (by positivity))
      _ = 2 ^ p * (2 * ((2 ^ l + 1) * (E + 1))) := by ring
  obtain ⟨j, rfl, rfl⟩ : ∃ j, a₀ = j * U ∧ a₁ = j * V := by
    obtain ⟨x, y, e⟩ := hco
    exact ⟨x * a₀ + y * a₁, by linear_combination -a₀ * e + y * z0, by linear_combination -a₁ * e - x * z0⟩
  have big : 2 ^ w * |1 - 2 ^ p * j| ≤ E * 2 ^ p + 1 := by
    rw [show U - 2 ^ p * (j * U) = U * (1 - 2 ^ p * j) by ring, abs_mul] at r₀
    rw [show V - 2 ^ p * (j * V) = V * (1 - 2 ^ p * j) by ring, abs_mul] at r₁
    exact hw.elim (fun h => (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans r₀)
      fun h => (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans r₁
  refine ⟨j, rfl, rfl, fun e => ?_, ?_⟩
  · have : (2 : ℤ) ^ l + 1 ≤ (2 ^ l + 1) * (E + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
    obtain rfl := Int.eq_zero_of_abs_lt_dvd e (by linarith)
    have := Int.isUnit_iff_abs_eq.1 (isCoprime_zero_right.1 hco)
    rw [this, abs_zero] at hw
    rcases hw with h | h <;> linarith
  clear r₀ r₁ z0 z hco hw bU bV n1'
  by_cases j0 : j = 0
  · refine .inl ⟨j0, by_contra fun hc => ?_⟩
    have : (E : ℤ) * 2 ^ p ≤ E * 2 ^ p₁ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two (by omega)) hE
    rw [j0, mul_zero, sub_zero, abs_one, mul_one] at big
    linarith
  refine .inr (by_contra fun e1 => ?_)
  have half : 2 ^ p ≤ 2 * |1 - 2 ^ p * j| := by
    rcases p with _ | p
    · have : j ≠ 1 := fun e => e1 ⟨rfl, e⟩
      have := Int.one_le_abs (show 1 - j ≠ 0 by omega)
      rw [pow_zero, one_mul]; linarith
    · have h2 : (1 : ℤ) ≤ 2 ^ p := one_le_pow₀ one_le_two
      rw [pow_succ]
      generalize (2 : ℤ) ^ p = q at h2
      rcases lt_or_gt_of_ne j0 with h | h
      · have := le_abs_self (1 - q * 2 * j); nlinarith
      · have := neg_le_abs (1 - q * 2 * j); nlinarith
  have h3 : 2 ^ w * 2 ^ p ≤ 2 ^ w * (2 * |1 - 2 ^ p * j|) := mul_le_mul_of_nonneg_left half (by positivity)
  have h4 : (2 * E + 3 : ℤ) * 2 ^ p ≤ 2 ^ w * 2 ^ p := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

variable {C : Curve} {h : ℕ} {g : ℤ → ℤ → ℤ → ℤ → Bool → C.Point → C.Point → Fast C} {γ : C.S}
  {c c₂ c' E F top : ℕ} {T : Finset C.S} {dom : ℤ → ℤ → ℤ × ℤ × ℤ → Prop}

/-- For a fixed scalar of `G` the equation removes the second point from a relation. What is left is trivial only if the
coefficients are a multiple of those of the equation, which numbers in lowest terms allow only at the two ends. -/
theorem NearRel'.seldomKey (H : NearRel' h g γ c c₂ c' E F top T dom) (hγ : γ ≠ 0) {l w : ℕ}
    (hd : ∀ k₀ k₁ τ, dom k₀ k₁ τ → |k₀| ≤ 2 ^ l ∧ |k₁| ≤ 2 ^ l ∧ |τ.1| ≤ 1 ∧ |τ.2.1| ≤ 1 ∧
      ¬ (2 ∣ k₀ - τ.1 ∧ 2 ∣ k₁ - τ.2.1))
    (p₁ : ℕ) (n1 : 2 * ((2 ^ l + 1) * (E + 1)) < C.n) (n2 : E * 2 ^ p₁ + 2 * E + 2 < 2 ^ w)
    (n3 : 2 ^ (c₂ - p₁) + F < 2 ^ c) (n4 : 2 ^ (c₂ - p₁) + F + (2 ^ (c' - p₁) + F) * 2 ^ c < C.n) :
    SeldomKey h g (lowestDom dom w) #T ((top + 1) * ((2 * E + 1) ^ 2 * (2 * F + 1) ^ 2)) := by
  classical
  rintro k₀ k₁ τ ⟨hτ, hco, hw⟩
  obtain ⟨b₀, b₁, t₀, t₁, -⟩ := hd k₀ k₁ τ hτ
  refine ⟨T, le_rfl, fun t ht => ?_⟩
  obtain ⟨κ₂, κ₃, hκ, b₂, b₃, H⟩ := H k₀ k₁ τ hτ t ht
  obtain ⟨U, rfl⟩ : ∃ U, k₀ = U + τ.1 := ⟨_, (sub_add_cancel _ _).symm⟩
  obtain ⟨V, rfl⟩ : ∃ V, k₁ = V + τ.2.1 := ⟨_, (sub_add_cancel _ _).symm⟩
  rw [add_sub_cancel_right, add_sub_cancel_right] at hco hw
  refine ⟨((range (top + 1)).sigma fun p => (around ((U + τ.1) / 2 ^ p) E ×ˢ around ((V + τ.2.1) / 2 ^ p) E) ×ˢ
    around (κ₂ / 2 ^ p) F ×ˢ around (κ₃ / 2 ^ p) F).image fun x =>
      (-(((V * x.2.1.1 - U * x.2.1.2 : ℤ) : C.S)⁻¹ * (V * (((x.2.2.1 + x.2.2.2 * 2 ^ c : ℤ) : C.S) * γ) -
        x.2.1.2 * (t - τ.2.2)))) • C.G, card_image_le.trans (by simp [sq]), fun P hP Q h₀ h₁ he hz => hP ?_⟩
  obtain ⟨p, hp, a₀, a₁, a₂, a₃, hne, m₀, m₁, m₂, m₃, hr, hl⟩ := H P Q h₀ h₁ hz
  refine mem_image.2 ⟨⟨p, (a₀, a₁), a₂, a₃⟩, by
    simp only [mem_sigma, mem_range, mem_product]
    exact ⟨by omega, ⟨m₀.mem, m₁.mem⟩, m₂.mem, m₃.mem⟩, ?_⟩
  generalize hg : ((a₂ + a₃ * 2 ^ c : ℤ) : C.S) * γ = y at hr
  have rel : ((V * a₀ - U * a₁ : ℤ) : C.S) • P + (V * y - a₁ * (t - τ.2.2)) • C.G = 0 := by
    simp only [← intCast_smul] at he hr
    push_cast at he ⊢
    linear_combination (norm := module) (V : C.S) • hr - (a₁ : C.S) • he
  have key : ((V * a₀ - U * a₁ : ℤ) : C.S) ≠ 0 := fun z => by
    have zy : V * y - a₁ * (t - τ.2.2) = 0 :=
      ((smul_eq_zero_iff _ C.G).1 (by rw [← rel, z]; module)).resolve_right C.G_ne_zero
    obtain ⟨j, rfl, rfl, hV, hj⟩ := multiple_cases b₀ b₁ t₀ t₁ m₀ m₁ hco hw n1 n2
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 z)
    have hV : (V : C.S) ≠ 0 := fun e => hV ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
    have zy : y = j * (t - τ.2.2) := mul_left_cancel₀ hV (by push_cast at zy; linear_combination zy)
    rcases hj with ⟨rfl, hp₁⟩ | ⟨rfl, rfl⟩
    · have := eq_zero_of_cast_two ((mul_eq_zero.1 (hg.trans (by simpa using zy))).resolve_right hγ)
        (m₂.abs_le b₂ hp₁) (m₃.abs_le b₃ hp₁) n3 n4
      exact hne ⟨zero_mul _, zero_mul _, this⟩
    · refine hl rfl ⟨by ring, by ring, ?_⟩
      push_cast at hκ hg zy ⊢
      linear_combination hκ - hg - zy
  simp only [hg]
  linear_combination (norm := module) (-((V * a₀ - U * a₁ : ℤ) : C.S)⁻¹) • rel + inv_mul_cancel₀ key • P

end NistP.Vartime
