import LowerBounds.Rounds.Proof.OneOracleArith
import LowerBounds.Rounds.Proof.OneOracleTools
/-! The birthday bound over a family at its own bound on calls, and the sizes that a bound on Γ gives. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle

section
variable {Ω S V M W Y C Z Cl R : Type} [Fintype Ω] [Nonempty Ω] [Fintype M] [Nonempty M] [Fintype W] [Fintype Y]
  [Nonempty Y] [Fintype Cl] [Nonempty Cl] [Fintype R] [Nonempty R]

/-- **The birthday bound over the family**, at the family's own bound on calls. -/
theorem family_birthday_at {Q K L : ℕ} (A : R → Whole Ω S V M W Y C Z Q) (Λ : ∀ r, (A r).Lister K L)
    (T : Convert V W C Z Cl) (good : R → Prop) (m m' : ℕ) (B : ℝ) (hB : 0 < B) (hK : 0 < K) (hm : 0 < m)
    (hrate : m * K * ((1 + 1 / 1000) / B) ≤ Fintype.card Cl)
    (hbal : ∀ r, good r → ∀ v, ((A r).fmt v).Balanced ((1 - 1 / 1000) / B) ((1 + 1 / 1000) / B)) :
    birthdayBound K L (Fintype.card Cl) B (Fintype.card M) Q m m' (avg fun r => Whole.ends (Λ r) T) -
        avg (fun r => ind (¬good r)) ≤ avg fun r => ind (good r) * Whole.success (Λ r) T m m' := by
  let bB : ℝ → ℝ := birthdayBound K L (Fintype.card Cl) B (Fintype.card M) Q m m'
  have hbB1 : ∀ x, x ≤ 1 → bB x ≤ 1 := fun x hx =>
    birthdayBound_le_one (by exact_mod_cast hK) (Nat.cast_nonneg _) (by exact_mod_cast Fintype.card_pos) hB
      (by exact_mod_cast Fintype.card_pos) (by positivity) hm hx hrate
  have hsucc : ∀ r, ind (good r) * bB (Whole.ends (Λ r) T) ≤ ind (good r) * Whole.success (Λ r) T m m' := by
    intro r
    by_cases hG : good r
    · rw [ind_pos hG, one_mul, one_mul]
      have fb := (fresh_birthday_proof Ω S V M W Y C Z Cl Q K L m m' (A r) (Λ r) T ((1 - 1 / 1000) / B)
        ((1 + 1 / 1000) / B) (div_nonneg (by norm_num) hB.le) (hbal r hG) hK hm (by convert hrate using 1)).2
      refine le_of_eq_of_le ?_ fb
      simp only [bB, birthdayBound]
    · rw [ind_neg hG, zero_mul, zero_mul]
  have haff : avg (fun r => bB (Whole.ends (Λ r) T)) = bB (avg fun r => Whole.ends (Λ r) T) := by
    simp only [bB]
    simp only [birthdayBound_affine _ _ _ _ _ _ m m' (Whole.ends _ _),
      birthdayBound_affine _ _ _ _ _ _ m m' (avg fun r => Whole.ends (Λ r) T)]
    rw [avg_add, avg_const, avg_mul_left]
  have s1 : ∀ r, Whole.ends (Λ r) T ≤ 1 := fun r => pr_le_one _
  calc bB (avg fun r => Whole.ends (Λ r) T) - avg (fun r => ind (¬good r))
      = avg fun r => (bB (Whole.ends (Λ r) T) - ind (¬good r)) := by rw [avg_sub, haff]
    _ ≤ _ := avg_mono fun r => (ind_mul_ge (hbB1 _ (s1 r))).trans (hsucc r)
end

/-- The sizes that a bound $\Gamma \le 2^{200}$ gives, and the rate of `FreshBirthday`. -/
theorem gamma_sizes {K q P B : ℕ} {p : ℝ} (h225 : (2 : ℝ) ^ 225 ≤ B) (hK : 0 < K) (hKq : K ≤ q) (hP : 1 ≤ P)
    (hp : 0 < p) (hp1 : p ≤ 1) (hΓ : √(K * q * P * B : ℝ) / p ≤ 2 ^ 200) :
    0 < requests K q P B ∧ (requests K q P B : ℝ) * K * ((1 + 1 / 1000) / B) ≤ P ∧
      (requests K q P B : ℝ) ≤ 2 ^ 200 + 1 ∧ (targets K q P B : ℝ) ≤ 2 ^ 200 + 1 := by
  set m := requests K q P B with hmdef
  set n := targets K q P B with hndef
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hKL' : (K : ℝ) ≤ q := by exact_mod_cast hKq
  have hq0 : (0 : ℝ) < q := by linarith
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hBr : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) h225
  have hKLp : (0 : ℝ) < K * q := mul_pos hK0 hq0
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℝ, m₀ = √(P * B / (K * q) : ℝ) := ⟨_, rfl⟩
  have h0 : 0 < m₀ := hm₀ ▸ Real.sqrt_pos.2 (by positivity)
  have hsq : m₀ ^ 2 * (K * q) = P * B := by
    rw [hm₀, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hKLp.ne']
  have hG : √(K * q * P * B : ℝ) = m₀ * K * q := by
    rw [show (K * q * P * B : ℝ) = (m₀ * K * q) ^ 2 by linear_combination (-(K * q : ℝ)) * hsq,
      Real.sqrt_sq (by positivity)]
  rw [hG] at hΓ
  have h1 : m₀ ≤ m := hm₀ ▸ Nat.le_ceil _
  have h2 : (m : ℝ) < m₀ + 1 := hm₀ ▸ Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hmr := h0.trans_le h1
  have hW : 2 ^ 112 ≤ m₀ * q := by
    refine le_of_sq (by positivity) (by positivity) ?_
    have a : m₀ ^ 2 * (K * q) ≤ m₀ ^ 2 * (q * q) := by gcongr
    have b : 1 * (B : ℝ) ≤ P * B := by gcongr
    calc ((2 : ℝ) ^ 112) ^ 2 ≤ 2 ^ 225 := by norm_num
      _ ≤ (m₀ * q) ^ 2 := by nlinarith
  have hΓp : m₀ * K * q ≤ 2 ^ 200 * p := by rw [div_le_iff₀ hp] at hΓ; exact hΓ
  have hm0 : m₀ ≤ 2 ^ 200 := by
    have : m₀ * 1 ≤ m₀ * (K * q) := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hKr (by linarith)) h0.le
    nlinarith
  have hn1 : (n : ℝ) < m₀ * q + 1 := by
    have e1 : P * B / (m * K) ≤ m₀ * q := by
      rw [div_le_iff₀ (by positivity), ← hsq]
      calc m₀ ^ 2 * (K * q) = m₀ * q * (m₀ * K) := by ring
        _ ≤ m₀ * q * (m * K) := by gcongr
    have : (n : ℝ) < P * B / (m * K) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hx : m₀ * K * q ≤ 0.3 * B * (0.999 * p) := by
    have : (2 : ℝ) ^ 200 ≤ 0.3 * 2 ^ 225 * 0.999 := by norm_num
    nlinarith
  have h13 := round_le hP1 hBr (by linarith : 0.999 * p ≤ 1) h0 hsq hx h2
  have hξ := rate_le (θ := 1 / 1000) hK0 hBr h0 (le_refl _) hsq hmr h13 (by linarith [show (1000 : ℝ) ≤ 2 ^ 112 by norm_num])
  refine ⟨Nat.cast_pos.mp hmr, hξ, by linarith, ?_⟩
  have : m₀ * q ≤ 2 ^ 200 := by nlinarith
  linarith

end LowerBounds.Rounds
