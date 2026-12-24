import LowerBounds.Rounds.Proof.Cost
/-! The sizes of the challenge spaces, and the level of ML-DSA-65. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle

theorem ballSize_eq (τ : ℕ) : ballSize τ = Nat.descFactorial 256 τ / τ.factorial * 2 ^ τ := by
  rw [ballSize, Nat.choose_eq_descFactorial_div_factorial]
theorem ball39 : ballSize 39 = 10632454734439260654968992334485917220317098900012924928000 := by
  rw [ballSize_eq]; decide +kernel
theorem ball49 : ballSize 49 = 68486703327623956089204606554598213090738065566252813145704759296000 := by
  rw [ballSize_eq]; decide +kernel
theorem ball60 : ballSize 60 =
    233962245085473268146740906771464689968014948959082128692806487994874095206400 := by
  rw [ballSize_eq]; decide +kernel

/-- A power of two with one decimal place in the exponent is compared through tenth powers. -/
theorem rpow_tenth_lt {e x y : ℝ} (a : ℕ) (he : e * 10 = a) (hy : 0 ≤ y) (h : 2 ^ a * x ^ 10 < y ^ 10) :
    (2 : ℝ) ^ e * x < y := by
  refine lt_of_pow_lt_pow_left₀ 10 hy ?_
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Nat.cast_ofNat, he, Real.rpow_natCast]
  exact h

set_option exponentiation.threshold 6000 in
theorem sizes_proof : Sizes := by
  have lower : ∀ (e : ℝ) (a B : ℕ), e * 10 = a → 2 ^ a < B ^ 10 → (2 : ℝ) ^ e < B := fun e a B he h => by
    have := rpow_tenth_lt (x := 1) (y := B) a he (Nat.cast_nonneg _) (by rw [one_pow, mul_one]; exact_mod_cast h)
    rwa [mul_one] at this
  have upper : ∀ (e : ℝ) (a B l : ℕ), e * 10 = a → 2 ^ a * (16 * B) ^ 10 < (2 ^ l) ^ 10 →
      16 * (2 : ℝ) ^ e * B < 2 ^ l := fun e a B l he h => by
    have := rpow_tenth_lt (x := 16 * B) (y := 2 ^ l) a he (by positivity) (by exact_mod_cast h)
    linarith
  refine ⟨⟨lower _ 1927 _ (by norm_num) ?_, upper _ 592 _ _ (by norm_num) ?_⟩,
    ⟨lower _ 2253 _ (by norm_num) ?_, upper _ 1546 _ _ (by norm_num) ?_⟩,
    lower _ 2570 _ (by norm_num) ?_, upper _ 2509 _ _ (by norm_num) ?_, upper _ 1229 _ _ (by norm_num) ?_⟩
  all_goals (simp only [ball39, ball49, ball60]; decide +kernel)

/-- The cost bound at any size of the challenge space, against a level `A`. -/
theorem level_of {Ω V M W Y C Z Cl : Type} [Fintype Ω] [Nonempty Ω] [Fintype M] [Fintype W] [Fintype Y] [Nonempty Y]
    [Fintype Cl] [Nonempty Cl] {S : Scheme Ω V M W Y C Z} {K L Q B : ℕ} {Λ : Lister S K L} {T : Convert V W C Z Cl}
    {p b A Q' : ℝ} {μ : Fin (requests K L (Fintype.card Cl) B) → M} {μ' : Fin (targets K L (Fintype.card Cl) B) → M}
    (hA : 0 < A) (hup : 16 * b * B < A ^ 2) (hAB : A ≤ 1.2 * B) (hQB : (1000 * (Q' + 1)) ^ 2 ≤ B)
    (hinj : Injective (Sum.elim μ μ')) (hB : ∀ v, (S.fmt v).Balanced (0.999 / B) (1.001 / B)) (hK : 0 < K)
    (hKL : K ≤ L) (hQ : Q ≤ Q') (hp : 0 < p)
    (hsum : requests K L (Fintype.card Cl) B * p ≤ ∑ i, ends Λ T (μ i))
    (hbits : K * L * Fintype.card Cl / p ^ 2 ≤ b) :
    (Q + requests K L (Fintype.card Cl) B * L + targets K L (Fintype.card Cl) B : ℝ) < A * success Λ T μ μ' := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hKL' : (K : ℝ) ≤ L := by exact_mod_cast hKL
  have hP1 : (1 : ℝ) ≤ Fintype.card Cl := by exact_mod_cast Fintype.card_pos
  have hBr : (0 : ℝ) < B := by linarith
  have hLr : (0 : ℝ) < L := hKr.trans_le hKL'
  set P : ℝ := (Fintype.card Cl : ℝ) with hP
  -- The square of 4Γ is 16 K L P B / p².
  have hΓ : 4 * (√(K * L * P * B) / p) < A := by
    refine lt_of_pow_lt_pow_left₀ 2 hA.le ?_
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
    calc (4 : ℝ) ^ 2 * (K * L * P * B / p ^ 2) = 16 * (K * L * P / p ^ 2) * B := by ring
      _ ≤ 16 * b * B := by gcongr
      _ < A ^ 2 := hup
  have hW : 1000 * (Q + 1) * (K : ℝ) ≤ √(K * L * P * B) := by
    refine Real.le_sqrt_of_sq_le ?_
    calc (1000 * (Q + 1) * (K : ℝ)) ^ 2 ≤ (1000 * (Q' + 1) * K) ^ 2 := by gcongr
      _ = (K : ℝ) * K * 1 * (1000 * (Q' + 1)) ^ 2 := by ring
      _ ≤ (K : ℝ) * L * P * B := by gcongr
  have hc := cost_proof Ω V M W Y C Z Cl S K L B Q Λ T (1 / 1000) p μ μ' hinj (by norm_num) le_rfl
    (fun v => by convert hB v using 2 <;> norm_num) hK (hK.trans_le hKL) hp hsum (by linarith) hW
  have hs : 0 < success Λ T μ μ' := by
    refine (pr_nonneg _).lt_of_ne fun h => ?_
    have h' : success Λ T μ μ' = 0 := h.symm
    rw [h', mul_zero] at hc
    have hm : (0 : ℝ) < requests K L (Fintype.card Cl) B := by
      exact_mod_cast Nat.ceil_pos.2 (Real.sqrt_pos.2 (by positivity))
    exact absurd hc (not_le.2 (by positivity))
  exact hc.trans_lt (mul_lt_mul_of_pos_right hΓ hs)

theorem level_of_sizes {τ e lam : ℕ} {b : ℝ} (hup : 16 * 2 ^ b * (ballSize τ : ℝ) < 2 ^ (lam * 2))
    (hAB : 2 ^ lam ≤ ballSize τ) (hQB : (1000 * (2 ^ e + 1)) ^ 2 ≤ ballSize τ) : Level τ e lam b := by
  intro Ω V M W Y C Z Cl _ _ _ _ _ _ _ _ S K L Q Λ T p P B m m' μ μ' hinj hB hK hKL hQ hp hsum hbits
  have h1 : (2 : ℝ) ^ lam ≤ ballSize τ := by exact_mod_cast hAB
  exact level_of (Q' := 2 ^ e) (by positivity) (by rw [← pow_mul]; exact hup)
    (by linarith [Nat.cast_nonneg (α := ℝ) (ballSize τ)]) (by exact_mod_cast hQB) hinj hB hK hKL
    (by exact_mod_cast hQ) hp hsum hbits

theorem levels_proof : Levels := by
  obtain ⟨⟨-, h44⟩, ⟨-, h65⟩, -, h87, h87'⟩ := sizes_proof
  refine ⟨level_of_sizes h65 ?_ ?_, level_of_sizes h44 ?_ ?_, level_of_sizes h87 ?_ ?_, level_of_sizes h87' ?_ ?_⟩
  all_goals (simp only [ball39, ball49, ball60]; decide +kernel)

end LowerBounds.Rounds
