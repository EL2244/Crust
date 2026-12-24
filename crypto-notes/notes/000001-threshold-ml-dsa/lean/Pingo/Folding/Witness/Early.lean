import Pingo.Folding.Statement.Fold

/-! # Controls: each coin of the folding must follow the values that it tests

The chain hashes the pair of a level before its coin, and the last value before the last coin. If a coin is known first, each claim,
true or false, can be made true. The sent values in the proofs read the claim and the masks. -/
noncomputable section
namespace Pingo.Folding.Witness
variable {F : Type} [Field F]

/-- **Control: the coin of a level known before its pair.** For each claim, each coin and all masks, some pair makes the claim after
the level true. -/
theorem coin_first (two : (2 : F) ≠ 0) (k : ℕ) (c : Triple F) (s : F) (μ : F × F) : ∃ v, (step k s v μ c).Holds k := by
  set y := dot k (halve k s c.X) (halve k s c.Y) with hy
  by_cases h0 : s = 0
  · refine ⟨(y - μ.1, 0), ?_⟩
    simp only [Triple.Holds, step, ← hy]; subst h0; field_simp; ring
  by_cases h1 : s = 1
  · refine ⟨(c.Z - y - μ.1, 0), ?_⟩
    simp only [Triple.Holds, step, ← hy]; subst h1; field_simp; ring
  have h1' : s - 1 ≠ 0 := sub_ne_zero.2 h1
  refine ⟨(-μ.1, 2 * (y + s * (s - 2) * c.Z) / (s * (s - 1)) - μ.2), ?_⟩
  simp only [Triple.Holds, step, ← hy]; field_simp; ring

/-- **Control: the last coin known before the last value.** For each claim and each coin other than `Y`, some value gives `Δ = 0`. At the
coin 0 this is the check with no term `γ (X - x)`. -/
theorem last_first (c : Triple F) (γ : F) (h : c.Y 0 ≠ γ) : ∃ x, close x γ c = 0 := by
  have : c.Y 0 - γ ≠ 0 := sub_ne_zero.2 h
  exact ⟨(c.Z - γ * c.X 0) / (c.Y 0 - γ), by simp only [close]; field_simp; ring⟩

/-- **Control: the coins of the levels known first.** With at least one level, for each claim, all coins of the levels and all masks,
some pairs and some last value give `Δ = 0` at every last coin. -/
theorem all_first (two : (2 : F) ≠ 0) : ∀ (n : ℕ) (c : Triple F) (s : Fin (n + 1) → F) (μ : Fin (n + 1) → F × F),
    ∃ v x, ∀ γ, point (n + 1) v s x γ μ c = 0
  | 0, c, s, μ => by
    obtain ⟨v, hv⟩ := coin_first two 1 c (s 0) (μ 0)
    refine ⟨fun _ => v, (step 1 (s 0) v (μ 0) c).X 0, fun γ => ?_⟩
    simp only [Triple.Holds, dot, Finset.range_one, Finset.sum_singleton] at hv
    simp only [point, close, pow_zero, sub_self, mul_zero, zero_add, hv]
  | n + 1, c, s, μ => by
    obtain ⟨v, x, h⟩ := all_first two n (step (2 ^ (n + 1)) (s 0) 0 (μ 0) c) (Fin.tail s) (Fin.tail μ)
    exact ⟨Fin.cons 0 v, x, fun γ => by rw [point]; simpa using h γ⟩

end Pingo.Folding.Witness
