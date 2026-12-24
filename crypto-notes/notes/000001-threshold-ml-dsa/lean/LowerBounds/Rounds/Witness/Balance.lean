import LowerBounds.Rounds.Proof.BalanceGood
/-! # Witnesses for the balance of SampleInBall

The bounds can be met: at the least bound of Appendix C the balance holds, and at 256 and 300 bytes the tables are good.
The control shows that the bound on the stream matters. With 8 bytes, SampleInBall reads the signs and nothing else,
every stream runs out, every hash value names `c₀`, and no table is balanced. -/
noncomputable section
namespace LowerBounds.Rounds.Witness
open Classical Common Fips204 LowerBounds.Oracle LowerBounds.Rounds
attribute [local irreducible] challenges

/-- At the least bound of Appendix C, 221 bytes, the balance holds for all tables but a share $2^{-1000}$. -/
theorem least_balanced (X : Xof) (c₀ : Chal) (pk : Bytes) :
    1 - 1 / 2 ^ 1000 ≤ pr fun G : Str 48 → Fin 221 → Fin 256 =>
      (ballFmt (withStream X G) Bound.least c₀ pk).Balanced (0.999 / ballSize 49) (1.001 / ballSize 49) :=
  balance_proof X Bound.least 221 c₀ pk le_rfl le_rfl

/-- At 300 bytes, all tables but a share $2^{-146}$ are good. -/
theorem good_at_300 (X : Xof) (c₀ : Chal) :
    1 - 1 / 2 ^ 146 ≤ pr fun G : Str 48 → Fin 300 → Fin 256 => GoodTable X ⟨300, 481, 298, 814⟩ c₀ G :=
  good_tables_proof X _ 300 c₀ le_rfl le_rfl

/-- With 8 bytes, SampleInBall never gives a challenge. -/
theorem short_runs_out (X : Xof) {b : Bound} (hb : b.ball = 8) (rho : Bytes) : sampleInBall ml65 X b rho = none := by
  cases e : sampleInBall ml65 X b rho with
  | none => rfl
  | some a =>
    have := ((sampleInBall_eq_some (by decide) rho a).1 e).1
    simp [ballAfter, hb] at this

/-- **Control.** With 8 bytes, no table gives a balanced format: every hash value names `c₀`. -/
theorem short_unbalanced (X : Xof) {b : Bound} (hb : b.ball = 8) {n : ℕ} (G : Str 48 → Fin n → Fin 256) (c₀ : Chal)
    (pk : Bytes) : ¬ (ballFmt (withStream X G) b c₀ pk).Balanced (0.999 / ballSize 49) (1.001 / ballSize 49) := by
  intro h
  have all : pr (fun y => (ballFmt (withStream X G) b c₀ pk).chal y = c₀) = 1 := by
    rw [pr_eq]
    have : ∀ y, ind ((ballFmt (withStream X G) b c₀ pk).chal y = c₀) = 1 := fun y =>
      ind_pos (chalOf_none (short_runs_out _ hb y.1))
    simp_rw [this]; exact avg_const 1
  have hi := (h c₀).2
  rw [all] at hi
  have := ball49_bounds.1
  rw [le_div_iff₀ (lt_of_lt_of_le (by positivity) this)] at hi
  linarith [show (1.001 : ℝ) < 2 ^ 225 by norm_num]

/-- At the code's cap of 256 bytes, all tables but a share $2^{-40}$ are good. -/
theorem good_at_256 (X : Xof) (c₀ : Chal) :
    1 - 1 / 2 ^ 40 ≤ pr fun G : Str 48 → Fin 256 → Fin 256 => GoodTable X ⟨256, 481, 298, 814⟩ c₀ G :=
  good_at_cap_proof X _ 256 c₀ le_rfl le_rfl

end LowerBounds.Rounds.Witness
