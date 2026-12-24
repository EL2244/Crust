import LowerBounds.Rounds.Proof.Balance
/-! # SampleInBall on one uniform row

By the exact count of `Fips204.ballExact`, a uniform row gives each challenge with the same chance, and runs out
with the miss rate, which `Fips204.rare` bounds by $2^{-340}$ from 221 bytes on. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Finset Real Common Fips204 LowerBounds.Oracle
open scoped ENNReal
attribute [local irreducible] challenges

/-- The chance that SampleInBall runs out of a uniform row of `n` bytes. -/
def miss (b : Bound) (n : ℕ) : ℝ := (ballOn ml65 b n [] none).toReal

theorem pr_ballOf (b : Bound) (n : ℕ) (a : Option (Fin 256 → ℤ)) :
    pr (fun o : Fin n → Fin 256 => (ballOf b o).map Vector.get = a) = (ballOn ml65 b n [] a).toReal := by
  rw [ballOn, onBytes, Count.unif_map_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, pr,
    card_filter]
  rfl

theorem miss_le {b : Bound} {n : ℕ} (h1 : 221 ≤ b.ball) (h2 : b.ball ≤ n) : 0 ≤ miss b n ∧ miss b n ≤ 1 / 2 ^ 340 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have e := (Count.ballExact ml65 (Or.inr (Or.inl rfl)) b n [] (by omega) h2).1
  have r := (Count.rare.1 b.ball h1).2.1
  have : ballOn ml65 b n [] none ≤ 1 / 2 ^ 340 := e ▸ r
  have := ENNReal.toReal_mono (by simp) this
  simpa [miss] using this

/-- Each challenge has the same chance, the rest of the mass over the number of challenges. -/
theorem q_eq {b : Bound} {n : ℕ} (h1 : 221 ≤ b.ball) (h2 : b.ball ≤ n) (c : Chal) :
    pr (fun o : Fin n → Fin 256 => (ballOf b o).map Vector.get = some c.1) = (1 - miss b n) / ballSize 49 := by
  have fair := (Count.ballExact ml65 (Or.inr (Or.inl rfl)) b n [] (by omega) h2).2.1
  have hc : ballOn ml65 b n [] (some c.1) = (1 - ballOn ml65 b n [] none) / #(challenges 49) := (fair c.1).1 c.2
  rw [pr_ballOf, hc, ENNReal.toReal_div, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_natCast, Count.card_challenges]
  rfl

theorem pr_none (b : Bound) (n : ℕ) : pr (fun o : Fin n → Fin 256 => ballOf b o = none) = miss b n := by
  rw [miss, ← pr_ballOf]
  congr 1
  funext o
  simp [Option.map_eq_none_iff]

/-- One row of a uniform table is a uniform row. -/
theorem pr_row {A S : Type} [Fintype A] [DecidableEq A] [Fintype S] [Nonempty S] (E : S → Prop) (a : A) :
    pr (fun G : A → S => E (G a)) = pr E := by
  rw [pr_eq, pr_eq, avg_update a]
  simp only [Function.update_self]
  exact avg_const _

theorem runs_out_proof : RunsOut := by
  intro X b n y h1 h2
  simp_rw [sib_withStream]
  rw [pr_row (fun o => ballOf b o = none) y, pr_none]
  exact (miss_le h1 h2).2

end LowerBounds.Rounds
