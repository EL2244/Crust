import OneRound.Game

/-! Adversaries of the full game that draw coins from a finite set before their first move. -/

open scoped BigOperators Classical
open Finset

namespace OneRound.Scheme.Game

variable {X Server W K R : Type} {Y : X → Type} {T : ℕ} {P : Scheme Y Server T W K} {G : P.Game} [Fintype K] [Fintype R]
  (B : R → G.Adversary)

/-- With uniform coins `r`, the advantage is at most the mean of the advantages for fixed coins. -/
theorem advantage_coins :
    |Pr (fun x : R × G.Ω × G.Draw => (result (B x.1) true x.2).1 = true) -
      Pr fun x : R × G.Ω × G.Draw => (result (B x.1) false x.2).1 = true| ≤ 𝔼 r, advantage (B r) := by
  rw [Pr_prod, Pr_prod, ← expect_sub_distrib]
  exact abs_expect_le ..

/-- The probability of a false key is the mean of the probabilities for fixed coins. -/
theorem wrong_coins (real : Bool) : Pr (fun x : R × G.Ω × G.Draw => (result (B x.1) real x.2).2.wrong) =
    𝔼 r, Pr fun ω => (result (B r) real ω).2.wrong := Pr_prod _

end OneRound.Scheme.Game
