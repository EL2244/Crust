import Glaze.Game.Statement.LineClosed

/-! # Glaze: the heavy draws as programs on fair bits

The programs of `Statement/Line` draw a uniform number below any bound in one exact draw. Here they toss fair coins alone, so the bounds on each path need no such draw.
In the proof each draw below a bound becomes code on bits within `2⁻²⁸⁵` of it. The price is a factor `2¹⁰` in steps, `2⁷` in length and 2 in the distance of a round.
The length counts each symbol as if it were such a draw. The cover and the closed bounds keep their numbers. What `Statement/Line` lists as not covered stays so.
With no cap, the heavy draws of `2⁷²` attempts take at most `2^88.2` steps on average and `2¹⁶²` on the worst path, beside the term for the input. The coin of `tilted` lies outside these programs, and no
program on bits tosses it exactly. -/
noncomputable section
namespace Glaze.Game.Line
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine Cost Cost.Val Heavy
open Finset hiding image

/-- Each draw gives as many uniform bits as its input says, at one step for each bit. -/
def bits : Library := { coins with law := fun _ => coins.law 1, fee := fun _ => coins.fee 1 }
/-- `Takes` on fair bits, at `2³²` symbols. -/
def TakesOnBits (ρ : Row) (α : Type) [Data α] (M : Cost.Code) (T k : ℕ) : Prop := M.size ≤ 2 ^ 32 ∧
  ∀ (C : Finset (Party ρ)) h e c, 1 ≤ h → h ≤ ρ.m → h + #C = ρ.T → Fit c →
    ∀ r ∈ (ran bits M C e c h).support, Codes α r.1 ∧ r.2 ≤ T + k * (input C e c h).size
/-- **A round takes `2⁷⁰` steps on fair bits and lies within `2⁻²¹⁹` of the written round.** The sampler runs `2²⁰` such rounds in `2⁹⁰` steps. It covers the weights
up to `2⁻²⁷²`, and the closed bounds hold at it. -/
def OnBits : Prop := ∀ ρ ∈ rows, ∃ M₁ M, TakesOnBits ρ (Option (Drawn ρ)) M₁ (2 ^ 70) (2 ^ 18) ∧ TakesOnBits ρ (Drawn ρ) M (2 ^ 90) (2 ^ 38) ∧
  (∀ (C : Finset (Party ρ)) h e c, 1 ≤ h → h ≤ ρ.m → h + #C = ρ.T → Fit c → statDist (gives bits M₁ C e c h _) (oneRound C e c h) ≤ 2⁻¹ ^ 219 ∧
    gives bits M C e c h _ = loop (gives bits M₁ C e c h _) (pure (default : Drawn ρ)) (2 ^ 20)) ∧
  CoversUpTo (1 + 0.274 / 2 ^ 72) (2⁻¹ ^ 272) (coded bits ρ ⊤ M).heavy ∧ Serving bits ρ M
/-- **Control.** No program on fair bits gives a value the mass `1/3`, and one draw of `coins` does. -/
def NoThird : Prop := (∀ M v x, (fixed (fun _ => num 0) (run bits M v)).map Prod.fst x ≠ 3⁻¹) ∧
  (fixed (fun _ => num 0) (run coins (.draw 0) (.pair (num 0) (num 2)))).map Prod.fst (num 0) = 3⁻¹
/-- **Control, at 20 of 20.** The program that always fails takes one step and is not near the written round. -/
def FailsOnBits : Prop := TakesOnBits rows[11] (Option (Drawn rows[11])) (.num 0) 1 0 ∧
  ¬ ∀ (C : Finset (Party rows[11])) h e c, 1 ≤ h → h ≤ rows[11].m → h + #C = rows[11].T → Fit c →
    statDist (gives bits (.num 0) C e c h _) (oneRound C e c h) ≤ 2⁻¹ ^ 219

end Glaze.Game.Line
