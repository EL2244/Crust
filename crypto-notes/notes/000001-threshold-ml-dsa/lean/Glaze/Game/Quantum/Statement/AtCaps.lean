import Glaze.Game.Quantum.Statement.Sessions
import Quantum.Lift.Statement.Prf

/-! # Glaze over the ideal check: the bound in one line, and a forger with keyed tables

Three readings of `Statement/Sessions`, with the same limits and costs. The counts are `2¹²⁸` queries in `2⁶⁴` layers, `2⁹⁶` classical calls, `2⁸⁰` steps, `2⁷²` attempts,
`2⁶⁴` answers and a loop of 57,000 to `2¹⁶` rounds. The advantage `x` at the end, the mean number `R` of deals and the remainder `spill` of the sampler are free, and the line has
content only if `R (x + Qa spill) < 0.72`. So it is no level of security. Each adversary pays the floor `2⁻⁵⁷`, and `AllJoined` reads smaller counts. -/
noncomputable section
namespace Glaze.Game.Quantum
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function JointTest _root_.Quantum

/-- A claim at the caps, where `Bounded x` says that the root of the chance of a forgery by Born's rule is within the line at the advantage `x`. -/
def AtTheCaps (claim : ∀ (Γ : Setting) (_ : Numbers) (_ : Finset (Party Γ.ρ)) (_ : PieceSet Γ.ρ) (_ : Party Γ.ρ) (_ : Forger Γ) (_q _d _h : ℕ) (_Bounded : ℝ → Prop), Prop) : Prop :=
  ∀ Γ n C U j 𝒜 q d h (M : Mixture (world Γ).env fun _ => true), Γ.Fits n → n.AtCaps → C ⊆ U.1 → Counts n 𝒜 q d h → q ≤ 2 ^ 128 → d ≤ 2 ^ 64 → h ≤ 2 ^ 96 →
    n.qM ≤ 2 ^ 80 → claim Γ n C U j 𝒜 q d h fun x => √(byBorn M (𝒜.inside (gameCode n C)) ()) ≤
      √(1 / 2 ^ 90 + 2 ^ (0.47 : ℝ) * n.R * (x + n.Qa * n.spill + 1 / 2 ^ 181)) + √(1 / 2 ^ 57)
/-- **The joined bound in numbers**, at the named circuits. They hold four private random oracles, their advantages are read on shadows, and `AllJoined` has their counts. -/
def JoinedAtCaps : Prop := AtTheCaps fun _ n C U j 𝒜 _ _ _ Bounded => Bounded (keyOnlyAt n C U j 𝒜) ∧ Bounded (hardnessAt n C U j 𝒜)
/-- The key-only game around a forger with private oracles. -/
def keyGame {K Z : Type} {W : Z → Type} (deal : PMF (K × Pair)) (B : K × Public → Prog (Bytes ⊕ Z) (Two (fun _ => Out) W) (Bytes × Sig)) :
    Prog (Bytes ⊕ Z) (Two (fun _ => Out) W) Prop :=
  .draw (Common.unif (Rho × Mat)) fun a => .draw deal fun d => (B (d.1, a, image a.2 d.2)).bind fun r =>
    (accepts call 55 (.of a (image a.2 d.2)) r.1 r.2).via fun x => call (R := Two (fun _ => Out) W) (.inl x)
/-- **A forger with keyed tables in place of its private oracles.** The exchange costs one signed term `g`, the advantage of the key-only game around the circuit against the
family. Counts do not bound it, and the family is an assumption beside `H` with the limits that `Quantum/Lift/Statement/Prf` names. The keyed forger makes at most one call of `H`
in a slot, and the circuit in the distinguisher keeps the slots and layers too. No clause counts the lattice solvers around the keyed forger. -/
def KeyedForger : Prop := AtTheCaps fun _ n C U j 𝒜 q d h Bounded => let L := solver n C U j .pure JointTest.Quantum.lastPair; ∀ F : Family L.V,
  let B := (𝒜.through L).keyed F.key F.value; let g := F.gap World.rom.env L.ν (keyGame (shownDeal U) (𝒜.through L).shadow)
  keyOnlyAt n C U j 𝒜 = keyOnly (shownDeal U) (curry B.shadow) + g ∧ Bounded (hardness U (curry B.shadow) + g) ∧
  B.Meets (fun _ => false) (Law.Plain (fun _ => true) · 1) q d 0 ∧ KeepsSlots n C U j 𝒜 q d h .pure JointTest.Quantum.lastPair 0
/-- **The cross term with its factor**, if the advantage is `2⁻³³`. This figure is the estimate of one generic search in the usual model (`Sizes`), so it is a floor for `x` and no ceiling.
It stands under the root with the factor `2^0.47 R`. The cross term is then at most `2⁻¹¹` of that term. It is at most `2⁻⁴³` for `R ≤ 2.8`, which covers the rates of
`Glaze/Game/Statement/KeyRate`, and it passes `2⁻⁴⁴` for seven hidden parties. For one hidden party and with no factor it is at most `2⁻⁴⁶`. -/
def Crossed : Prop := ∀ (n : Numbers) (h : ℕ), let x (q d m : ℕ) := rootTerm n (sharp q d h) m; let b (R : ℝ) := 2 ^ (0.47 : ℝ) * R / 2 ^ 33
  (∀ q ≤ 2 ^ 128, ∀ d ≤ 2 ^ 64, ∀ m ≤ 7, (∀ R ≥ (1 : ℝ), 2 * x q d m * √(b R) ≤ b R / 2 ^ 11) ∧ ∀ R ≤ (2.8 : ℝ), 2 * x q d m * √(b R) ≤ 1 / 2 ^ 43) ∧
  (∀ R ≥ (1 : ℝ), 1 / 2 ^ 44 < 2 * x (2 ^ 128) (2 ^ 64) 7 * √(b R)) ∧ 2 * x (2 ^ 128) (2 ^ 64) 1 * √(1 / 2 ^ 33) ≤ 1 / 2 ^ 46

end Glaze.Game.Quantum
