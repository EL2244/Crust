import Glaze.ReadsOn.Statement
import Glaze.Game.Quantum.At228.Quantum.Statement.Whole
import Fips204.ReadsOn.Parts.Statement
/-! # Glaze where SampleInBall reads on, for quantum adversaries

The bounds over ideal coins hold for each game that runs as the model's up to a short answer of H (`Fips204/ReadsOn`), with the argument at 192 bits and at 228. -/
noncomputable section
namespace Glaze.Game.ReadsOn.Quantum
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Game.Quantum _root_.ReadsOn

/-- The game of `advantage₃` in three parts. -/
def parts (Γ : Setting) (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr : ℕ) := let M := model₃ Γ n.Qa n.Qs Qr
  Parts.threshold (Parts.both (fun _ : Bytes => Common.unif Out) (others Γ)) M C (M.unapproved 0)
/-- This game has the model's chance. The step holds for classical and quantum adversaries with M moves. A move makes at most 128 calls of H for each of the K attempts of a block, and 4 more. -/
def Step : Prop := ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) n Qr A (v : Gains) (M : ℕ), v.Bounds Move.isOracle A → Sends Move.isOracle A M →
  (parts Γ C n Qr).chance A = advantage₃ C n Qr A ∧ WithinGames (parts Γ C n Qr) (Parts.left alone (others Γ)) Move.isOracle A
    (advantage₃ C n Qr A + max 0 (v.search 1 ((128 * Γ.ρ.K + 4) * (M + 2)) (1 / 2 ^ 425)))
/-- The bounds of `Quantum.Unforgeable`. -/
def Unforgeable : Prop := Stacked fun Γ n Qr C U j _ _ ν 𝒜 q d h M => let B := wholeForger n Qr C U j ν 𝒜 M
  let within (x : ℝ) := WithinGames (parts Γ C n Qr) (Parts.left alone (others Γ)) Move.isOracle (𝒜.plays ν)
    (wholeBound n Qr q d h M Γ.ρ.N Γ.ρ.m x + (Gains.quantum q d h).search 1 ((128 * Γ.ρ.K + 4) * (M + 2)) (1 / 2 ^ 425))
  within (keyOnly (shownDeal U) B) ∧ within (hardness U B)
end Glaze.Game.ReadsOn.Quantum

namespace Glaze.Game.At228.ReadsOn
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest At228.Quantum _root_.ReadsOn

/-- The oracles beside H. -/
abbrev others (Γ : Setting) : (z : (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) → PMF (Typed₃ Γ z) | .inl (.inl z) => z.law | .inl (.inr z) => z.law | .inr z => z.law
/-- The game of `advantage₃` in three parts. -/
def parts (Γ : Setting) (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr : ℕ) := let M := model₃ Γ n.Qa n.Qs Qr
  Parts.threshold (Parts.both (fun _ : Bytes => Common.unif Out) (others Γ)) M C (M.unapproved 0)
/-- This game has the model's chance. The step holds for classical and quantum adversaries with M moves. A move makes at most 128 calls of H for each of the K attempts of a block, and 4 more. -/
def Step : Prop := ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) n Qr A (v : Gains) (M : ℕ), v.Bounds Move.isOracle A → Sends Move.isOracle A M →
  (parts Γ C n Qr).chance A = advantage₃ C n Qr A ∧ WithinGames (parts Γ C n Qr) (Parts.left alone (others Γ)) Move.isOracle A
    (advantage₃ C n Qr A + max 0 (v.search 1 ((128 * Γ.ρ.K + 4) * (M + 2)) (1 / 2 ^ 425)))
/-- The bounds of `At228.Quantum.Unforgeable`. -/
def Unforgeable : Prop := Stacked fun Γ n Qr C U j _ _ ν 𝒜 q d h M => let B := wholeForger n Qr C U j ν 𝒜 M
  let within (x : ℝ) := WithinGames (parts Γ C n Qr) (Parts.left alone (others Γ)) Move.isOracle (𝒜.plays ν)
    (wholeBound n Qr q d h M Γ.ρ.N Γ.ρ.m x + (Gains.quantum q d h).search 1 ((128 * Γ.ρ.K + 4) * (M + 2)) (1 / 2 ^ 425))
  within (keyOnly (shownDeal U) B) ∧ within (hardness U B)
end Glaze.Game.At228.ReadsOn
