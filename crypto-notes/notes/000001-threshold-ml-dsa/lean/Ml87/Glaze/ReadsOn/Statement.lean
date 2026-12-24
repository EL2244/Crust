import Ml87.Glaze.Game.Statement.Closed
import Ml87.Fips204.ReadsOn.Statement
-- A copy of `Glaze.ReadsOn.Statement` at the constants of ML-DSA-87.
/-! # Glaze where SampleInBall reads on

The bound over ideal coins holds for each game that runs as the model's up to a short answer of H (`Ml87/Fips204/ReadsOn`). -/
noncomputable section
namespace Glaze.Game.ReadsOn
open Common hiding Vec
open Common.Threshold OnEngine _root_.ReadsOn
variable {Γ : Setting} (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr : ℕ) (A : Adversary (scheme₃ Γ) (Forgery (types Γ)))

/-- The oracles beside H. -/
abbrev others (Γ : Setting) : (z : (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) → PMF (Typed₃ Γ z) | .inl (.inl z) => z.law | .inl (.inr z) => z.law | .inr z => z.law
/-- The run whose chance is `advantage₃`. -/
def run := let M := model₃ Γ n.Qa n.Qs Qr; M.game C (M.unapproved 0) A
/-- Each run that agrees with it up to a short answer of H is won with chance at most x. -/
def Wins (x : ℝ) : Prop := Within (beside (others Γ)) (run C n Qr A) x
/-- The term for a short answer. A step makes at most 128 calls of H for each of the K attempts of a block, and 3 more. -/
def term (Γ : Setting) (n : Numbers) : ℝ := (n.q + (128 * Γ.ρ.K + 3) * n.qM + 4 : ℕ) / 2 ^ 331
def Step : Prop := ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) n Qr A, Counted₃ n A → Wins C n Qr A (advantage₃ C n Qr A + term Γ n)
/-- The bound of `Glaze.Game.Closed`. -/
def Lead : Prop := AtCounts fun Γ n => ∀ (C : Finset (Party Γ.ρ)) Qr (U : PieceSet Γ.ρ) j A, C ⊆ U.1 → Counted₃ n A →
  Wins C n Qr A (n.inPrint Qr (hardness U (solver C n Qr U j A)) + term Γ n)
/-- The run has the model's chance. -/
def Same : Prop := ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) n Qr A, (World.romWith (others Γ)).Pr (run C n Qr A) = advantage₃ C n Qr A
end Glaze.Game.ReadsOn
