import Ml87.Glaze.Game.Statement.Closed
import Common.Threshold.Refused.Statement.Deaf
/-! # Glaze at ML-DSA-87: the bounds when commands to reshare count for nothing

Glaze has no resharing, and each party refuses a command to move the key. The common game logs such a command, and at level
0 one command to one honest party makes the key count as lost. Here the win is read on the log in which each such command
names a void committee (Common/Threshold/Refused/Statement/Deaf). The bounds are those of the claims on the game as it
stands, for the adversary behind the swap, which writes the void committee into these commands and passes all moves on. The
games on the engine, with seeds and with samplers are not restated here.

The swap keeps no state and reads no rule. Nothing is left of the loss by commands: by SwapPlain, a key is protected
exactly if it was born and the model bears the corrupt parties of its committee.

Refused/Layers restates the bounds for the pool, the argument and key secrecy, and Refused/All the game on real messages with seeds
and samplers. The other claims on model and model₃ (the ends at lattice problems, the bounds in print) follow from Meets in
the same way where they read Model.adv. Games under a shifted key, which have hosts of their own, are not covered.
No other bound of the folder is restated here. The tree at ML-DSA-87 cannot import the proofs of Common/Threshold/Refused, so Refused/Swap proves
the facts of SwapExact and SwapCounts that these claims use, and SwapPlain is cited from the other tree. -/
noncomputable section
namespace Glaze.Game.Refused
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine
variable {Γ : Setting} (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr : ℕ)

/-- The stricter chance of a forgery over the ideal check of scores. -/
def strict (A : Adversary (scheme Γ) (Forgery (types Γ))) : ℝ := let M := model Γ n.Qa n.Qs
  M.adv (world Γ).env C (M.unapproved 0).voided A
/-- The stricter chance of a forgery over ideal coins, where the parties run the pool and the argument. -/
def strict₃ (A : Adversary (scheme₃ Γ) (Forgery (types Γ))) : ℝ := let M := model₃ Γ n.Qa n.Qs Qr
  M.adv (world₃ Γ).env C (M.unapproved 0).voided A

/-- **The condition holds** over the check and over ideal coins: neither the steps nor the caps read the old committee of a
command to reshare. -/
def Meets : Prop := ∀ (Γ : Setting) Qa Qs Qr, (model Γ Qa Qs).Deaf ∧ (model₃ Γ Qa Qs Qr).Deaf
/-- **The bound of ToKeyOnly.** -/
def ToKeyOnly : Prop := Each fun Γ n C U j A =>
  strict C n A ≤ n.bound Γ.ρ.m (keyOnly (shownDeal U) (forger n C U j ((scheme Γ).swap.run A))) ∧ Counted n ((scheme Γ).swap.run A)
/-- **The bound of Unforgeable in Statement/Whole**, with the calls of its forger. -/
def Unforgeable : Prop := ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) (n : Numbers) Qr (U : PieceSet Γ.ρ) j A,
  Γ.Specified n → C ⊆ U.1 → Counted₃ n A →
  let n' := n.extracted; let Q : ℝ := n'.realized.calls
  let B := forger n'.realized C U j (realize C n.Qa n.Qs Qr (extracting C n.Qa n.Qs Qr ((scheme₃ Γ).swap.run A)))
  strict₃ C n Qr A ≤ proofLoss n Γ.ρ.N + poolLoss n' Qr Γ.ρ.N + 9.2 * n.Qa / 2 ^ 169 + 2⁻¹ ^ 285 + 3 * Q ^ 2 / 2 ^ 513 + 46 * Q / 2 ^ 256 +
    2 ^ (0.41 : ℝ) * n.R * max (2⁻¹ ^ 192) (hardness U B + n.Qa * n.spill + (Q + 2 ^ 102) ^ 2 / 2 ^ 513) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n'.realized.calls + (64 * (n.L + 1) + 2) * n.Qa)
/-- **The bound of Closed**, for the named dealer and the written sampler. -/
def Closed : Prop := AtCounts fun Γ n => ∀ (C : Finset (Party Γ.ρ)) Qr (U : PieceSet Γ.ρ) j A, C ⊆ U.1 → Counted₃ n A →
  strict₃ C n Qr A ≤ n.inPrint Qr (hardness U (solver C n Qr U j ((scheme₃ Γ).swap.run A))) ∧
  ∀ o k, Law.Calls (fun _ => true) (solver C n Qr U j ((scheme₃ Γ).swap.run A) o k) (n.total + 2 ^ 22 * n.Qa)
end Glaze.Game.Refused
