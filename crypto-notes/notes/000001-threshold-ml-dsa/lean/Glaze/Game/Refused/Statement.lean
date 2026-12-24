import Glaze.Game.Statement.Closed
import Common.Threshold.Refused.Statement
/-! # Glaze: the bounds when a refused command to reshare counts for nothing

Glaze has no resharing, and each party refuses a command to move the key. The common game logs such a command, and at level
0 one command to one honest party makes the key count as lost. Here the win is read on the log without these commands
(Common/Threshold/Refused). The bounds are those of the claims on the game as it stands, for the adversary behind the sieve,
which answers these commands itself. For each message the sieve evaluates the caps on attempts, answered blocks and pools
on its log. The games on the engine, with seeds, with samplers and with calls in superposition are not restated here.

The forecast is always true, so it costs nothing. Nothing is left of the loss by commands: by Plain, at the end of each
play a key is protected exactly if it was born and the model bears the corrupt parties of its committee.

As written the sieve reads its log at each message, about M ^ 2 / 2 entries for M messages. Counters and a table of runs make
this one look-up,
and the reductions below run the same test on a log of their own. It keeps each count of moves (Refused.counts).
Refused/Layers restates the bounds for the pool, the argument and key secrecy, and Refused/All the game on real messages with seeds
and samplers. The other claims on model, model₂ and model₃ (the ends at lattice problems, the bounds in print) follow
from Meets and Refused.exact in the same way where they read Model.adv, and are not restated. Games under a shifted key,
which have hosts of their own, are not covered. The forms with cells of 11 bits and at ML-DSA-87 have
schemes and folders Refused of their own. The form with the argument at 228 bits has a scheme of its own, which is not covered here.
Quantum/Refused has the bounds over ideal coins against calls in superposition, at both sizes of the argument.
No other bound of the folder is restated here. -/
noncomputable section
namespace Glaze.Game.Refused
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine
variable {Γ : Setting} (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr : ℕ)

/-- The stricter chance of a forgery over the ideal check of scores. -/
def strict (A : Adversary (scheme Γ) (Forgery (types Γ))) : ℝ := let M := model Γ n.Qa n.Qs
  M.adv (world Γ).env C ((M.unapproved 0).heeded .refused) A
/-- The adversary behind the sieve. -/
def sieved {α : Type} (A : Adversary (scheme Γ) α) : Adversary (scheme Γ) α :=
  ((model Γ n.Qa n.Qs).sieve { no := .refused } C).run A
/-- The stricter chance of a forgery over ideal coins, where the parties run the pool and the argument. -/
def strict₃ (A : Adversary (scheme₃ Γ) (Forgery (types Γ))) : ℝ := let M := model₃ Γ n.Qa n.Qs Qr
  M.adv (world₃ Γ).env C ((M.unapproved 0).heeded (.inner .refused, none)) A
def sieved₃ {α : Type} (A : Adversary (scheme₃ Γ) α) : Adversary (scheme₃ Γ) α :=
  ((model₃ Γ n.Qa n.Qs Qr).sieve { no := (.inner .refused, none) } C).run A

/-- **The condition holds** over the check, over the board and over ideal coins: the parties refuse each command to reshare
and keep their states, and the caps do not read such commands. -/
def Meets : Prop := ∀ (Γ : Setting) C Qa Qs Qr,
  ((scheme Γ).NeverReshares .refused ∧ (model Γ Qa Qs).Foretold { no := .refused } C) ∧
  ((scheme₂ Γ).NeverReshares (.inner .refused) ∧ (model₂ Γ Qa Qs Qr).Foretold { no := .inner .refused } C) ∧
  (scheme₃ Γ).NeverReshares (.inner .refused, none) ∧ (model₃ Γ Qa Qs Qr).Foretold { no := (.inner .refused, none) } C
/-- **The bound of ToKeyOnly.** -/
def ToKeyOnly : Prop := Each fun Γ n C U j A =>
  strict C n A ≤ n.bound Γ.ρ.m (keyOnly (shownDeal U) (forger n C U j (sieved C n A))) ∧ Counted n (sieved C n A)
/-- **The bound of Unforgeable in Statement/Whole**, with the calls of its forger. -/
def Unforgeable : Prop := ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) (n : Numbers) Qr (U : PieceSet Γ.ρ) j A,
  Γ.Specified n → C ⊆ U.1 → Counted₃ n A →
  let n' := n.extracted; let Q : ℝ := n'.realized.calls
  let B := forger n'.realized C U j (realize C n.Qa n.Qs Qr (extracting C n.Qa n.Qs Qr (sieved₃ C n Qr A)))
  strict₃ C n Qr A ≤ proofLoss n Γ.ρ.N + poolLoss n' Qr Γ.ρ.N + 7.2 * n.Qa / 2 ^ 165 + 2⁻¹ ^ 215 + 3 * Q ^ 2 / 2 ^ 513 + 29 * Q / 2 ^ 256 +
    2 ^ (0.47 : ℝ) * n.R * max (2⁻¹ ^ 192) (hardness U B + n.Qa * n.spill + (Q + 2 ^ 102) ^ 2 / 2 ^ 513) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n'.realized.calls + (64 * (n.L + 1) + 2) * n.Qa)
/-- **The bound of Closed**, for the named dealer and the written sampler. -/
def Closed : Prop := AtCounts fun Γ n => ∀ (C : Finset (Party Γ.ρ)) Qr (U : PieceSet Γ.ρ) j A, C ⊆ U.1 → Counted₃ n A →
  strict₃ C n Qr A ≤ n.inPrint Qr (hardness U (solver C n Qr U j (sieved₃ C n Qr A))) ∧
  ∀ o k, Law.Calls (fun _ => true) (solver C n Qr U j (sieved₃ C n Qr A) o k) (n.total + 2 ^ 22 * n.Qa)
end Glaze.Game.Refused
