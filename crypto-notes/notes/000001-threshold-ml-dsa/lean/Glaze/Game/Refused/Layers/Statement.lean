import Glaze.Game.Statement.Extract
import Glaze.Game.Statement.Forging
import Common.Threshold.Refused.Statement.Deaf
/-! # Glaze: the pool, the argument and key secrecy, when commands to reshare count for nothing

Glaze has no resharing, and each party refuses a command to move the key. The common game logs such a command, and one
command to one honest party makes the key count as lost, at level 0 and for key secrecy. Here the win is read on the log in which each such
command names a void committee (Common/Threshold/Refused/Statement/Deaf). The bounds are those of the claims on the game as
it stands, for the adversary behind the swap, which writes the void committee into these commands, passes all moves on,
keeps no state and keeps the counts. Nothing is left of the loss by commands: by SwapPlain, a key is protected exactly if it
was born and the model bears the corrupt parties of its committee. Such a command still uses its run and counts as a move.

Only the claims below are restated, with the limits of the claims that they restate. The ends at lattice problems follow in
the same way and are not restated. SwapPlain says that the forgery wins are stricter. No claim here says so for key secrecy. Refused/Statement
uses the sieve for other claims, and no claim says that the two stricter wins agree. -/
noncomputable section
namespace Glaze.Game.Refused.Layers
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest

/-- **The condition holds** over the check, over the board and over ideal coins: neither the steps nor the caps read the old
committee of a command to reshare. No committee bears T corrupt parties, which is the premise of SwapPlain. -/
def Meets : Prop := ∀ (Γ : Setting) Qa Qs Qr, ((model Γ Qa Qs).Deaf ∧ (model₂ Γ Qa Qs Qr).Deaf ∧ (model₃ Γ Qa Qs Qr).Deaf) ∧
  (∀ c B, (model Γ Qa Qs).tolerates c B → B.card < c.T) ∧ (∀ c B, (model₂ Γ Qa Qs Qr).tolerates c B → B.card < c.T) ∧
  ∀ c B, (model₃ Γ Qa Qs Qr).tolerates c B → B.card < c.T
/-- **The bound of PoolToKeyOnly.** -/
def PoolToKeyOnly : Prop := ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) (n : Numbers) Qr (U : PieceSet Γ.ρ) j A,
  Γ.Fits n → C ⊆ U.1 → Counted₂ n A → let M := model₂ Γ n.Qa n.Qs Qr; let A' := (scheme₂ Γ).swap.run A
  M.adv (world₂ Γ).env C (M.unapproved 0).voided A ≤ poolLoss n Qr Γ.ρ.N +
    n.realized.bound Γ.ρ.m (keyOnly (shownDeal U) (forger n.realized C U j (realize C n.Qa n.Qs Qr A'))) ∧ Counted₂ n A'
/-- **The bound of WholeToKeyOnly.** -/
def WholeToKeyOnly : Prop := ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) (n : Numbers) Qr (U : PieceSet Γ.ρ) j A,
  Γ.Fits n → Γ.R.Tame → C ⊆ U.1 → Counted₃ n A → let M := model₃ Γ n.Qa n.Qs Qr; let A' := (scheme₃ Γ).swap.run A
  let n' := n.extracted
  M.adv (world₃ Γ).env C (M.unapproved 0).voided A ≤ proofLoss n Γ.ρ.N + poolLoss n' Qr Γ.ρ.N + n'.realized.bound Γ.ρ.m
    (keyOnly (shownDeal U) (forger n'.realized C U j (realize C n.Qa n.Qs Qr (extracting C n.Qa n.Qs Qr A')))) ∧ Counted₃ n A'
open Untested in
/-- **The bound of KeySecret.** -/
def KeySecret : Prop := ∀ (Γ : Setting) n C U j (A : Finder (scheme Γ)) M', Γ.Fits n → C ⊆ U.1 → Counted n (signing A M') →
  let M := model Γ n.Qa n.Qs; let A' := (scheme Γ).swap.run A
  M.adv (world Γ).env C (M.recovered fun g _ s =>
      (∃ d : Deal Γ.ρ, (∀ l, (g.state l).2.2.key = d.heldBy l) ∧ s = d.secret.1) ∧ Unasked g.log M').voided A ≤
    n.bound Γ.ρ.m (keyOnly (shownDeal U) (forger n C U j (signing A' M'))) + n.R / 2 ^ 700 ∧ Counted n (signing A' M')
end Glaze.Game.Refused.Layers
