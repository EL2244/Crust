import Refine.MoulinHelpedSealed.ChosenMoves.Unhit.Approved.Statement
import Refine.MoulinHelpedSealed.ChosenMoves.Unhit.Witness
/-! # A run on three approvals, and a start with none

The run of `ChosenMoves/WitnessRun`, with its limits, after one approval at each machine. It has no move and no corrupt party, and the claim does not count its approvals (three in the proof). -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves.Unhit.Approved
open Classical Finset Common Common.Threshold MoulinHelped Shared.Games Moulin.Proof
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing (Yields)
open Refine.Helped (Tables part)
open Moulin.Proof.Box (Ora)
/-- An attacker within all premises makes a key at 2 of 3 and gets a valid signature on an approved message. On another message the same signature wins, since H is constant. -/
def Signs : Prop := System.Platform.numBits = 64 →
  ∃ (G : Setup) (X : Tables) (p : Prog (Ask G) Ask.Reply Unit) (key : KeyInfo) (msg : Bytes) (rid : Dig) (σ : Sig) (seed hedge : Party G → Dig),
  Fair (fun _ => p) (2 ^ 59 - 3) 3 ∧ Law.Calls Ask.isOra p 0 ∧ Suits G X.K ∧ (∀ T : Site, T.Codes G) ∧ Fits G (2 ^ 128 + 5 * (2 ^ 59 - 3)) ((2 ^ 59 - 3) + G.n) ∧
  G.members key.committee = univ ∧ G.n = 3 ∧ G.threshold key.committee = 2 ∧ G.corrupt = ∅ ∧
  ∃ e ∈ (lawWith (fun x w => .pure (move X x w)) p ((⟨⟨([], ()), []⟩, seed, hedge, fun _ => {}, false⟩ : World X.K G), [])).support,
    e.2.1.broke = false ∧ Stored e.2.1.log key ∧ Excused e.2.1.log key msg ∧ Yields X.ora e.2.1.log (.batch univ key ⟨4, 0, 0, {1, 2}⟩) key msg rid σ ∧
    fixed X.ora (do KeyOnly.accepts hash 55 (key.pk (← call (Ora.a key.rho))) msg σ) = .pure True ∧
    ∃ msg', fixed (table X) (forgedPlain (key, msg', σ) e.2.1.read) = .pure True
/-- Control: a start of a key run with no approval gets no answer and changes nothing. One approval serves one start that the machine takes, and outlasts one that it refuses. No forgery without the test is shown. -/
def Refuses : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (X : Tables) (w : World K G) i run p task period u joins old new l, part task 1 ∈ [[1], [3]] → (i, task) ∉ l →
  let x : Ask G := .inl (.step i run (.inr (.open p task period u joins old new)))
  let r := move X x (move X (.inr (i, task)) (w, l)).2
  move X x (w, l) = (none, w, l) ∧ r.2.2 = if r.1.any greeted then l else (i, task) :: l
end Refine.MoulinHelpedSealed.ChosenMoves.Unhit.Approved
