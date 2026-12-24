import Refine.Freshet.Statement
import Refine.Freshet.Proof.Parts
import Refine.Freshet.Proof.Steer
import Refine.Freshet.Proof.Holding
import Refine.Freshet.Proof.Finalization
import Refine.Freshet.Proof.Progress
import Refine.Freshet.Proof.Finds
import Refine.Freshet.Proof.Prepare.Guards
import Refine.Freshet.Proof.Bridge.Sharing
import Refine.Freshet.Proof.Bridge.Prepared
import Refine.Freshet.Proof.Game.Figures
import Refine.Freshet.Witness.KnownKey
import Refine.Freshet.Witness.Stock
import Refine.Freshet.Witness.View
import Refine.Freshet.Witness.Honest.Played
import Refine.Freshet.Witness.Honest.Real
import Refine.Freshet.Witness.Honest.Groups
import Refine.Freshet.Proof.Bridge.Layout
import Refine.Freshet.Proof.Stored
/-! # The crate freshet: each claim proved -/
namespace Refine.Freshet.Main

theorem refines : Refines := ⟨settings, constants, fun O s => ⟨lists O s, readers s, tables O s, cards O s, decoder s, steers O,
  ⟨labels O, writers, votes O, notarizations O s, gathers O s, assembles O s⟩⟩⟩
theorem prepares : Prepares := open Prepare in fun O => ⟨groups O, fun g =>
  ⟨sizes g, dealings O g, decisions O g, checks O g, judges O g, exposes O g, tabulates O g, vouches O g⟩⟩
theorem stored : StoredRefines := storedRefines
theorem guards : Prepare.Guards := Prepare.guards
theorem guardsMet : Prepare.GuardsMet := Prepare.guardsMet
theorem progress : Progress := ⟨decodes, fun O => ⟨ballotsCast O, sharesClear O, verifies O, finds O, bounded O, fun s =>
  ⟨opens O s, opensTrue O s, namesFalse O s, notarizes O s, paths O s⟩⟩⟩
theorem bridges : Bridges := open Prepare in ⟨draws, hides, fun O =>
  ⟨shares O, passes O, layout O, agrees O, rowsDecode O, ⟨rows O, records O, prepared O⟩⟩⟩
theorem carried : Code.Carried := Code.carried
theorem oneBlock : Code.OneBlock := Code.oneBlock
theorem secure : Code.Secure := Code.secure
theorem secureNotarize : Code.SecureNotarize := Code.secureNotarize
theorem secureAtRows : Code.SecureAtRows := Code.secureAtRows
theorem rowsMet : Code.RowsMet := Code.rowsMet
theorem verifier : Code.Verifier := Code.verifier
theorem fieldExists : FieldExists := Refine.Freshet.fieldExists
theorem callsExist : CallsExist := Refine.Freshet.callsExist
theorem bodiesRun : Joins := joins
theorem stockLive : Code.StockLive := Code.stockLive
theorem stockForgers : Code.StockForgers := Code.stockForgers
theorem judgeTakes : Code.JudgeTakes := Code.judgeTakes
theorem honestView : ∀ [Lock], Code.HonestView := Code.honestView
theorem hostRuns : ∀ [Lock], Code.HostRuns := Code.hostRuns
theorem vouchesAreNeeded : ∀ [Lock], Code.VouchesAreNeeded := Code.vouchesAreNeeded
theorem knownKeyWins : ∀ [Lock], Code.KnownKeyWins := Code.knownKeyWins
theorem honestRun : Prepare.Honest.HonestRun := Prepare.Honest.honestRun
theorem codeRuns : Prepare.Honest.CodeRuns := Prepare.Honest.codeRuns
theorem needsQuorum : Prepare.Honest.NeedsQuorum := Prepare.Honest.needsQuorum
theorem bodiesMeet : Prepare.Honest.BodiesMeet := Prepare.Honest.bodiesMeet
theorem groupsExist : Prepare.Honest.GroupsExist := Prepare.Honest.groupsExist
theorem echoesMet : Prepare.EchoesMet := Prepare.echoesMet

end Refine.Freshet.Main
