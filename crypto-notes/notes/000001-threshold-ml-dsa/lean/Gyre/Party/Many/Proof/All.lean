import Gyre.Party.Many.Proof.Top
import Gyre.Party.Many.Proof.Start
import Gyre.Party.Many.Proof.Win
import Gyre.Party.Many.Proof.Links
import Gyre.Party.Many.Proof.Count
import Gyre.Party.Many.Proof.OuterJoin
import Gyre.Party.Many.Proof.OuterReceive
import Gyre.Party.Many.Proof.DeliverAll
import Gyre.Party.Many.Proof.DeliverTop
import Gyre.Party.Many.Proof.DeliverStep
import Gyre.Party.Many.Proof.DeliverStart
import Gyre.Party.Many.Proof.DeliverTest
import Gyre.Party.Many.Proof.DeliverEnter
import Gyre.Party.Many.Proof.DeliverFactsProof
import Gyre.Party.Many.Proof.DeliverRunA
/-! # The translator from its moves -/
namespace Gyre.Party.Many
open Gyre.Engine (Setup)

theorem det [Width] : Det := det_of deals (Test.tests_of (enters facts)) (Test.answered_of (enters facts)) (answers facts)
  (runs facts (enters facts)) attests steps
theorem moves [Width] (p : Setup) (κ K H E Ends dec mv) (c : Coded wd p) (sz : Sizes κ) (gd : Decoder.Good dec) :
    MoveMarks (p := p) κ K H E Ends dec mv := by
  cases mv with
  | hash => refine MoveMirrors.marks ?_; apply moves_hash <;> assumption
  | link => refine MoveMirrors.marks ?_; apply moves_link <;> assumption
  | join => refine MoveMirrors.marks ?_; apply moves_join <;> assumption
  | deliver => exact MoveMirrors.marks (delivers_of det c sz)
  | approve => refine MoveMirrors.marks ?_; apply moves_approve <;> assumption
  | endorse => refine MoveMirrors.marks ?_; apply moves_endorse <;> assumption
  | receive => apply moves_receive <;> assumption
  | erase => refine MoveMirrors.marks ?_; apply moves_erase <;> assumption
theorem translates (wide : Bool) : Translates wide :=
  letI : Width := ⟨wide⟩; translates_of tables (couples_of moves starts wins) links (counts wide)
end Gyre.Party.Many
