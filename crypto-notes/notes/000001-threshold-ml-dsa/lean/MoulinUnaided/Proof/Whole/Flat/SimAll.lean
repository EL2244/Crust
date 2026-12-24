import MoulinUnaided.Proof.Whole.Flat.BookStart
import MoulinUnaided.Proof.Whole.Flat.PadEnter
import MoulinUnaided.Proof.Whole.Flat.SimBase
import MoulinUnaided.Proof.Whole.Flat.SimGate
import MoulinUnaided.Proof.Whole.Flat.SimTop
import MoulinUnaided.Proof.Whole.Flat.Two
import MoulinUnaided.Proof.Whole.Flat.UpEnter
import MoulinUnaided.Proof.Whole.Flat.UpTurn
import MoulinUnaided.Proof.Whole.Flat.WorldReply
namespace MoulinUnaided.Whole.Lines
open MoulinUnaided.Whole.Marking.Spot
open MoulinUnaided.Engine.Shared.Sides (wider starts replies audits gates)
theorem splits : Splits := splits_of two (simStart starts) (simReply wider replies audits) (simGate (enters upEnter) aims_hold wider gates)
  (simAudit aims_hold audits) (simBase (nets upNet) (relays upRelay) (turns upTurn) looks)
end MoulinUnaided.Whole.Lines
