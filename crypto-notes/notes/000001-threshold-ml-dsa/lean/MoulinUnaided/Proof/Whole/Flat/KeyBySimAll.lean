import MoulinUnaided.Proof.Whole.Flat.KeyByBookStart
import MoulinUnaided.Proof.Whole.Flat.KeyByPadEnter
import MoulinUnaided.Proof.Whole.Flat.KeyBySim
import MoulinUnaided.Proof.Whole.Flat.KeyByUpEnter
import MoulinUnaided.Proof.Whole.Flat.KeyByUpTurn
import MoulinUnaided.Proof.Whole.Flat.WorldReply
namespace MoulinUnaided.Whole.Lines.KeyPairs
open MoulinUnaided.Whole.Marking.Spot.Pairs
open MoulinUnaided.Engine.Shared.Sides (wider starts replies audits gates)
theorem splits : Splits := splits_of (simStart starts) (simReply wider replies audits) (simGate (enters upEnter) aims_hold wider gates)
  (simAudit aims_hold audits) (simBase (nets upNet) (relays upRelay) (turns upTurn) looks)
end MoulinUnaided.Whole.Lines.KeyPairs
