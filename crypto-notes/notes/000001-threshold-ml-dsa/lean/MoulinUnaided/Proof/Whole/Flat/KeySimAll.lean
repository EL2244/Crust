import MoulinUnaided.Proof.Whole.Flat.KeyBookStart
import MoulinUnaided.Proof.Whole.Flat.KeyPadEnter
import MoulinUnaided.Proof.Whole.Flat.KeySim
import MoulinUnaided.Proof.Whole.Flat.KeySimBase
import MoulinUnaided.Proof.Whole.Flat.KeySimGate
import MoulinUnaided.Proof.Whole.Flat.KeyUpEnter
import MoulinUnaided.Proof.Whole.Flat.KeyUpTurn
import MoulinUnaided.Proof.Whole.Flat.WorldReply
namespace MoulinUnaided.Whole.Lines.Key
open MoulinUnaided.Whole.Marking.Spot.Kinds
open MoulinUnaided.Engine.Shared.Sides (wider starts replies audits gates)
theorem splits : Splits := splits_of wider (simStart starts) (simReply wider replies audits) (simGate (enters upEnter) aims_hold wider gates)
  (simAudit aims_hold audits) (simBase (nets upNet) (relays upRelay) (turns upTurn) looks)
end MoulinUnaided.Whole.Lines.Key
