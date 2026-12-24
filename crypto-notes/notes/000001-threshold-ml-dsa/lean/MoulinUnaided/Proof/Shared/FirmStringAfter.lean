import Moulin.Proof.Majority.Roster.FirmAfter
import MoulinUnaided.Whole.Protocol
open Shared.Gauss MoulinUnaided.Whole.PadLayer MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Parts.Firm
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.BaseView (Side)
open MoulinUnaided.Whole.SeedLayer (Taking)
open Moulin.Proof.FirmUp (Book)
open Moulin.Proof.Box (X)
variable {G : Setup} {α : Type}

def booked (pads : Bool) (last : α → Box.State G → Book → Moulin.Proof.Box.X Bool) : Taking (ProtocolLayer.face G) α := let K := Moulin.Proof.Taken.Firm.booked pads last
  ⟨K.σ, K.Z, K.V, K.ν, K.init, K.answer, fun v e => K.enter v { e with t := e.t.back }, K.last⟩
def side (pk : Shared.Gauss.Key → Vec 6 Fq → Bytes) :
    BaseView.Side (ProtocolLayer.face G) (Item G) Long (Vec 5 Fq) Long (CheckKeys.Post G × Book) := let S := ProtocolLayer.side (G := G) pk
  { S with
    refinal := fun P π z => let y := S.refinal P π z.1; (y.1, y.2, z.2)
    pads := fun z => S.pads z.1
    repad := fun g L j π z => let y := S.repad g L j π z.1; (y.1, y.2, z.2) }
abbrev listed (D : Finset (Fin 256)) (last : α → Box.State G → Book → Moulin.Proof.Box.X Bool) (pk : Shared.Gauss.Key → Vec 6 Fq → Bytes) :=
  ProtocolView.stack D (booked true last) (side pk)
end MoulinUnaided.Whole.Parts.Firm
