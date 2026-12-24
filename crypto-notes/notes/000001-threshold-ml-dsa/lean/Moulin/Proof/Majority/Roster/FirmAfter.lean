import Moulin.Proof.Majority.Link.FirmSpec
import Moulin.Proof.Majority.Roster.LoneFull
import Moulin.Proof.Majority.Roster.LoneFullSide
open Shared.Gauss Moulin.Engine MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.CheckLayer MoulinUnaided.Whole.PadLayer
noncomputable section
namespace Moulin.Proof.Taken.Firm
open Classical Finset Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (draws)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Trap)
open Moulin.Engine.Maj (Rules)
open MoulinUnaided.Whole.SeedLayer (Taking)
open Moulin.Engine.Maj.Full (Side)
open Moulin.Proof.FirmUp (Book Plea lastU)
open Moulin.Proof.Real.Firm (adds)
open _root_.Common (Layer Nothing)
open Moulin.Proof.Box (X)
variable {G : MoulinUnaided.Box.Setup} {α ι Y : Type}

def booked (pads : Bool) (last : α → MoulinUnaided.Box.State G → Book → Box.X Bool) : Taking (MoulinUnaided.Whole.CheckLayer.face G) α :=
  let K := MoulinUnaided.Whole.CheckKeys.bound pads fun (_ : α) (_ : MoulinUnaided.Box.State G) => pure false
  ⟨Post G × Book, K.Z, K.V, K.ν, (fun y => (y.1, y.2, [])) <$> K.init,
    fun x z => (fun r => (r.1, r.2, adds x.1 z.1.2.2.2.w.1 z.2)) <$> K.answer x z.1,
    fun v e z => (fun r => (r.1, r.2, z.2)) <$> K.enter v e z.1, fun b z => last b z.1.2.2.2.w.1 z.2⟩
def side (pk : Shared.Gauss.Key → Vec 6 Fq → Bytes) :
    Maj.Full.Side (MoulinUnaided.Whole.CheckLayer.face G) (Item G) Long (Vec 5 Fq) Long (Post G × Book) := let S := Strung.Lone.Full.side pk
  { S with
    regate := fun P π z => let y := S.regate P π z.1; (y.1, y.2, z.2)
    pads := fun z => S.pads z.1
    repad := fun g L j π z => let y := S.repad g L j π z.1; (y.1, y.2, z.2) }
abbrev stack (D : Finset (Fin 256)) (last : α → MoulinUnaided.Box.State G → Book → Box.X Bool) (ρ : Maj.Rules (eng G)) (pk : Shared.Gauss.Key → Vec 6 Fq → Bytes) :=
  Maj.Full.Strung.Lone.stack D (booked true last) (side pk) ρ
def own (ring : Y → ι → ComKeys (eng G) × Trap (eng G)) (k : M Y) :
    Layer (Y × Unit) (fun x : MoulinUnaided.Join.Ask G × Option ι => MoulinUnaided.Whole.CheckLayer.Reply x.1) Plea Unit Box.Call.Reply Firm.Plea :=
  let L := MoulinUnaided.Whole.CheckKeys.own ring k fun (_ : Plea) _ => pure ⟨none, []⟩
  ⟨L.σ, L.Z, L.V, L.ν, L.first, L.host, fun o z => pure (lastU o z.2.2.2.2.2)⟩
end Moulin.Proof.Taken.Firm
