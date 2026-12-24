import MoulinUnaided.Proof.Whole.Channels.LateMark
import MoulinUnaided.Whole.Protocol
open Moulin.Proof.Mark MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Parts.Mark
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join MoulinUnaided.Whole.Parts MoulinUnaided.Whole.Draws
open Moulin.Engine (Top Move World Piece)
open MoulinUnaided.Whole.LatticeCommit (ComKeys)
open MoulinUnaided.Engine.Shared (answer real noStr)
open MoulinUnaided.Whole.CrsLayer (upper oracles pledges layered Cell2 Written Supply)
open MoulinUnaided.Whole.SeedLayer (lower)
open MoulinUnaided.Whole.DigestLayer (sight)
open Moulin.Proof.Mark (under plain coined enter outside Dithers)
open Common (Layer Game Nothing)
open Common.Hop (raise)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α ι : Type}

variable (last : α → State G → X Bool)
abbrev Face (G : Setup) := lower (ProtocolLayer.face G) (ComKeys (eng G)) Unit
def around (c : Option ι) (c' : Party G → Option ι) : (x : Moulin.Engine.Top (Face G)) → (bound true last).σ →
    Draws.Keyed ι Unit Ora.Ans (x.Reply (Face G) × (bound true last).σ)
  | .base x, z => Moulin.Proof.Mark.plain ((bound true last).answer x z)
  | .draw exact l, z => (·, z) <$> Moulin.Proof.Mark.under c (l.pmf exact)
  | .enter v e, z => let e : Entered G := { e with t := e.t.back }; do
    let r ← Moulin.Proof.Mark.enter c' v.1 e z.2.2.2.w.1
    (fun r => (r.1, if r.1.isSome then z.1 ++ [(e.t.old, CheckKeys.only e.t.old v.2)] else z.1, z.2.1, z.2.2.1, r.2)) <$>
      Moulin.Proof.Mark.plain (z.2.2.2.final true e.t (r.1.map fun f j => (f j).map (PadLayer.unpadded e z.2.2.2.w.1 j), r.2, z.2.2.2.w.2))

end MoulinUnaided.Whole.Parts.Mark
