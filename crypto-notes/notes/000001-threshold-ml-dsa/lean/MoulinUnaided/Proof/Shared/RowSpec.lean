import MoulinUnaided.Proof.Shared.RowValues
import MoulinUnaided.Whole.Parts.Rules
noncomputable section
namespace MoulinUnaided.Whole.Parts
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Move Code)
open MoulinUnaided.Engine.Shared (simulator solving)
open MoulinUnaided.Whole.Pairwise (Slot)
open MoulinUnaided.Whole.DigestLayer (In Hashed sight atop)
open MoulinUnaided.Whole.Relaxed (keeping)
open MoulinUnaided.Whole.SeedLayer (pulled)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.CrsLayer (Supply Values Unset Strings Points Sparse marks text naming)
open Common (Layer Nothing onBelow)
open Common.Hop (Solver)
open Moulin.Proof.Box (X)
variable {G : Setup} {α : Type} (k : Kit G)
abbrev hubs (G : Setup) (D : Finset (Fin 256)) : (Relaxed.coordinator (Keyed G D)).Q → Bool := Sum.elim (Ask.isOra ·.1) fun _ => false

variable {k} in
def points (s : (toCoins (α := α) k).σ) : CrsLayer.Points (eng G) := ((s.2.2.1, s.2.1.notes.sent.length), s.2.2.2.1, s.2.1.moments.length)
end MoulinUnaided.Whole.Parts
