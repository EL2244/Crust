import MoulinUnaided.Whole.Parts.Layouts
import MoulinUnaided.Whole.Protocol
/-! # The game with real channels
This module defines the game of the threshold protocol with real pairwise
keys, its rules, its kit and the term `hides`. The pairwise keys come from
the encapsulation scheme and the PRF. Real nonces and digests come from
the hash. The module also names the games and interfaces of the chain of
layers that replaces the pairwise keys, the digests and the tosses by
ideal ones. -/
open MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.PadLayer MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Parts
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Act Move Rules)
open MoulinUnaided.Engine.Shared (simulator)
open MoulinUnaided.Whole.Pairwise (Hosts Kem Label Slot Vault Notes keyed hosts inside prf)
open MoulinUnaided.Whole.DigestLayer (Codes Read Book Splits sight)
open MoulinUnaided.Whole.Relaxed (keeping)
open MoulinUnaided.Whole.SeedLayer (lower pulled)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.CrsLayer (swapping entire naming)
open Common (Layer Game Gains Nothing Sends)
open Moulin.Proof.Box (X)
open MoulinUnaided.Whole.Parts.Layouts (relay)
variable {G : Setup} {α ι L : Type}

/-- The rules of the engine under the cap `nb` on runs. They take the rules of the whole protocol in the numbered layout,
in which tasks carry a second number. -/
def rules (G : Setup) (nb : ℕ) : Rules (eng G) := (Layouts.rules G nb).numbered
structure Kit (G : Setup) where
  (nb : ℕ) (N : Hosts (eng G)) (D : Finset (Fin 256)) (K : Kem) (A : Codes (eng G) (Item G) PadLayer.Long (Vec 5 Fq) PadLayer.Long)
  (f : Pairwise.Block → (y : Label × Bytes) → Read (Pad := PadLayer.Long) (Share := Vec 5 Fq) (Long := PadLayer.Long) y)
  (pk : Shared.Gauss.Key → Vec 6 Fq → Bytes)
variable (k : Kit G) (last : α → Box.State G → X Bool)
abbrev below (pads : Bool) := entire k.D sidOf (fun no => (recOf no).run) (bound pads last) (rules G k.nb)
abbrev stack := ProtocolLayer.stack k.D last k.pk
abbrev digests := DigestLayer.game k.A k.nb (below k last true) (stack k last)
abbrev net := DigestLayer.net (I := Unit) k.A (stack k last)
def game := keyed k.N k.K k.nb (k.A.through k.f) (digests k last) (sight k.A (stack k last))

/-- The names of the keys in a store of the engine for the setup `G`. -/
abbrev Names (G : Setup) := KeyStore.Slot (eng G)
/-- The interface of the game after the final check, in which the final check refers to keys by their names. It lowers the
full interface to `Names G` over a store for the set `D` of places of constants. -/
abbrev Keyed (G : Setup) (D : Finset (Fin 256)) := lower (ProtocolLayer.face G) (Names G) (Store D (eng G))
abbrev toCoins := CrsLayer.plain (F := ProtocolLayer.face G) (α := α) k.D sidOf (fun no => (recOf no).run) k.nb

def hides (G : Setup) : ℝ := CheckKeys.hides G ((G.coins + 2) * 256 / 2 ^ 257)

end MoulinUnaided.Whole.Parts
