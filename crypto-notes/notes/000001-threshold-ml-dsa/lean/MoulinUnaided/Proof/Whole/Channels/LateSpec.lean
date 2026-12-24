import MoulinUnaided.Proof.Whole.Channels.String
import MoulinUnaided.Whole.Parts.Layouts
import MoulinUnaided.Whole.ProtocolBase
open MoulinUnaided.Whole.CheckLayer MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.PadLayer MoulinUnaided.Whole.Pairwise
noncomputable section
namespace Moulin.Proof.Late
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Act Move After simulator)
open MoulinUnaided.Whole.Pairwise (Hosts Kem Label Slot Vault Notes keyed hosts inside prf)
open MoulinUnaided.Whole.DigestLayer (Codes Read Book Splits sight)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Public Name sourced coins comKeys)
open Common (Layer Game Gains Nothing Sends)
open Moulin.Proof.Box (X)
open MoulinUnaided.Whole.Parts.Layouts (rules relay)
variable {G : Setup} {α ι L : Type}

structure Kit (G : Setup) where
  (nb : ℕ) (N : Hosts (eng G)) (label : ℕ → Bytes) (K : Kem) (A : Codes (eng G) (Item G) MoulinUnaided.Whole.PadLayer.Long (Vec 5 Fq) MoulinUnaided.Whole.PadLayer.Long)
  (f : MoulinUnaided.Whole.Pairwise.Block → (y : Label × Bytes) → Read (Pad := MoulinUnaided.Whole.PadLayer.Long) (Share := Vec 5 Fq) (Long := MoulinUnaided.Whole.PadLayer.Long) y)
  (pk : Shared.Gauss.Key → Vec 6 Fq → Bytes)
variable (k : Kit G) (last : α → MoulinUnaided.Box.State G → X Bool)
abbrev below (pads : Bool) := (bound pads last).whole sidOf (rules G k.nb)
abbrev stack := MoulinUnaided.Whole.BaseLayer.stack last k.pk
abbrev digests := MoulinUnaided.Whole.DigestLayer.game k.A k.nb (below k last true) (stack k last)
abbrev Start (G : Setup) := (ComKeys (eng G) × Unit) × Engine.Crs (eng G)
abbrev net := MoulinUnaided.Whole.DigestLayer.net (I := Start G) k.A (stack k last)
abbrev linked := keyed k.N k.K k.nb (k.A.through k.f) (digests k last) (sight k.A (stack k last))
def begin (s : Public (eng G)) : Prog (Empty ⊕ (below k last true).Z) (Two Nothing (below k last true).V)
    (Start G × (below k last true).σ) :=
  pure (((s.2, ()), s.1), ((s.1, s.2), ⟨[], [], []⟩, ⟨[], [], [], []⟩, s.2, start ⟨(.init, []), fun _ => none, 0⟩), ())
abbrev Input (G : Setup) := Start G × (Party G → Bytes)
def given : Layer (Input G) (Up.Reply (net k last)) α (Public (eng G)) Nothing Bool :=
  { linked k last with first := fun s => do
      let d ← hosts k.K; let y ← inside (digests k last) (begin k last s)
      pure ((y.1, d.pk ∘ k.N.host), d, .init, (), (.empty, y.2), ⟨[], [], false⟩) }
def game := sourced k.label (given k last)

end Moulin.Proof.Late
