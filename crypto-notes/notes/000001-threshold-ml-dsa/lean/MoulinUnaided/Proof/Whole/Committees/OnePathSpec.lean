import MoulinUnaided.Proof.Whole.Committees.PlaySpec
import MoulinUnaided.Proof.Whole.Kem.Plan
import MoulinUnaided.Whole.Digest.Seeded
import MoulinUnaided.Whole.Parts.Caps
noncomputable section
namespace MoulinUnaided.Whole.Parts.Sizes.Path
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Piece)
open MoulinUnaided.Whole.Pairwise (Given Wide)
open MoulinUnaided.Whole.Pairwise.KemCode (Table)
open MoulinUnaided.Whole.Pairwise.OnHosts (Slot Drawn)
open MoulinUnaided.Whole.DigestLayer.Seeded (Turn)
open MoulinUnaided.Whole.DigestLayer.Lines (Cross)
open MoulinUnaided.Whole.Committees (every world)
open MoulinUnaided.Whole.Committees.Wit (idle Primed)
open MoulinUnaided.Whole.Committees.Play (Honest Pairs)
open Moulin.Proof.FirmUp (Book)
open MoulinUnaided.Whole.PadLayer (Long vec)
open Moulin.Proof.Box (X)
variable {G : Setup} {α : Type} (s : Split G) (keep : Bool) (k : Kit G) (last : α → State G → Book → X Bool) (t : Table)

abbrev settled : Committees.Kit G := ⟨k.nb, k.N, k.K.at t, k.A, k.f, k.pk, k.width, k.count, k.index, k.number⟩

def turn {O : Type} : DigestLayer.Turn (eng G) (Item G) O → Turn (eng G) (Item G) O
  | .start j y name => .start j y name | .reply c r ns held => .reply c r ns held | .gate c => .gate c | .net r j x => .net r j x
  | .turn c x => .turn c x | .other y => .other y | .relay r j l g v => .relay r j l g v [] | .early c l g => .early c l g
def cut (P : Finset (Party G)) (e : Given (eng G)) : Given (eng G) :=
  { e with pk := fun i => if i ∈ P then e.pk i else [], ct := fun i => if i ∈ P then e.ct i else [] }
def Primes : Prop := ∃ (G : Setup) (k : Kit G), k.Ok ∧ ∀ t, ∀ u < 3, ∃ w v b r, let d := Drawn.of (k.K.at t) w v
  Primed (settled k t) d b r ∧ r.t = 3 ∧ r.size = 3 ∧ #(r.shape d.pk).C = u

variable {s keep k last}

def Met : Prop := ∃ (G : Setup) (k : Kit G) (w : _) (v : _), k.Ok ∧ ∀ t, let d := Drawn.of (k.K.at t) w v
  (∃ b r, Honest (settled k t) d b r ∧ r.t = 3 ∧ r.size = 3) ∧ ∃ b r, Honest (settled k t) d b r ∧ Pairs (settled k t) r ∧ r.size = 3 ∧
    ∃ i ∈ G.on (k.number (k.index b) (r.shape d.pk)), ∃ j ∈ G.on (k.number (k.index b) (r.shape d.pk)), i < j
end MoulinUnaided.Whole.Parts.Sizes.Path
