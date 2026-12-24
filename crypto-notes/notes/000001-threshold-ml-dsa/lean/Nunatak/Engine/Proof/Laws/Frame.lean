import Nunatak.Engine.Proof.Laws.Coord
import Nunatak.Engine.Proof.Laws.Coords
import Nunatak.Engine.Proof.Laws.Tags
import Nunatak.Engine.Proof.Laws.Stages
/-! # The hidden values in parts, for the proof that the view is uniform

The hidden values split into the keys, a fixed part (the low part `ξ` of each coordinate of the nonce pieces, and the
attempt pieces) and a drawn part (for each coordinate of a nonce its top part and the halves there, and for each coordinate
of an attempt its `η` and the halves there). For a fixed part, each coordinate of the view reads its own drawn values, the
commitment side after the nonce side. -/
noncomputable section
namespace Nunatak.Engine.Laws
open Classical Finset Function Common Nunatak.Protocol
open Nunatak.Adder (Bit Local Slot)

variable {F : Field₂} {M : EtaMac}

/-- The keys of the hidden values. -/
abbrev Keys (M : EtaMac) := BatchKey × (Fin cap → AttemptKey M)
/-- The fixed part: the low part of each coordinate of each nonce piece, and the attempt pieces. -/
abbrev Free := (Fin cap → Fin 1280 → Fin q) × (Fin cap → AttemptPiece)
/-- The drawn part: for each coordinate of each nonce its top part and the halves there, and for each coordinate of each
attempt its `η` and the halves there. -/
abbrev Drawn := (Fin cap × Fin 1280 → Fin 8 × Nunatak.Adder.Seed 19) ×
  (Fin cap × Fin 1536 → ZMod 16 × Nunatak.Adder.Seed 18)

/-- The hidden values from their parts, where `e` splits a point of `ℤ/8q` into its low and top parts. -/
def build (e : ZMod (8 * q) ≃ Fin q × Fin 8) (κ : Keys M) (f : Free) (r : Drawn) : Hidden M :=
  (⟨fun k c => e.symm (f.1 k c, (r.1 (k, c)).1), f.2, fun a c => (r.2 (a, c)).1, κ.1, κ.2⟩, fun s => match s with
    | .nonce => fun k c => (r.1 (k, c)).2 | .commit => fun a c => (r.2 (a, c)).2)

/-- The coordinates of the nonce side at the plan's fresh nonces. -/
abbrev NonceCoord (S : Setting F M) := {kc : Fin cap × Fin 1280 // kc.1.val < S.rq.plan.fresh}
/-- The coordinates of the commitment side at the plan's attempts. -/
abbrev CommitCoord (S : Setting F M) := {ac : Fin cap × Fin 1536 // ac.1.val < S.rq.plan.attempts.length}

namespace Setting
variable (S : Setting F M)

/-- The corrupt signer reads the dealt halves in a coordinate if it is the second signer. -/
abbrev two : Bool := decide (S.i = 1)

/-- The bits `r` of the index of piece `C` plus one on a coordinate of the nonce side. -/
def rNonce (k : Fin cap) (c : Fin 1280) : ℕ → Bit := Nunatak.Adder.bit (nonceIndex ((S.seedC S.sid).nonce k) c + 1)

/-- **A coordinate of the nonce side**, as a function of its drawn values: what the corrupt signer reads there. -/
def nonceView (e : ZMod (8 * q) ≃ Fin q × Fin 8) (f : Free) (t : List (Opening .commit)) (kc : NonceCoord S)
    (x : Fin 8 × Nunatak.Adder.Seed 19) : Reads (Side.shape .nonce) S.two → Bit :=
  coordView (Side.shape .nonce) S.i (S.ownIndex .nonce kc.1.1 kc.1.2) (S.ownHalves .nonce kc.1.1 kc.1.2)
    (S.rNonce kc.1.1 kc.1.2) (S.theirsAt t .nonce kc.1.1 kc.1.2) (index 8 16 (e.symm (f.1 kc.1.1 kc.1.2, x.1))) x.2

/-- The honest signer's index on a coordinate of the commitment side, as a function of its `η` there, once the nonce side
is drawn. -/
def commitIdx (e : ZMod (8 * q) ≃ Fin q × Fin 8) (f : Free) (r₁ : Fin cap × Fin 1280 → Fin 8 × Nunatak.Adder.Seed 19)
    (a : Fin cap) (c : Fin 1536) (η : ZMod 16) : ℕ :=
  index 16 14 (commitPoint S.A (pieceOf S.honest) 0
    (noncePiece (S.hiddenSeed (build e 0 f (r₁, 0) : Hidden M)) S.sid S.rq.plan (S.rq.plan.placeOf a.val)) (f.2 a) c) +
    2 ^ 14 * η.val

/-- **A coordinate of the commitment side**, as a function of its drawn values and of the nonce side's drawn values: what
the corrupt signer reads there. -/
def commitView (e : ZMod (8 * q) ≃ Fin q × Fin 8) (f : Free) (t : List (Opening .commit))
    (r₁ : Fin cap × Fin 1280 → Fin 8 × Nunatak.Adder.Seed 19) (ac : CommitCoord S)
    (y : ZMod 16 × Nunatak.Adder.Seed 18) : Reads (Side.shape .commit) S.two → Bit :=
  coordView (Side.shape .commit) S.i (S.ownIndex .commit ac.1.1 ac.1.2) (S.ownHalves .commit ac.1.1 ac.1.2)
    (S.rAt (build e 0 f (r₁, 0) : Hidden M) t .commit ac.1.1 ac.1.2) (S.theirsAt t .commit ac.1.1 ac.1.2)
    (S.commitIdx e f r₁ ac.1.1 ac.1.2 y.1) y.2
end Setting
end Nunatak.Engine.Laws
