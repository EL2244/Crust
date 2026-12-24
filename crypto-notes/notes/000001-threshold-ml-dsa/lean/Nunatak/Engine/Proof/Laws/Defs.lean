import Nunatak.Engine.Proof.Laws.Statement
/-! # The honest signer's values on one coordinate

Names for what the honest signer holds and receives on one coordinate of a side, used to read its halves as bits of the
adder of `Engine.Adder`. -/
noncomputable section
namespace Nunatak.Engine.Laws
open Classical Finset Function Common Nunatak.Protocol
open Nunatak.Adder (Bit Local)

variable {F : Field₂} {M : EtaMac}

/-- Hidden values with the given keys, and every other value zero. -/
def keyShell (b : BatchKey × (Fin cap → AttemptKey M)) : Hidden M := (⟨0, 0, 0, b.1, b.2⟩, 0)

namespace Setting
variable (S : Setting F M)

/-- The honest signer's local values on one coordinate of a side: the bits of its index, its halves and its constant. They
read no opening. -/
def locAt (ω : Hidden M) (s : Side) (k : Fin cap) (c : Fin s.coords) : Local s.n :=
  (S.inputs ω).loc (S.part ω) (runState [] []) s k c

/-- The honest signer's bits `r` (the index of piece `C` plus one) on one coordinate, once it sent its halves of the nonce
side against the halves `t`: on the commitment side they read the roundings that these halves open. -/
def rAt (ω : Hidden M) (t : List (Opening .commit)) (s : Side) (k : Fin cap) (c : Fin s.coords) : ℕ → Bit :=
  ((S.inputs ω).indices (runState (S.sent ω t S.nonceOpenings) t) s k c).2

/-- The opening of place `p` of a side. -/
def openingAt : Side → ℕ → ℕ | .nonce, p => p - 3 | .commit, p => S.nonceOpenings + (p - 3)

/-- The corrupt signer's bits on one coordinate of a side, by place, when it sent the halves `t`. -/
def theirsAt (t : List (Opening .commit)) (s : Side) (k : Fin cap) (c : Fin s.coords) : ℕ → Bit :=
  fun p => (t.getD (S.openingAt s p) 0) k (wide s c)
end Setting
end Nunatak.Engine.Laws
