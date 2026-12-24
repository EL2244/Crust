import Sylvanite.Spec.Code.HashInst
import Sylvanite.Spec.Lemmas.Math.Sponge.Shake
/-! The code of src/sponge.rs computes `Shake.sponge` over the permutation that it calls. -/
open sylvanite_core

namespace Sylvanite

/-- The same code, for a function given in another form. -/
@[reducible] def Hashing.cast {O O'} (e : O = O') (H : Hashing O) : Hashing O' where
  toHasher := H.toHasher
  Absorbing := H.Absorbing
  Squeezing := H.Squeezing
  new_spec := H.new_spec
  absorb_spec := H.absorb_spec
  absorb_word_spec := H.absorb_word_spec
  finish_spec := H.finish_spec
  squeeze_spec := e ▸ H.squeeze_spec
  block_spec := e ▸ H.block_spec
  hash_block_spec := e ▸ H.hash_block_spec
  hash4_spec := e ▸ H.hash4_spec
  block4_spec := e ▸ H.block4_spec

/-- The code of src/sponge.rs over any code that computes `g`. -/
@[reducible] def Hashing.over (g : Shake.State → Shake.State) (P : Permuting (Shake.onLanes g)) :
    Hashing (Shake.sponge.hash g) :=
  .cast (Shake.spongeBlock_onLanes g) (.sponge _)

/-- The same over calls of `g` itself. -/
@[reducible] def Hashing.perm (g : Shake.State → Shake.State) : Hashing (Shake.sponge.hash g) :=
  .over g (.oracle _)

end Sylvanite
