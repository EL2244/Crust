import Sylvanite.Spec.Code.HashView
import Sylvanite.Gen.T.Hasher
/-!
The translated code takes its hash functions from an instance of `Hasher`. `Hashing O` is such an
instance that computes the function `O` from strings to blocks. The theorems about the code
hold for every `O` and every `Hashing O`; Spec/Code/HashInst.lean has the instances.
-/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite
open Impl Hash Fips202

/-- Hash functions that all answer from the one function `O`. -/
class Hashing (O : outParam (List Byte → Block)) extends Hasher where
  /-- The state has absorbed this message. -/
  Absorbing : State → List Byte → Prop
  /-- The reader has handed out this many bytes of the output for this message. -/
  Squeezing : Reader → List Byte → ℕ → Prop
  new_spec : new ⦃ h => Absorbing h [] ⦄
  absorb_spec : ∀ h m (data : Slice U8), Absorbing h m →
    absorb h data ⦃ h' => Absorbing h' (m ++ bytesV data.val) ⦄
  absorb_word_spec : ∀ h m (w : U64), Absorbing h m →
    absorb_word h w ⦃ h' => Absorbing h' (m ++ bytesOfLane w.bv) ⦄
  finish_spec : ∀ h m, Absorbing h m → finish h ⦃ r => Squeezing r m 0 ⦄
  /-- Nothing is said about output beyond the first block. -/
  squeeze_spec : ∀ r m i (out : Slice U8), Squeezing r m i → i + out.length ≤ 136 →
    squeeze r out ⦃ r' out' => Squeezing r' m (i + out.length) ∧
      bytesV out'.val = ((bytes (List.ofFn (O m))).drop i).take out.length ⦄
  block_spec : ∀ h m, Absorbing h m → block h ⦃ r => blockV r = O m ⦄
  hash_block_spec : ∀ (tag : U64) (a b : Slice U64),
    hash_block tag a b ⦃ r => blockV r = O (hashIn tag.bv (wordsV a.val ++ wordsV b.val)) ⦄
  hash4_spec : ∀ (tag : Array U64 4#usize) (m : Slice (Array U64 4#usize)),
    hash4 tag m ⦃ r => ∀ l < 4, digestV r.val[l]! = Hash.hash O (tag.val[l]!).bv (laneV m.val l) ⦄
  /-- Nothing is said about the last eight words. -/
  block4_spec : ∀ (tag : U64) (seed : Array U64 num(digestWords)#usize) (sid ctr : Array U64 4#usize),
    block4 tag seed sid ctr ⦃ r => ∀ l < 4, ∀ i : Fin 17, ((r.val[i.val]!).val[l]!).bv =
      O (streamIn tag.bv (digestV seed) (sid.val[l]!).bv (ctr.val[l]!).bv) i ⦄

/-- The function that the instance in scope computes. -/
def hashFn {O : List Byte → Block} [Hashing O] : List Byte → Block := O

end Sylvanite
