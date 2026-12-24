import Sylvanite.Spec.Sampler
import Meta.Num
import Aeneas
/-! How the machine values of the hashing code are read as specification values. -/
open Aeneas Aeneas.Std
namespace Sylvanite.Impl

/-- Machine words as specification words. -/
def wordsV (l : List U64) : List Word := l.map (·.bv)

/-- Machine bytes as specification bytes. -/
def bytesV (l : List U8) : List Byte := l.map (·.bv)

def digestV (d : Array U64 num(digestWords)#usize) : Digest := fun i => (d.val[i.val]!).bv

def blockV (d : Array U64 17#usize) : Block := fun i => (d.val[i.val]!).bv

/-- Lane `l` of a list of four-lane words. -/
def laneV (a : List (Array U64 4#usize)) (l : ℕ) : List Word := a.map fun x => (x.val[l]!).bv

end Sylvanite.Impl
