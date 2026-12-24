import Faest.Spec.GF
import Faest.Spec.Prob
/-!
# The four fields of a product

All of them lie in `K = GF(2^128)`. An element of a field with `2^d` elements takes `d` bits, in a message and in a stream.
The paper leaves the basis open; this is that of the implemented check.
-/
namespace Faest.Rep3

abbrev K := GF 128

def total {ι : Type} (l : List ι) (f : ι → K) : K := l.foldr (fun i acc => f i + acc) 0

/-- `g² = g + 1` -/
def K.g : K := ⟨0x295ac0b1f4731af9676aac9fa4b20b09⟩
/-- `w² = w + g` -/
def K.w : K := ⟨0x8b49849339334e30987a355cbf0c842b⟩

/-- A basis of `F₁₆`, which starts with one of `F₂` and one of `F₄`. -/
def K.basis (i : Nat) : K := [1, K.g, K.w, K.g * K.w].getD i 0
/-- On `F₁₆`, the coefficient of `basis i`. It is linear on all of `K`. -/
def K.coord (x : K) (i : Nat) : Bool := dot x.val ([0x9, 0xa, 0x42, 0x40].getD i 0)
/-- An element of `F₂`, as a bit. -/
def K.bit (x : K) : Bool := K.coord x 0

inductive Subfield where
  | F2 | F4 | F16
  /-- `K` itself -/
  | big
  deriving DecidableEq, Repr

namespace Subfield

def size : Subfield → Nat | F2 => 1 | F4 => 2 | F16 => 4 | big => 128

def encode (F : Subfield) (x : K) : Bits := if F = big then toBits x.val else (List.range F.size).map (K.coord x)

/-- The element that the first `F.size` bits stand for. -/
def decode (F : Subfield) (l : Bits) : K :=
  if F = big then ⟨ofBits 128 l⟩ else total (List.range F.size) fun i => if l.getD i false then K.basis i else 0

/-- A projection of `K` onto `F`, linear over `F₂`. -/
def proj (F : Subfield) (x : K) : K := F.decode (F.encode x)

end Subfield
end Faest.Rep3
