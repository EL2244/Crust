import Standards.Fips202
import Faest.Spec.GF
import Faest.Spec.Prob
/-!
# The hash functions of FAEST′ for `λ = 128`

The box needs a circuit for `H₅`, so a listing is valid only for a particular `H₅`. SHAKE128 is that of FIPS 202 in note 000014.
-/
namespace Faest.Rep3
open Standards.Fips202 (SHAKE128)
namespace Keccak

def domain : Tag → BitVec 8
  | .H0 => 0 | .H1 => 1 | .H3 => 3 | .H4 => 4 | .H5 => 5 | .H7 => 7 | .H20 => 8 | .H21 => 9 | .H22 => 10 | .H23 => 11 | .Hlbl => 12

end Keccak

def shakeHash (m : Nat) (q : Query) : BitVec m := ofBits m (SHAKE128 (q.inp ++ toBits (Keccak.domain q.tag)) m).toList

/-- `H₅` is the real one. The other hash functions are arbitrary. -/
def IsShake {m : Nat} (H : Query → BitVec m) : Prop := ∀ inp, H ⟨.H5, inp⟩ = shakeHash m ⟨.H5, inp⟩

end Faest.Rep3
