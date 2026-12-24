import NistP.Edge.Core
import Isa.Abi
import NistP.Edge.Bytes
/-! # Bytes at a pointer -/
namespace NistP.Edge

/-- The bytes `l` may be read at `p`. -/
def Mem.Holds (m : Mem) (p : Ptr) (l : Bytes) : Prop := m.ok p l.length 1 = true ∧ m.read p l.length = l.map .byte

end NistP.Edge
