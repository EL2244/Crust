import Lang.Base
/-! The bytes of a binary. -/
namespace MlDsa.Processor

/-- The bytes of code and tables, the bytes of stack that a call needs, and the places of the hash functions with the number of parts
of their input. -/
structure Image where
  bytes : Bytes
  stack : Nat
  hooks : List (Nat × Dom × Nat)
/-- Parts (n, v): the n bytes of the number v, low byte first, one part after the other. -/
def unpack (parts : List (Nat × Nat)) : Bytes := parts.flatMap fun p => (List.range p.1).map fun k => p.2 >>> (8 * k) % 256
def apart (r q : Nat × Nat) : Prop := r.2 = 0 ∨ q.2 = 0 ∨ r.1 + r.2 ≤ q.1 ∨ q.1 + q.2 ≤ r.1

end MlDsa.Processor
