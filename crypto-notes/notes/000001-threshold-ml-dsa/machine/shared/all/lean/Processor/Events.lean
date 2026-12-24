import Lang.Trace
/-! Binaries as data, and functions on lists of events. -/
namespace Threshold.Processor
open Lang

/-- The bytes of code and tables, the bytes of stack that a call needs, and the places of the hash functions with the number of parts
of their input. -/
structure Image where
  bytes : Bytes
  stack : Nat
  hooks : List (Nat × Dom × Nat)
/-- Parts (n, v): the n bytes of the number v, low byte first, one part after the other. -/
def unpack (parts : List (Nat × Nat)) : Bytes := parts.flatMap fun p => (List.range p.1).map fun k => p.2 >>> (8 * k) % 256
def apart (r q : Nat × Nat) : Prop := r.2 = 0 ∨ q.2 = 0 ∨ r.1 + r.2 ≤ q.1 ∨ q.1 + q.2 ≤ r.1
/-- G d l in the place of each call of the function d, which reveals the addresses and lengths l. -/
def replace (G : Dom → List Nat → List (List Nat)) : Events → Events
  | .leak l :: .hash d _ _ :: t => (G d l).map .leak ++ replace G t
  | e :: t => e :: replace G t
  | [] => []
/-- The last event of a run ends with the bytes of pub and sec. Here these do not show. They are the store, and must be those of the
last commit, or those at the call, s. Commits keep the lengths. -/
def settle (s : Store) : Events → Events
  | [.leak w] => let k := w.length - (s.1.length + s.2.length); if w.drop k = s.1 ++ s.2 then [.leak (w.take k)] else [.fault]
  | .commit s' :: t => if s'.1.length = s.1.length ∧ s'.2.length = s.2.length then .commit s' :: settle s' t else [.fault]
  | e :: t => e :: settle s t
  | [] => []
/-- G l in the place of each call of the permutation, which shows l. -/
def fill (G : List Nat → List (List Nat)) : Events → Events
  | .leak [] :: .leak l :: t => (G l).map .leak ++ fill G t
  | e :: t => e :: fill G t
  | [] => []

end Threshold.Processor
