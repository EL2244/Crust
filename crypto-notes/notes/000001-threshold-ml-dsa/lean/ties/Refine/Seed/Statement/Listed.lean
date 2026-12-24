import Refine.Seed.Statement.Log
/-! # An identity at its place -/
namespace Refine.Seed
open Aeneas Aeneas.Std varve

/-- Party j stands among these keys with a signature key whose hash tr the identity holds, and with the ML-KEM key ek. That tr names one
public key rests on the hash of ML-DSA. A place that lists copies of both keys passes too, and so does an identity with these
two keys and another own secret, which from Identity::new takes two secrets that give one ML-KEM key, as when their seeds agree on the first 32 bytes, d. -/
def Listed (keys : setup.Keyring) (enc : List (alloc.vec.Vec U8)) (id : setup.Identity) (ek : List ℕ) (j : ℕ) : Prop :=
  1 ≤ j ∧ (∃ k ∈ ((Rust.nats keys.parties.val).idxOf? j).bind (keys.keys.val[·]?), k.tr = id.signing.1.parts.tr) ∧
  ∃ x ∈ enc[j - 1]?, Rust.nats x.val = ek

end Refine.Seed
