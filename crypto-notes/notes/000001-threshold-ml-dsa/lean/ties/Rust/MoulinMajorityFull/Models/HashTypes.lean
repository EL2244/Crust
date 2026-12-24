import Refine.MoulinMajorityFull.Proof.StreamXof
/-! # The types of hash.rs at which the main translation stops

The second translation, Rust.MoulinMajorityFullHash, reads both types, and the claim on the sponge says which value of the
model a translated value stands for. -/
open Refine.MoulinMajorityFull

/-- A sponge after its input: the bytes that it gives from its next permutation on, and its place, which is the rate until
the first block is read and 0 after. -/
structure moulin_majority_full.hash.Sponge where (out : Xof) (place : ℕ)
/-- Four sponges side by side: the bytes that each lane gives from now on. -/
structure moulin_majority_full.hash.Four where (lanes : ℕ → Xof)
