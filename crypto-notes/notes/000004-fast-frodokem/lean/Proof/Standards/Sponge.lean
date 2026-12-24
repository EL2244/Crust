import Proof.Standards.Keccak
import Spec.Frodo

/-!
# The sponge on lanes and bytes

The sponge of FIPS 202 in the shape of `../code/src/sha3/spec.rs`. `Proof/Frodo/Sponge.lean` proves
that it gives SHAKE128 of note 000014.
-/

namespace FrodoAsm.Frodo

open Keccak

def zero_lanes : List (BitVec 64) := lanes fun _ => 0

/-- The first `n` bytes of the state. -/
def state_bytes (s : List (BitVec 64)) (n : Nat) : List (BitVec 8) :=
  (List.range n).map (state_byte s)

/-- The message with its suffix and its padding, in bytes (section 5.1 and B.2). -/
def pad (m : List (BitVec 8)) (r : Nat) (ds : BitVec 8) : List (BitVec 8) :=
  let q := r - m.length % r
  m ++ (List.range q).map fun i => (if i = 0 then ds else 0) ||| (if i = q - 1 then 0x80 else 0)

/-- `k` blocks of `r` bytes, each followed by a permutation, and then the rest of `outlen`
bytes. -/
def squeeze_steps (r : Nat) : Nat → List (BitVec 64) → Nat → List (BitVec 8)
  | 0, s, outlen => state_bytes s outlen
  | k + 1, s, outlen => state_bytes s r ++ squeeze_steps r k (keccak_f s) (outlen - r)

/-- `outlen` bytes read from `s`, with a permutation before each block after the first
(Algorithm 8, steps 7 to 10). -/
def squeeze (s : List (BitVec 64)) (r outlen : Nat) : List (BitVec 8) :=
  squeeze_steps r ((outlen - 1) / r) s outlen

/-- The sponge at a rate of `r` bytes, with the suffix in `ds` (Algorithm 8). -/
def sponge (m : List (BitVec 8)) (r : Nat) (ds : BitVec 8) (outlen : Nat) : List (BitVec 8) :=
  squeeze (absorb_blocks zero_lanes (pad m r ds) r) r outlen

/-- The recursion of `absorb_blocks` in the Verus specification. -/
theorem absorb_blocks_eq (s : List (BitVec 64)) (p : List (BitVec 8)) (r : Nat) :
    absorb_blocks s p r =
      if r = 0 ∨ p.length < r then s
      else absorb_blocks (keccak_f (xor_block s (p.take r))) (p.drop r) r := by
  split
  · -- No whole block: no step.
    rename_i h
    have h0 : p.length / r = 0 := Nat.div_eq_zero_iff.mpr h
    rw [absorb_blocks, h0, absorb_steps]
  · -- A whole block: one step more than for the rest.
    rename_i h
    have hr : 0 < r := by omega
    have hle : r ≤ p.length := by omega
    rw [absorb_blocks, absorb_blocks, Nat.div_eq_sub_div hr hle, absorb_steps, List.length_drop]

/-- The recursion of `squeeze` in the Verus specification. -/
theorem squeeze_eq (s : List (BitVec 64)) (r outlen : Nat) :
    squeeze s r outlen =
      if r = 0 ∨ outlen ≤ r then state_bytes s outlen
      else state_bytes s r ++ squeeze (keccak_f s) r (outlen - r) := by
  split
  · -- One block at most: no step.
    rename_i h
    have h0 : (outlen - 1) / r = 0 := Nat.div_eq_zero_iff.mpr (by omega)
    rw [squeeze, h0, squeeze_steps]
  · -- More than a block: one step more than for the rest.
    rename_i h
    have hr : 0 < r := by omega
    have hle : r ≤ outlen - 1 := by omega
    have hsub : outlen - 1 - r = outlen - r - 1 := by omega
    rw [squeeze, squeeze, Nat.div_eq_sub_div hr hle, squeeze_steps, hsub]

end FrodoAsm.Frodo
