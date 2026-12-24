import Aggregate.Circuit.Proof.Encoding.Bits
import Aggregate.Circuit.Statement.Gates
/-! # Helpers for the ML-DSA-65 slot circuit of the inner proof

This module holds building blocks of the Boolean circuit that checks one ML-DSA-65 signature in a slot of the inner
proof (section 2 of specs/aggregate-inner-proof.md). It lists the free word addresses of the circuit and builds one
AND word from three expressions and a mask. It also applies SHAKE256 padding to a message given as 64-bit lanes, turns
padded lanes into the calls of Keccak-f that a sponge makes, and reads bytes as a little-endian word. -/

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ

/-- The free word addresses of the circuit, in the order in which the circuit takes them. They are the unused positions
`slots` to 2^`tl` - 1 of each of lanes 0 to 24, then all words of lanes 25 to 27. The last 16 words of lane 0, at
addresses 2^`tl` - 16 to 2^`tl` - 1, are left out, and the first nine of them hold the SampleInBall output. -/
def freeWords (tl slots : ℕ) : List ℕ :=
  (((List.range 25).flatMap fun l => (List.range' slots (2 ^ tl - slots)).map fun t => l * 2 ^ tl + t) ++
    List.range' (25 * 2 ^ tl) (3 * 2 ^ tl)).filter fun j => !(decide (2 ^ tl - 16 ≤ j) && decide (j < 2 ^ tl))

section Glue

/-- Builds one AND word from the expressions `a`, `b`, `c` and the mask `m`. Each of the three expressions is masked by
`m`, and `m` is kept as the fourth component. -/
def pushW (a b c : WordExpr) (m : W) : AndW := (a.mask m, b.mask m, c.mask m, m)

end Glue

/-- Applies SHAKE256 padding to a message of `len` bytes given as little-endian 64-bit lanes. It extends `lanes` with zero
constants to (`len` / 136 + 1) * 17 lanes, keeps the low 8 * (`len` mod 8) bits of lane `len` / 8 and XORs the byte
0x1f just above them. It then XORs 2^63 into the last lane. -/
def padL (lanes : List WordExpr) (len : ℕ) : List WordExpr :=
  let n := (len / 136 + 1) * 17
  let l0 := lanes ++ List.replicate (n - lanes.length) (kc 0)
  let l1 := l0.set (len / 8) ((l0.getD (len / 8) (kc 0)).mask (low (8 * (len % 8))) ^^^
    kc (BitVec.ofNat 64 (0x1f * 2 ^ (8 * (len % 8)))))
  l1.set (n - 1) (l1.getD (n - 1) (kc 0) ^^^ kc (BitVec.ofNat 64 (2 ^ 63)))

/-- Builds one call of Keccak-f (24 rounds) for each whole block of 17 entries of `lanes`, after `u0` earlier calls, so
block `b` starts at step 24 * (`u0` + `b`) of lanes that have 2^`tl` steps each. Input lane `l` of block `b` is the
word of lane `l` at step 24 * (`u0` + `b`) - 1, the output of the previous call, or zero for the first block. For `l`
below 17 the input also XORs in entry 17 * `b` + `l` of `lanes`. -/
def spongeUnits (tl u0 : ℕ) (lanes : List WordExpr) : List Call :=
  (List.range (lanes.length / 17)).map fun b =>
    ⟨24 * (u0 + b), Zerocheck.RC, fun l =>
      let prev := if 0 < b then wd (l.val * 2 ^ tl + 24 * (u0 + b) - 1) else kc 0
      if l.val < 17 then prev ^^^ lanes.getD (17 * b + l.val) (kc 0) else prev⟩

/-- Reads a chunk of at most 8 bytes as a little-endian 64-bit word. Byte `i` of `c` has weight 256^i. -/
def leWord (c : List Octet) : W := BitVec.ofNat 64 (∑ i ∈ Finset.range c.length, (c.getD i 0).val * 256 ^ i)

end Aggregate.Circuit.Rounds.Circ
