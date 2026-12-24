import Standards.Fips202
import Spec.Basic

/-!
# Keccak-f[1600] on lanes

The permutation is that of note 000014. A state is the list of its 25 lanes, words of 64 bits: bit `z`
of entry `l` is bit `64 l + z` of the standard's string, so that the lanes are the state as it lies
in memory (FIPS 202, section 3.1.2 and B.1). The tables are those that the routines read.
-/

namespace FrodoAsm.Keccak

/-- The list of 25 lanes whose entry `i = x + 5 y` is `f i` (section 3.1.2). -/
def lanes (f : Nat → BitVec 64) : List (BitVec 64) := (List.range 25).map f

/-- The string of a state. -/
def string (A : List (BitVec 64)) : Vector Bool 1600 :=
  .ofFn fun i => (nth (i / 64) A).getLsbD (i % 64)

@[irreducible] def keccak_f (A : List (BitVec 64)) : List (BitVec 64) :=
  let S := (Standards.Fips202.KECCAK_f 1600 (string A)).toList
  lanes fun l => of_bit_fn (fun z => S.getD (64 * l + z) false) 64

/-! ## Tables -/

/-- The lane that `π` moves to lane `i` (Algorithm 3). -/
def pi_source (i : Nat) : Nat := (i % 5 + 3 * (i / 5)) % 5 + 5 * (i % 5)

/-- The offsets of the lanes, entry `x + 5 y` that of lane `(x, y)` (Table 2, modulo 64). -/
def rho_offsets : List Nat :=
  [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

/-- The round constants of the 24 rounds (Algorithms 5 and 6). -/
def round_constants : List (BitVec 64) :=
  [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
    0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008
  ]

end FrodoAsm.Keccak
