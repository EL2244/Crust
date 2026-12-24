import TCB.Serves
/-!
# Contracts of `sha3_absorb` and `sha3_squeeze`

The object has 200 bytes of state, the number of the target, which is not changed, and 16 bytes of counters, which are public.
-/
namespace PQ.Sha3
open Spec Spec.Keccak

/-- Rate and suffix of SHA3-224, -256, -384, -512, SHAKE128 and SHAKE256. -/
def kinds : List (Nat × Nat) := [(144, 0x06), (136, 0x06), (104, 0x06), (72, 0x06), (168, 0x1f), (136, 0x1f)]

/-- State and counters represent a hash function, the message so far and, once squeezing has begun, the number of bytes output. -/
abbrev Object := [Perm] → Nat × Nat → Bytes → Option Nat → List Bytes → Prop

def word32 (n : Nat) : Bytes := (List.range 4).map fun i => BitVec.ofNat 8 (n >>> (8 * i))

/-- What the initialization functions write. -/
def fresh (k : Nat × Nat) : List Bytes := [List.replicate 200 0, word32 k.1 ++ word32 0 ++ word32 k.2 ++ word32 0]

def object : Param := .buffer 220 8 [(0, 200), (204, 220)] [(0, 200), (204, 220)] [] false

variable (Is : Object)

/-- A new object represents the empty message. The counters depend only on the hash function, the length of the message and the number
of bytes output. -/
def Proper : Prop := (∀ [Perm], ∀ k ∈ kinds, Is k [] none (fresh k)) ∧
  ∃ c : Nat × Nat → Nat → Option Nat → Bytes, ∀ [Perm], ∀ k ∈ kinds, ∀ M given i, Is k M given i → i[1]! = c k M.length given

variable [Perm]

open Standards Standards.Fips202 in
/-- The first `n` bytes of the function. The suffix byte has the bits that 6.1 or 6.2 appends, and the first bit of the padding. -/
def output (k : Nat × Nat) (M : Bytes) (n : Nat) : Bytes :=
  if h : 0 < k.1 ∧ k.1 < 200 then
    bytesOfBitsLsb (keccak (1600 - 8 * k.1) (bitsOfBytesLsb M ++ if k.2 = 0x06 then [0, 1] else [1, 1, 1, 1]) (8 * n) (by omega)) |>.toList
  else []

def absorbing : Meaning where
  sig := { a64 := false, params := [object, .free, .word true] }
  pre i := (∃ k ∈ kinds, ∃ M, Is k M none (i.take 2)) ∧ little i[3]! = i[2]!.length
  post i o := ∀ k ∈ kinds, ∀ M, Is k M none (i.take 2) → Is k (M ++ i[2]!) none o
  shows i := [i[1]!]

def squeezing (n : Nat) : Meaning where
  sig := { a64 := false, params := [object, .output n, .const n] }
  pre i := ∃ k ∈ kinds, ∃ M given, Is k M given i
  post i o := ∀ k ∈ kinds, ∀ M given, Is k M given i → Is k M (some (given.getD 0 + n)) (o.take 2) ∧
    o[2]! = (output k M (given.getD 0 + n)).drop (given.getD 0)
  shows i := [i[1]!]

def api (target : String) (f : String) (μ : Meaning) : Prop :=
  f = "fastpq_sha3_absorb_" ++ target ∧ μ = absorbing Is ∨
    f = "fastpq_sha3_squeeze_" ++ target ∧ ∃ n, n < 2 ^ 64 ∧ μ = squeezing Is n

end PQ.Sha3
