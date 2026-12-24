import Graupel.Statement.Protocol
import Rust.Std.Bytes
/-! # Graupel on bytes

The model's messages and hash inputs are typed values. This file says how each is written as bytes. -/
noncomputable section
namespace Refine.Graupel
open Classical Finset Common Rust _root_.Graupel
variable {β : Type} {n m : ℕ}

/-! ## Lists and numbers -/
/-- The places of a list that hold an entry. -/
def support (L : Fin n → Option β) : Finset (Fin n) := {k | (L k).isSome}
/-- The entries of a list, in the order of their places. -/
def entries (L : Fin n → Option β) : List β := (List.finRange n).filterMap L
/-- Strings in a row. -/
def row (l : List (Fin n → Fin 256)) : Bytes := l.flatMap List.ofFn
/-- Party j has the number j + 1. A set of parties is written as its numbers, rising. -/
def numbers (S : Finset Party) : Bytes := S.sort.map fun j => .ofNat 256 (j.val + 1)
/-- A set of attempts is written as its numbers, rising. -/
def attemptBytes (I : Finset Attempt) : Bytes := I.sort.map fun a => .ofNat 256 a.val
/-- Values below a modulus, each in the bits of modulus - 1, low bit first, filled up to a byte with zero bits. -/
def pack (modulus : ℕ) (v : List ℕ) : Bytes :=
  let bits := (modulus - 1).size
  le ((v.length * bits + 7) / 8) (Nat.ofDigits (2 ^ bits) v)
/-- The least residues of a vector. -/
def vals (v : Fin n → ZMod m) : List ℕ := List.ofFn fun i => (v i).val
/-- A string of ASCII letters. -/
def ascii (s : String) : Bytes := s.toList.map fun c => .ofNat 256 c.toNat

/-! ## What the coordinator sends -/
/-- A task: the key's identifier, the count of blocks and the signers. -/
def taskBytes (handle : Digest) (t : Task) : Bytes := List.ofFn handle ++ [.ofNat 256 (t.extra + 1)] ++ numbers t.signers
/-- A table with entries by attempt and party, written party after party. -/
def byParty (x : Attempt → ByParty (Fin n → Fin 256)) : Bytes :=
  (List.finRange 128).flatMap fun j => row (entries fun a => x a j)
/-- The reply to B4 has a commitment for each signer and attempt of the batch, and the sum 0 at other attempts. -/
def Shaped (t : Task) (x : Bodies) : Prop :=
  ∀ a, On (fun j => j ∈ t.signers ∧ t.Has a) (x a).2 ∧ (¬ t.Has a → (x a).1 = 0)
/-- All commitments, and then the sum for each attempt of the batch. -/
def bodiesBytes (t : Task) (x : Bodies) : Bytes :=
  byParty (fun a => (x a).2) ++ ((List.finRange 56).filter t.Has).flatMap fun a => pack (2 ^ 14) (vals (x a).1)
/-- A request: the batch's identifier and the attempts. -/
def requestBytes (rid : Digest) (I : Finset Attempt) : Bytes := List.ofFn rid ++ attemptBytes I
/-- The returned values of v. -/
def valuesBytes (v : ByAttempt (Fin P4)) : Bytes := (entries v).flatMap fun x => pack P4 [x.val]
/-- M' of FIPS 204 for pure ML-DSA. -/
def formatted (context message : Bytes) : Bytes := [0, .ofNat 256 context.length] ++ context ++ message

/-! ## What a party sends -/
/-- The bytes of a reply, for a batch with this many signers. A refusal and a failed test send nothing. -/
def reply (signers : ℕ) : Output → Option Bytes
  | .refused | .dropped => none
  | .done => some []
  | .coinCommitment c => some (List.ofFn c)
  | .coinOpener r => some (List.ofFn r)
  | .commitments rid x => some (List.ofFn rid ++ row ((entries x).map (·.1)) ++
      (entries x).flatMap fun v => pack (2 ^ 14) (vals v.2))
  | .openers _ masked gates => some (row (entries masked) ++ row (entries gates))
  | .valueShares x => some ((entries x).flatMap fun v => pack (2 ^ 8 * P4) [v.val])
  | .responseShares x => some ((entries x).flatMap fun v =>
      pack (2 ^ 11) ((vals v.1).take (lockPlaces signers)) ++ pack (2 ^ 8 * q) (vals v.2))

/-! ## Inputs and answers of the hash and the PRF -/
/-- An element of RQ: its coefficients modulo each prime in turn, in 28 bits each. -/
def ringBytes (x : RQ) : Bytes :=
  pack (2 ^ 28) ((List.finRange 6).flatMap fun i => (vals (coefficients x)).map (· % primes i))
/-- The name under which coins are drawn. -/
def useName : Use → String
  | .coinOpener => "coin" | .wideNoise => "y" | .narrowNoise => "y-prime" | .wOpener => "opener"
  | .valueNoise => "v" | .unlock => "unlock" | .lockNoise => "lock" | .responseNoise => "z"
/-- The bytes for values of noise, value after value. -/
def noiseBytes (c : Fin n → NoiseBytes) : Bytes := (List.ofFn c).flatMap fun u => row (List.ofFn u)
/-- The coins of a use as bytes. -/
def coinBytes : (u : Use) → u.Coins → Bytes
  | .coinOpener, c | .wOpener, c | .unlock, c => List.ofFn c
  | .wideNoise, c | .narrowNoise, c | .valueNoise, c | .lockNoise, c | .responseNoise, c => noiseBytes c
/-- The label of a pad. -/
def padName : Masked → String
  | .w => "graupel/pad-w" | .value => "graupel/pad-v" | .lock => "graupel/pad-lock" | .response => "graupel/pad-z"
/-- The modulus of a pad. -/
def padModulus : Masked → ℕ | .w => q | .value => 2 ^ 8 * P4 | .lock => 2 ^ 11 | .response => 2 ^ 8 * q
/-- The values of a pad. -/
def padValues : (m : Masked) → m.Pad → List ℕ
  | .w, v | .lock, v | .response, v => vals v
  | .value, v => [v.val]
/-- The entries of a matrix of the lock on [-384, 384], by row, column and coefficient. -/
def matrixValues (B : LockMatrix) : List ℤ :=
  (List.ofFn B).flatMap fun r => (List.ofFn r).flatMap fun c => List.ofFn fun i => (c i).valMinAbs

/-! ## Noise bounds -/
/-- The value of a binary64 number from its 64 bits. The bits of a negative, infinite or undefined number read as a
value over 2 ^ 1000. -/
def binary64 (w : ℕ) : ℝ :=
  ((if w / 2 ^ 52 = 0 then w else 2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) * 2 ^ ((max (w / 2 ^ 52) 1 : ℕ) - 1075 : ℤ)
/-- A block reports fourteen bounds for each of its seven attempts: on the product of nonce and key, on E + r, on the
mask's cell, and on the eleven polynomials of the nonce. The last are rounded up to multiples of 2 ^ -170 and keep
2 ^ -121.5 in norm. -/
def BoundsPass (x : Bytes) : Prop :=
  x.length = 7 * 14 * 8 ∧ ∀ k < 7, let bound (i : ℕ) := binary64 (number ((x.drop (8 * (14 * k + i))).take 8))
    bound 0 ≤ 2 ^ (-104.3 : ℝ) ∧ bound 1 ≤ 2 ^ (-120.5 : ℝ) ∧ bound 2 ≤ 2 ^ (-123 : ℝ) ∧
    (∀ i ∈ Ico 3 14, bound i ≤ 2 ^ (-120.5 : ℝ)) ∧ ∑ i ∈ Ico 3 14, ⌈2 ^ 170 * bound i⌉₊ ^ 2 ≤ 2 ^ 97
end Refine.Graupel
