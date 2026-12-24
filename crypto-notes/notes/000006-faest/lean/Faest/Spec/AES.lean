import Standards.Fips197
import Faest.Spec.GF
/-!
# AES and Rijndael (spec §4.1, Figs. 4.2 and 4.3)

AES is that of FIPS 197 in note 000014. Rijndael is defined here for `Nst` columns: FAEST-EM-192 and FAEST-EM-256 use six and
eight, which FIPS 197 does not cover, and the witness lists the states between rounds. `RijndaelIsAES` states that four columns give AES.

A byte is an element of `GF 8`. States and expanded keys are lists of bytes in column-major order,
so word `j` of an expanded key is bytes `4j … 4j+3`.
-/
namespace Faest
open Standards (bytesLE)
open Standards.Fips197 (SBOX AES_128 AES_192 AES_256)

abbrev B8 := GF 8

/-- The byte with the given numeric value. -/
def byte (n : Nat) : B8 := ⟨BitVec.ofNat 8 n⟩

/-- The list `[f 0, …, f (n-1)]`. -/
def tab {α : Type} (n : Nat) (f : Nat → α) : List α := (List.range n).map f

/-- The bytes of a bit string. -/
def bytesOf {n : Nat} (x : BitVec n) : List B8 := tab (n / 8) fun i => ⟨x.extractLsb' (8 * i) 8⟩

/-- The bit string of a list of bytes. -/
def ofBytes (n : Nat) (l : List B8) : BitVec n :=
  let a := l.toArray; bvOfFn n fun i => (a.getD (i / 8) 0).val.getLsbD (i % 8)

def sbox (b : B8) : B8 := ⟨SBOX b.val⟩

/-- The affine layer of the S-box (§4.1.1), for circuits that compute the inversion by themselves. -/
def sboxAffine (b : B8) : B8 :=
  ⟨bvOfFn 8 fun i => b.val.getLsbD i ^^ b.val.getLsbD ((i + 4) % 8) ^^ b.val.getLsbD ((i + 5) % 8) ^^
    b.val.getLsbD ((i + 6) % 8) ^^ b.val.getLsbD ((i + 7) % 8) ^^ (0x63#8).getLsbD i⟩

def rcon (i : Nat) : B8 := byte 2 ^ i

/-- How far row `r` is rotated. -/
def rowShift (Nst r : Nat) : Nat := if Nst ≠ 8 ∨ r < 2 then r else r + 1

/-- `ShiftRows`, on any kind of byte; `z` is a filler for out-of-range reads, which do not occur. -/
def shiftRows {α : Type} (z : α) (Nst : Nat) (s : List α) : List α :=
  tab (4 * Nst) fun i => s.getD (4 * ((i / 4 + rowShift Nst (i % 4)) % Nst) + i % 4) z

def mixColumns (Nst : Nat) (s : List B8) : List B8 :=
  tab (4 * Nst) fun i =>
    let x (t : Nat) := s.getD (4 * (i / 4) + (i % 4 + t) % 4) 0
    byte 2 * x 0 + byte 3 * x 1 + x 2 + x 3

def addBytes (a b : List B8) : List B8 := List.zipWith (· + ·) a b

/-- Word `j` of a list of bytes. -/
def word {α : Type} (k : List α) (j : Nat) : List α := (k.drop (4 * j)).take 4

def rotWord {α : Type} (w : List α) : List α := w.drop 1 ++ w.take 1

/-- `KeyExpansion` (Fig. 4.2). -/
def keyExpansion (Nk Nst R : Nat) (key : List B8) : List B8 :=
  (List.range' Nk (Nst * (R + 1) - Nk)).foldl (init := key) fun k i =>
    let tmp := word k (i - 1)
    let tmp := if i % Nk = 0 then addBytes ((rotWord tmp).map sbox) [rcon (i / Nk - 1), 0, 0, 0] else tmp
    let tmp := if Nk > 6 ∧ i % Nk = 4 then tmp.map sbox else tmp
    k ++ addBytes (word k (i - Nk)) tmp

/-- Round key `j` of an expanded key. -/
def roundKey {α : Type} (Nst : Nat) (k : List α) (j : Nat) : List α := (k.drop (4 * Nst * j)).take (4 * Nst)

/-- The state after `SubBytes` and `ShiftRows`. -/
def subShift (Nst : Nat) (s : List B8) : List B8 := shiftRows 0 Nst (s.map sbox)

/-- The state after round `r` (`r < R`), i.e. after the addition of round key `r`. -/
def roundState (Nst : Nat) (k inp : List B8) : Nat → List B8
  | 0 => addBytes inp (roundKey Nst k 0)
  | r + 1 => addBytes (mixColumns Nst (subShift Nst (roundState Nst k inp r))) (roundKey Nst k (r + 1))

/-- `Encrypt` (Fig. 4.3). -/
def encrypt (Nst R : Nat) (k inp : List B8) : List B8 :=
  addBytes (subShift Nst (roundState Nst k inp (R - 1))) (roundKey Nst k R)

/-- AES with a key of `lam = 128`, `192` or `256` bits. -/
def aes (lam : Nat) (k : BitVec lam) (x : BitVec 128) : BitVec 128 :=
  let x := bytesLE (n := 16) x
  let y := if lam = 128 then AES_128 x (bytesLE (k.setWidth _))
    else if lam = 192 then AES_192 x (bytesLE (k.setWidth _)) else AES_256 x (bytesLE (k.setWidth _))
  ofBytes 128 (y.toList.map GF.mk)

end Faest
