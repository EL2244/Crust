import NistP.Word.Bits
import NistP.Arith.Spec
import NistP.Scalar.RecodeWords
import NistP.Models.P384Avx2.Digits
/-!
# The recodings on words

Plain forms of the word arithmetic at the head of the two cores, and the sides of their specifications.
-/
namespace NistP.Cores.P384Avx2
open Isa NistP.Arith NistP.Models.P384Avx2

/-- The number in the first six words. -/
def kOf (x : List W) : Nat := wordsVal ((List.range 6).map (x.getD · 0))

/-- Word `i` of a number. -/
def wordOf (s i : Nat) : Nat := (s >>> (64 * i)) % 2 ^ 64

def kFe : Fe := (List.range 6).map fun i => (i, 2 ^ (64 * i))

/-- A scalar from 1 to `n - 1` in six words. -/
def kSide : Side where
  words := []
  sums := [(kFe, ⟨1, params384.n - 1⟩)]
  elems := [kFe]

/-- `m` words, each an element. -/
def wordSide (m : Nat) : Side where
  words := []
  sums := []
  elems := (List.range m).map fun i => [(i, 1)]

/-- The inverse of `2 ^ 63` modulo `p`. -/
def invTop : Int := ((params384.p + 1) / 2) ^ 63 % params384.p

/-- Six words of signs, then the words `0, b 2^63, 0, 0`; the elements are the six words and `b`. -/
def signsSide : Side where
  words := [(6, ⟨0, 0⟩), (7, ⟨0, 2 ^ 63⟩), (8, ⟨0, 0⟩), (9, ⟨0, 0⟩)]
  sums := []
  elems := (List.range 6).map (fun i => [(i, 1)]) ++ [[(7, invTop)]]
  dvds := [(.var 7, 2 ^ 63)]

/-- `k + offset`. -/
def addPlain : Fn where
  nIn := 6
  body := [
    .op .add (.n 0) (.c 0x8989f34a999d6b46) (.c 0), .op (.carry 64) (.n 0) (.c 0x8989f34a999d6b46) (.c 0),
    .op .adc (.n 1) (.c 0x53f2f926dba7ac42) (.n 7), .op (.carry 64) (.n 1) (.c 0x53f2f926dba7ac42) (.n 7),
    .op .adc (.n 2) (.c 0x1c4e593f05e46910) (.n 9), .op (.carry 64) (.n 2) (.c 0x1c4e593f05e46910) (.n 9),
    .op .adc (.n 3) (.c 0) (.n 11), .op (.carry 64) (.n 3) (.c 0) (.n 11),
    .op .adc (.n 4) (.c 0) (.n 13), .op (.carry 64) (.n 4) (.c 0) (.n 13),
    .op .adc (.n 5) (.c 0) (.n 15)]
  outs := [.n 6, .n 8, .n 10, .n 12, .n 14, .n 16]

/-- Nodes 6..16: `n - k`; 18: `k` is even; 19..24: the odd one; 25..30: the signs; 31: the flag in bit 63. -/
def signsBody : List Stmt := [
    .op .sub (.c 0xecec196accc52973) (.n 0) (.c 0), .op (.borrow 64) (.c 0xecec196accc52973) (.n 0) (.c 0),
    .op .sbb (.c 0x581a0db248b0a77a) (.n 1) (.n 7), .op (.borrow 64) (.c 0x581a0db248b0a77a) (.n 1) (.n 7),
    .op .sbb (.c 0xc7634d81f4372ddf) (.n 2) (.n 9), .op (.borrow 64) (.c 0xc7634d81f4372ddf) (.n 2) (.n 9),
    .op .sbb (.c 0xffffffffffffffff) (.n 3) (.n 11), .op (.borrow 64) (.c 0xffffffffffffffff) (.n 3) (.n 11),
    .op .sbb (.c 0xffffffffffffffff) (.n 4) (.n 13), .op (.borrow 64) (.c 0xffffffffffffffff) (.n 4) (.n 13),
    .op .sbb (.c 0xffffffffffffffff) (.n 5) (.n 15),
    .cat [⟨.n 0, 0, 1⟩], .op .eqz (.n 17) (.c 0) (.c 0),
    .op .mux (.n 18) (.n 6) (.n 0), .op .mux (.n 18) (.n 8) (.n 1), .op .mux (.n 18) (.n 10) (.n 2),
    .op .mux (.n 18) (.n 12) (.n 3), .op .mux (.n 18) (.n 14) (.n 4), .op .mux (.n 18) (.n 16) (.n 5),
    .cat [⟨.n 19, 1, 63⟩, ⟨.n 20, 0, 1⟩], .cat [⟨.n 20, 1, 63⟩, ⟨.n 21, 0, 1⟩], .cat [⟨.n 21, 1, 63⟩, ⟨.n 22, 0, 1⟩],
    .cat [⟨.n 22, 1, 63⟩, ⟨.n 23, 0, 1⟩], .cat [⟨.n 23, 1, 63⟩, ⟨.n 24, 0, 1⟩], .cat [⟨.n 24, 1, 63⟩, ⟨.c 1, 0, 1⟩],
    .cat [⟨.c 0, 0, 63⟩, ⟨.n 18, 0, 1⟩]]

/-- The six words of `signs k`, then `0, b 2^63, 0, 0`. -/
def signsPlain : Fn where
  nIn := 6
  body := signsBody
  outs := [.n 25, .n 26, .n 27, .n 28, .n 29, .n 30, .c 0, .n 31, .c 0, .c 0]

/-- The bit of the signs that is bit `b` of the digit of lane `j` in column `c`. -/
def digitBit (j c b : Nat) : Nat := 96 * j + 2 * c + (if b < 2 then b else 46 + b)

/-- The low four bits of result `4 c + j` are the bits of the arguments that `digit` names. -/
def digitsCheck (f : Fn) : Bool :=
  f.nIn == 6 && f.outs.length == 96 && wfBody f.nIn f.body &&
    (List.range 24).all fun c => (List.range 4).all fun j => (List.range 4).all fun b =>
      atomBit (catDefs f.nIn f.body) (f.outs.getD (4 * c + j) (.c 0)) b ==
        some (.n (digitBit j c b / 64), digitBit j c b % 64)

end NistP.Cores.P384Avx2
