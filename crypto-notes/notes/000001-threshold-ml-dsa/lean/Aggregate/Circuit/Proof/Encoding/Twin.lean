import Aggregate.Circuit.Statement.Encoding
import Forms.MlDsa
/-! The packing of FIPS 204 as maps, folds and recursions on lists, the form in which the proofs compute. Agree.lean
shows that the functions under the statements are these. -/

namespace Aggregate.Circuit
open Lib

/-- The number of binary digits of `a`, as in section 2.3 of FIPS 204. It is 0 for `a` = 0. -/
def bitlen (a : ℕ) : ℕ := Nat.size a

/-- Algorithm 9 of FIPS 204, IntegerToBits(x, α). It returns the α lowest bits of `x`, least significant first. -/
def integerToBits : ℕ → ℕ → List Bool
  | _, 0 => []
  | x, α + 1 => decide (x % 2 = 1) :: integerToBits (x / 2) α

/-- Algorithm 10 of FIPS 204, BitsToInteger, with α the length of the list. The first bit of the list is the least
significant. -/
def bitsToInteger (y : List Bool) : ℕ := y.foldr (fun b x => 2 * x + b.toNat) 0

/-- The loop of Algorithm 12 of FIPS 204 over natural numbers. It starts from `m` zeros and, for each `i` below `n`, adds
bit `i` of `y` times 2^(i mod 8) to entry i / 8. -/
def bitsToBytesLoop (y : List Bool) (m n : ℕ) : List ℕ :=
  (List.range n).foldl
    (fun z i => z.set (i / 8) (z.getD (i / 8) 0 + (y.getD i false).toNat * 2 ^ (i % 8)))
    (List.replicate m 0)

/-- Algorithm 12 of FIPS 204, BitsToBytes. It packs the bits of `y` into ceil(|y| / 8) bytes, bit `i` going to bit i mod 8
of byte i / 8. -/
def bitsToBytes (y : List Bool) : List Octet :=
  (bitsToBytesLoop y ((y.length + 7) / 8) y.length).map (Fin.ofNat 256)

theorem integerToBits_form (x α : ℕ) : integerToBits x α = (List.range α).map x.testBit := by
  induction α generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [integerToBits, ih, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.testBit_zero]
    exact congrArg _ (List.map_congr_left fun i _ => (Nat.testBit_succ ..).symm)

theorem integerToBytes_zero (x : ℕ) : integerToBytes x 0 = [] := by delta integerToBytes; rfl
theorem integerToBytes_succ (x α : ℕ) : integerToBytes x (α + 1) = Fin.ofNat 256 x :: integerToBytes (x / 256) α := by
  delta integerToBytes
  simp only [octets, Agree.MlDsa.toList_IntegerToBytes, List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congrArg₂ _ (by simp) (List.map_congr_left fun i _ => ?_)
  simp only [Function.comp, Nat.div_div_eq_div_mul, Nat.pow_succ']

theorem bytesToBits_form (z : List Octet) : bytesToBits z = z.flatMap (fun x => integerToBits x.val 8) := by
  delta bytesToBits; rewrite [Seal.wrap_eq]
  rw [Agree.MlDsa.toList_BytesToBits, Standards.bitsOfBytesLsb, List.flatMap_map]
  refine List.flatMap_congr fun x _ => ?_
  rw [integerToBits_form]
  exact List.ext_getElem (by simp) fun i _ _ => by simp [Standards.bitsLsb]

theorem bytesToBits_nil : bytesToBits [] = [] := bytesToBits_form _
theorem bytesToBits_cons (x : Octet) (z) : bytesToBits (x :: z) = integerToBits x.val 8 ++ bytesToBits z := by
  simp only [bytesToBits_form, List.flatMap_cons]

attribute [eqns integerToBytes_zero integerToBytes_succ] integerToBytes
attribute [eqns bytesToBits_form] bytesToBits

/-- Algorithm 16 of FIPS 204, SimpleBitPack(w, b). Each of the 256 coefficients takes bitlen b bits, and a negative
coefficient is written as 0. -/
def simpleBitPack (w : Poly) (b : ℕ) : List Octet :=
  bitsToBytes ((List.finRange 256).flatMap (fun i => integerToBits (w i).toNat (bitlen b)))

/-- Algorithm 17 of FIPS 204, BitPack(w, a, b). Each coefficient `w i` is written as b - w i in bitlen (a + b) bits, least
significant bit first. A negative difference is written as 0. -/
def bitPack (w : Poly) (a b : ℕ) : List Octet :=
  bitsToBytes
    ((List.finRange 256).flatMap (fun i => integerToBits ((b : ℤ) - w i).toNat (bitlen (a + b))))

/-- Algorithm 18 of FIPS 204, SimpleBitUnpack(v, b). Coefficient `i` is the integer held by bits c i to c i + c - 1 of
`v`, with c = bitlen b. -/
def simpleBitUnpack (v : List Octet) (b : ℕ) : Poly :=
  let c := bitlen b
  let z := bytesToBits v
  fun i => (bitsToInteger (slice z (i.val * c) c) : ℤ)

/-- Algorithm 19 of FIPS 204, BitUnpack(v, a, b). Coefficient `i` is b less the integer held by bits c i to c i + c - 1 of
`v`, with c = bitlen (a + b). -/
def bitUnpack (v : List Octet) (a b : ℕ) : Poly :=
  let c := bitlen (a + b)
  let z := bytesToBits v
  fun i => (b : ℤ) - (bitsToInteger (slice z (i.val * c) c) : ℤ)

/-- Lines 4 to 9 of Algorithm 20 of FIPS 204 for row `i` of the hint. The state is the output array and Index, and each
set coefficient `j` is written at Index, which then rises by one. -/
def packRow (h : Hint) (i : Fin 6) (st : (ℕ → Octet) × ℕ) : (ℕ → Octet) × ℕ :=
  (List.finRange 256).foldl
    (fun st j => if h i j then (Function.update st.1 st.2 j, st.2 + 1) else st) st

/-- Lines 4 to 10 of Algorithm 20 of FIPS 204 for row `i`. After `packRow`, it writes the current Index modulo 256 at
position `ω` + i and keeps Index unchanged. -/
def packStep (h : Hint) (st : (ℕ → Octet) × ℕ) (i : Fin 6) : (ℕ → Octet) × ℕ :=
  let st' := packRow h i st
  (Function.update st'.1 (ω + i.val) (Fin.ofNat 256 st'.2), st'.2)

/-- Algorithm 20 of FIPS 204, HintBitPack. It runs `packStep` on the six rows from an all-zero array and Index 0, and
returns the first `ω` + 6 bytes. -/
def hintBitPack (h : Hint) : List Octet :=
  let st := (List.finRange 6).foldl (packStep h) (fun _ => 0, 0)
  (List.range (ω + 6)).map st.1

/-- The while loop of lines 7 to 14 of Algorithm 21 of FIPS 204 for row `i`; it returns the state (`index`, `h`) once
`index` is at least `stop`. While `index` is below `stop`, it refuses if `index` is above `first` and `y (index - 1)`
is at least `y index`, and otherwise it sets coefficient `y index` of row `i` and raises `index` by one. -/
def unpackWhile (y : ℕ → Octet) (i : Fin 6) (first stop index : ℕ) (h : Hint) : Option (ℕ × Hint) :=
  if index < stop then
    if index > first ∧ y (index - 1) ≥ y index then none
    else unpackWhile y i first stop (index + 1)
      (Function.update h i (Function.update (h i) (y index) true))
  else some (index, h)
termination_by stop - index

/-- Lines 4 to 14 of Algorithm 21 of FIPS 204 for row `i`. It refuses when the byte at `ω` + i is below Index or above
`ω`, and otherwise runs `unpackWhile` from Index up to that byte. -/
def unpackStep (y : ℕ → Octet) (st : ℕ × Hint) (i : Fin 6) : Option (ℕ × Hint) :=
  if (y (ω + i.val)).val < st.1 ∨ (y (ω + i.val)).val > ω then none
  else unpackWhile y i st.1 (y (ω + i.val)).val st.1 st.2

/-- Lines 1 to 15 of Algorithm 21 of FIPS 204. It runs `unpackStep` on the six rows from Index 0 and the zero hint, and
gives `none` if any row refuses. -/
def unpackRows (y : ℕ → Octet) : Option (ℕ × Hint) :=
  (List.finRange 6).foldlM (unpackStep y) (0, fun _ _ => false)

/-- Algorithm 21 of FIPS 204, HintBitUnpack; `none` stands for the failure symbol. Bytes past the end of the string read
as 0. After the rows, it refuses if any byte from the final Index up to `ω` - 1 is nonzero. -/
def hintBitUnpack (s : List Octet) : Option Hint :=
  let y : ℕ → Octet := fun t => s.getD t 0
  match unpackRows y with
  | none => none
  | some (index, h) =>
    if (List.range' index (ω - index)).any (fun t => y t ≠ 0) then none else some h

end Aggregate.Circuit
