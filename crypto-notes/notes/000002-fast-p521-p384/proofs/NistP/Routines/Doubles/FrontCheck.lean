import NistP.Cores.P521Avx512f.FrontCheck
import NistP.Cores.P384Avx2.RecodeDefs
import NistP.Cores.P384Avx2.Cases
import NistP.Cores.Glue.Expand
/-! # P-384 in doubles: checks of the signs and of the look-ups by public digits -/
namespace NistP.Routines.Doubles
open Isa NistP.Arith NistP.Word Isa.Word NistP.Arith.Glue NistP.Cores.P384Avx2 NistP.Models.P384Avx2
open NistP.Cores.P521Avx512f (bitsAt placeBits casesOk consts)

/-- The bound on the limbs of a product or a carry. -/
def unit : Int := 2 ^ 47 + 2 ^ 41

/-- The word with limb `i` of lane `l` in place `p`. -/
def wordAt (p l i : Nat) : Nat := 32 * p + 4 * i + l

def laneWords (a n : Nat) : Ranges := (List.range (32 * n)).map fun k => (vnode 1074 (a + k), ⟨-unit, unit⟩)
def laneElems (a n : Nat) : List Fe :=
  (List.range (4 * n)).map fun e => (List.range 8).map fun i => (vnode 1074 (a + wordAt (e % n) (e / n) i), 2 ^ (48 * i))

/-- `a` words, each an element; then `n` places of four elements in doubles, by lane and then by place. -/
def lanes (a n : Nat) : Side := { words := laneWords a n, sums := [], elems := (wordSide a).elems ++ laneElems a n }

def limb (w : W) : Int := dec (-unit) (f2i 1074 w)
def number (f : Nat → W) : Int := ((List.range 8).map fun i => 2 ^ (48 * i) * limb (f i)).sum

/-- Half of the sum of the six words and the number with the words `c`, with the carry on top. -/
def halfSum (c : Nat → W) : Fn where
  nIn := 6
  body := [.op .add (.n 0) (.c (c 0)) (.c 0), .op (.carry 64) (.n 0) (.c (c 0)) (.c 0),
    .op .adc (.n 1) (.c (c 1)) (.n 7), .op (.carry 64) (.n 1) (.c (c 1)) (.n 7),
    .op .adc (.n 2) (.c (c 2)) (.n 9), .op (.carry 64) (.n 2) (.c (c 2)) (.n 9),
    .op .adc (.n 3) (.c (c 3)) (.n 11), .op (.carry 64) (.n 3) (.c (c 3)) (.n 11),
    .op .adc (.n 4) (.c (c 4)) (.n 13), .op (.carry 64) (.n 4) (.c (c 4)) (.n 13),
    .op .adc (.n 5) (.c (c 5)) (.n 15), .op (.carry 64) (.n 5) (.c (c 5)) (.n 15), .op .sbb (.c 0) (.c 0) (.n 17),
    .cat [⟨.n 6, 1, 63⟩, ⟨.n 8, 0, 1⟩], .cat [⟨.n 8, 1, 63⟩, ⟨.n 10, 0, 1⟩], .cat [⟨.n 10, 1, 63⟩, ⟨.n 12, 0, 1⟩],
    .cat [⟨.n 12, 1, 63⟩, ⟨.n 14, 0, 1⟩], .cat [⟨.n 14, 1, 63⟩, ⟨.n 16, 0, 1⟩], .cat [⟨.n 16, 1, 63⟩, ⟨.n 18, 0, 1⟩]]
  outs := [.n 19, .n 20, .n 21, .n 22, .n 23, .n 24]

def evenSum : Fn := halfSum ([0x1313e695333ad68c, 0xa7e5f24db74f5885, 0x389cb27e0bc8d220].getD · 0)
def oddSum : Fn := halfSum fun _ => 0xffffffffffffffff

def signsOk (g : Fn) : Bool :=
  g.nIn == 6 && allBelow (fun v => sameAt true .nil 0 g (if v = 0 then evenSum else oddSum) [] [] 6 (fixBits (placeBits [0]) v (idArgs 6))) (2 ^ bitsLen (placeBits [0]))

/-- The assumptions of the loads come in pairs; pair `q` holds for all values of the bits `ps q`. -/
def assumed (g : Fn) : Fn := { g with outs := (assertsOf g.body).eraseDups }
def loadsOk (g : Fn) (n : Nat) (ps : Nat → List Nat) : Bool :=
  callsBelow 0 g.body && (assumed g).outs.length == 2 * n && (List.range n).all fun q =>
    casesOk (assumed g) [2 * q, 2 * q + 1] (ps q) fun _ r => (consts r.outs).any (·.all (· != 0))

/-- The sixteen words of the point in the places `p` and `p + 1`. -/
def pointAt (p l : Nat) : List Nat := (List.range 16).map fun t => wordAt (p + t / 8) l (t % 8)

/-! ## [k]G: group `q` is lane `q % 4` of table `q / 4 % 8` for the columns of parity `q / 32` -/

def teeth (q : Nat) : List Nat := (List.range 6).map (48 * (q / 4 % 8) + 8 * · + (2 * (q % 4) + q / 32))
def rowOf (v : Nat) : Nat := Sched.index v (v.testBit 5) ((List.range 5).map .bit)

def leafOk (rows : List (Nat × Nat)) (v : Nat) (r : Fn) : Bool :=
  (consts r.outs).any fun ws => let e := rows.getD (rowOf v) (0, 0)
    (List.range 16).all (fun t => limb (ws.getD t 0) ≤ unit) && (number (ws.getD · 0) - e.1) % params384.p == 0 &&
      (number (fun i => ws.getD (8 + i) 0) - if v.testBit 5 then (e.2 : Int) else -e.2) % params384.p == 0

def leavesAt (L : Tables) (g : Fn) (q : Nat) : Bool := casesOk g (pointAt (2 * (q / 4)) (q % 4)) (teeth q) (leafOk (L.getD (q / 4 % 8) []))
def leavesOk (L : Tables) (g : Fn) : Bool := (List.range 64).all (leavesAt L g)

/-! ## [k]P: group `q` is lane `q % 4` of table `q / 4` -/

def places (c q : Nat) : List Nat := (List.range 4).map (digitBit (q / 4) (4 * c + q % 4))

/-- Entry `e` of table `j`, with the signs of y turned unless `plus`. -/
def take (j e : Nat) (plus : Bool) : Fn where
  nIn := 518
  body := (List.range 8).map fun i => .op .xor (.n (6 + wordAt (2 * e + 1) j i)) (.c 0x8000000000000000) (.c 0)
  outs := (List.range 8).map (fun i => .n (6 + wordAt (2 * e) j i)) ++ (List.range 8).map fun i => .n (if plus then 6 + wordAt (2 * e + 1) j i else 518 + i)

def pickOk (c : Nat) (g : Fn) : Bool := (List.range 16).all fun q =>
  casesOk g (pointAt (2 * (q / 4)) (q % 4)) (places c q) fun v r =>
    r.nIn == 518 && sameAt true .nil 0 r (take (q / 4) (place v) (decide (8 ≤ v))) [] [] 518 (idArgs 518)

end NistP.Routines.Doubles
