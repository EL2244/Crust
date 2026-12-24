import NistP.Models.P521Ifma256.BaseDefs
import NistP.Models.Specs.P521Ifma256CombLane22
import NistP.Models.Specs.P521Ifma256CombLane18
/-! # P-521, IFMA on 256-bit registers: the two combs -/
namespace NistP.Models.P521Ifma256
open NistP.Sched NistP.Link

/-- The bit positions of set `q < 7`. -/
def smallSet (q : Nat) : List Nat := (List.range 6).map fun i => 12 * (6 * q + i)

/-- The bit positions of the eighth set of column 2, by lane. -/
def smallOdd (l : Nat) : List Nat :=
  if l = 0 then [513, 516, 519, 522] else [504, 505, 506, 514, 515].map (· + 3 * (l - 1))

/-- 523 signs; four lanes of three columns; entries `(4 x, 8 y)`. -/
def small : Comb where
  bits := 523
  tabs := ((List.range 7).map smallSet ++ [(smallOdd 1).map (· - 5), (smallOdd 0).map (· - 2)]).map fun t =>
    (tableOf (topFirst t), 2)
  twice := false
  lanes := (List.range 4).map fun l => (List.range 22).map fun i =>
    let other := (l == 3) != (i == 14 || i == 21)
    if i = 7 then (if l = 0 then 8 else 7, topFirst (smallOdd l), other)
    else
      let (q, c) := if i < 8 then (i, 2) else if i < 15 then (i - 8, 1) else (i - 15, 0)
      (q, topFirst ((smallSet q).map (· + 3 * l + c)), other)
  lane := Specs.p521_ifma256_comb_lane_22.rule

/-- The bit positions of set `i < 18` in lane 0: thirteen sets of seven teeth, five of eight. -/
def largeSet (i : Nat) : List Nat :=
  if i < 13 then (List.range 7).map fun j => 4 * (7 * i + j) else (List.range 8).map fun j => 4 * (91 + 8 * (i - 13) + j)

/-- 524 signs; four lanes of eighteen sets; entries `(f ^ 2 x, 2 f ^ 3 y)` with `f` = 1/4, 1/8, 1/2, 2. -/
def large : Comb where
  bits := 524
  tabs := (List.range 18).map fun i => (tableOf (topFirst (largeSet i)),
    if i < 4 then 2 ^ 519 else if i < 12 then 2 ^ 518 else if i < 16 then 2 ^ 520 else 2)
  twice := true
  lanes := (List.range 4).map fun l => (List.range 18).map fun i =>
    (i, topFirst ((largeSet i).map (· + l)), (l == 3) != decide (4 ≤ i))
  lane := Specs.p521_ifma256_comb_lane_18.rule

end NistP.Models.P521Ifma256
