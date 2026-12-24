import NistP.Models.P521Ifma256.Base
import NistP.Models.Specs.P521Ifma256CombLane20
/-! # P-521, IFMA on 256-bit registers: the comb of ten tables in two rows

Eight columns, two in each lane, read the same ten tables.  All columns take the top sign, bit 520, times a sign of their own;
these signs spell 43, so that the top tooth is `2 ^ 520 / 43`. -/
namespace NistP.Models.P521Ifma256
open NistP.Sched NistP.Link

/-- The bit positions of set `q < 10` in column 0: four sets of six teeth, six of seven. -/
def rowSet (q : Nat) : List Nat :=
  if q < 4 then (List.range 6).map fun j => 8 * (6 * q + j) else (List.range 7).map fun j => 8 * (24 + 7 * (q - 4) + j)

/-- `2 ^ 520 / 43` modulo `n`. -/
def topTooth : Int := (List.range 43).foldl (fun r j => if (2 ^ 520 + j * params521.n) % 43 = 0 then ((2 ^ 520 + j * params521.n) / 43 : Nat) else r) 0

/-- 521 signs; entries `(f ^ 2 x, f ^ 3 y)` with `f` = 1 or 4.  Table 10 is table 9 with the other sign of the top tooth. -/
def rows : Comb where
  bits := 521
  tabs := (List.range 11).map fun q =>
    let t := tableOf (topFirst (rowSet (min q 9)))
    (if q < 9 then t else { t with top := if q = 9 then topTooth else -topTooth }, if q < 8 then 1 else 4)
  twice := false
  lanes := (List.range 4).map fun l => (List.range 20).map fun i =>
    let c := 2 * l + i / 10
    (if i % 10 = 9 && !(0x95).testBit c then 10 else i % 10, topFirst ((rowSet (i % 10)).map fun p => min 520 (p + c)), l != 1)
  lane := Specs.p521_ifma256_comb_lane_20.rule

/-- The rule of a lane of this comb is right. -/
theorem rows_lane (R) (k x : Nat) : rows.lane.Sound (interp (baseExt rows k)) x R :=
  Specs.p521_ifma256_comb_lane_20.sound _ _ _

end NistP.Models.P521Ifma256
