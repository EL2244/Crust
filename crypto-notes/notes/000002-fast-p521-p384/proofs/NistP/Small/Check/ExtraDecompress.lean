import NistP.Small.Check.ExtraText
/-! # fastp_decompress: the expected tree (not trusted: Small/Extra/Decompress.lean), and the driver (part of the statements) -/
namespace NistP.Small.Extra
open NistP.SmallBase.Trace Expect

/-- A call of lift: its run, and the points that it is given, of which the first kept count. -/
structure Lot where
  run : Nat
  points : List Nat
  kept : Nat

variable {α δ : Type} (S : Sig α δ) (K : Consts)

/-- Compressed point j is input 200 + j. -/
def abscissa (j : Nat) : δ := f S "load" ((List.range K.size).map fun i => S.call "items" (1 + i) [S.inp (200 + j)])
def handed (l : List Nat) : List (Nat × δ) := (13, S.num K.b) :: l.zipIdx.map fun x => (60 + x.2, S.inp (200 + x.1))

def lifting (bad : RTree δ) : List Lot → List δ → RTree δ
  | [], done => .ret [] (S.num 0 :: done)
  | c :: r, done =>
    let t := program (with' S (handed S K c.points)) K c.run
    c.points.foldr (fun j next => .fork [] (f S "below" [abscissa S K j, S.num K.p]) next bad)
      (.fork (needs t) (nth S (vals t) 0) bad (lifting bad r (done ++ (vals t).tail.take (2 * K.size * c.kept))))

def decompress (count : Nat) (l : List Lot) : RTree δ := lifting S K (.ret [] (S.num 1 :: .replicate (2 * K.size * count) (S.num 0))) l []

/-- Runs 45, 44, 39 and 38 have 16, 8, 4 and 1 places; with lanes, fewer points take them. -/
def lots (lanes : Bool) (count : Nat) : Nat → Nat → List Lot
  | 0, _ => []
  | fuel + 1, i =>
    let left := count - i
    let (run, places) := if 16 ≤ left then (45, 16) else if (if lanes then 5 else 8) ≤ left then (44, 8) else if (if lanes then 2 else 4) ≤ left then (39, 4) else (38, 1)
    let n := min left places
    if left = 0 then [] else ⟨run, (List.range places).map (i + · % n), n⟩ :: lots lanes count fuel (i + n)
def lotsOf (D : Dump) (count : Nat) : List Lot := lots (D.form.unit == 1) count count 0

/-- Nine words for each compressed point -/
def unpacking (D : Dump) (count : Nat) : Form :=
  let s := D.form.size
  ⟨s!"call14_{count}", s!"fastp_decompress(&c, &e, &w, own, packed_points, {count}u)", [("packed_points", (s + 1) * count, (List.range count).map fun j => ((s + 1) * j, 72 + 9 * j, s + 1))],
    "own", 2 * s * count, 0, 0, 9 * count, ((lotsOf D count).map (·.run)).eraseDups⟩
def packedGiven (D : Dump) (count : Nat) : List Given := (List.range count).flatMap fun j => Dump.bytesGiven (72 + 9 * j) (200 + j) (D.form.size + 1)

end NistP.Small.Extra
