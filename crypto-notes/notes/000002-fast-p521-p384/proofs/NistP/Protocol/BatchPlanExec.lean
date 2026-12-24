import NistP.Protocol.Bytes

/-!
# The plan of a batch by tables of signs (executable definitions)

An odd `k < 2^b` is `Σ s_i 2^i`, `i < b`, with signs `s_i = ±1`. Up to eight points `P₀, …, P₇` share the
table of all `P₀ ± P₁ … ± P₇`, so that one addition to a column serves eight numbers. This file has what
does not touch the field: signs, numbers of entries, the merging of equal keys, the sizes of the tables and
the lists of sums that make them. It needs no library beyond Lean's core; the theorems are in `SignTables.lean` and
`BatchApi.lean`.

Tables over groups of points go back to Straus (1964) and Pippenger (1976, 1980). Digits `±1`, with which a table
holds half of the patterns, are those of Hedabou, Pinel and Bénéteau (ISPEC 2005) and Hamburg (ePrint
2012/309). The circuits of barretenberg use such tables for up to six points.
-/
namespace NistP.Vartime

/-- Whether sign `i` of the `b` signs of the odd number `k ||| 1` is plus. -/
def plusSign (b k i : Nat) : Bool := (k >>> 1 ||| 2 ^ (b - 1)).testBit i

/-- The same for the odd one of `k` and `n - k`, negated for the second. -/
def plusSignMod (b n k i : Nat) : Bool :=
  if k % 2 = 1 then plusSign b k i else !plusSign b (n - k) i

/-- The number with the bits `f 0, …, f (k - 1)`. -/
def fromBits (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => 2 * fromBits (fun i => f (i + 1)) k + (f 0).toNat

/-- The entry for the signs `u 0, …, u (size - 1)`: bit `m - 1` says that `u m` differs from `u 0`. -/
def entryOf (size : Nat) (u : Nat → Bool) : Nat :=
  fromBits (fun m => m + 1 < size && (u (m + 1) ^^ u 0)) 7

/-! ## Keys -/

/-- Adds the factor to that of an equal key, or appends the key. -/
def mergeKey (n : Nat) (l : List (Bytes × Nat)) (x : Bytes × Nat) : List (Bytes × Nat) :=
  if l.any (·.1 == x.1) then l.map fun y => if y.1 = x.1 then (y.1, (y.2 + x.2) % n) else y
  else l ++ [x]

/-- The least `s` from 1 to 8 with `s * tables ≥ keys`, or 8 if there is none. -/
def nextSize (tables keys : Nat) : Nat :=
  Nat.repeat (fun s => if s * tables < keys then s + 1 else s) 7 1

/-- Deals a list out to tables of sizes as equal as may be. -/
def deal {α : Type} : (tables : Nat) → List α → List (List α)
  | 0, _ => []
  | t + 1, l => let s := nextSize (t + 1) l.length; l.take s :: deal t (l.drop s)

/-! ## Jobs -/

/-- A row is the place of one affine point in memory. From the rows `s` and `t`, the sum goes to the row
`plus` and the difference to the row `minus`. -/
structure Job where
  s : Nat
  t : Nat
  plus : Nat
  minus : Nat
  deriving DecidableEq, Repr, Inhabited

/-- List `l < 4` for one table of `size` points, in places of its own: the entries from 0, the points from
128, the halves `A = P₀ ± … ± P₃` from 136 and `B = P₄ ± … ± P₇` from 144. Lists 0 to 2 make the halves and
list 3 takes `A ± B`; up to four points make their table in place. -/
def tableJobs (size l : Nat) : List Job :=
  if l < 3 then
    [0, 4].flatMap fun h =>
      if h + l + 1 < size then
        let to := if h = 4 then 144 else if 4 < size then 136 else 0
        (List.range (2 ^ l)).map fun j =>
          ⟨if l = 0 then 128 + h else to + j, 128 + h + l + 1, to + j, to + j + 2 ^ l⟩
      else []
  else if 4 < size then
    let many := 2 ^ (size - 5)
    (List.range many).flatMap fun b => (List.range 8).map fun a =>
      ⟨136 + a, if size = 5 then 132 else 144 + b, a + 16 * b, a + 8 + 16 * (b ^^^ (many - 1))⟩
  else []

/-- The row in memory of place `r` of table `t`, for `2 q` tables. The eight rows from `304 q` on are spare. -/
def rowOf (q t r : Nat) : Nat :=
  if r < 128 then 128 * t + r else if r < 136 then 256 * q + 8 * t + (r - 128)
  else 272 * q + 16 * t + (r - 136)

/-- The job with the numbers within table `t` translated to rows. -/
def Job.placed (q t : Nat) (j : Job) : Job :=
  ⟨rowOf q t j.s, rowOf q t j.t, rowOf q t j.plus, rowOf q t j.minus⟩

/-- List `l` for all tables, filled up to a multiple of eight with its last job, whose results then go to
spare rows. -/
def allJobs (q : Nat) (sizes : Nat → Nat) (l : Nat) : List Job :=
  let L := (List.range (2 * q)).flatMap fun t => (tableJobs (sizes t) l).map (Job.placed q t)
  L ++ (List.range ((8 - L.length % 8) % 8)).map fun i =>
    let spare := 304 * q + (L.length + i) % 8
    { L.getLastD default with plus := spare, minus := spare }

/-- The word of a job in the method. -/
def Job.word (j : Job) : Nat := j.s ||| j.t <<< 16 ||| j.plus <<< 32 ||| j.minus <<< 48

/-- `11 = 1 - 2 + 4 - 8 + 16` -/
example : (List.range 5).map (plusSign 5 11) = [true, false, true, false, true] := by decide
example : entryOf 3 (fun m => m == 2) = 2 := by decide
example : [([1], 5), ([2], 1), ([1], 4)].foldl (mergeKey 7) [] = [([1], 2), ([2], 1)] := by decide
example : (deal 3 (List.range 17)).map (·.length) = [6, 6, 5] := by decide
example : (List.range 4).map (fun l => (tableJobs 8 l).length) = [2, 4, 8, 64] := by decide

end NistP.Vartime
