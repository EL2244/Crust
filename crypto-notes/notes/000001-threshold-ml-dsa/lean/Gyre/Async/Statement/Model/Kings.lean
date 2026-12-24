import Gyre.Async.Statement.Model.Parameters
/-! # Box K: kings, groups, parts and sums

This module defines the functions of box K of the specification: kings, groups, parts, pads and sums. A value's king
collects masked parts from the king's group and adds them. The functions read the following inputs:

- `ds` lists the counted dealers of DEAL 1 in position order.
- `len` is the length of the step's list.
- `xs` holds a member's points of the list's values.
- `key` is a source of keys. `key i l` stands for k_l(0) of the dealing 1 of member i.

Six flags each switch off one rule of rules K1 and K2. The functions `groupIn`, `padUse`, `padAt` and `partVals` read
these flags. -/

namespace Gyre.Async

namespace Flag
/-- Rule K1 says that a part holds one pad for each other position of the group. With this flag on, the part holds no pad. -/
def partNoPads : Flag := ⟨3600⟩
/-- Box K makes the king's group the dealers at indices v to v + 2f of `ds`, modulo m'. With this flag on, the group drops
the last of these dealers. -/
def groupShort : Flag := ⟨3840⟩
/-- Rule K1 multiplies the point in a part by its Lagrange weight at 0 over the positions of the group. With this flag on,
the weight is 1. -/
def partNoWeight : Flag := ⟨3841⟩
/-- Rule K2 takes the pad as value v of the stream, with the use part and the step. With this flag on, each pad reads
value 0 of the step `pre 0`. -/
def padSameIndex : Flag := ⟨3842⟩
/-- Rule K2 gives the pad the use part. With this flag on, the pad reads the stream value of row v, which rule D3 uses for an item. -/
def padOtherUse : Flag := ⟨3843⟩
/-- Rule K2 lets position i add the pad and position l subtract it. With this flag on, both positions add it. -/
def padBothAdd : Flag := ⟨3844⟩
end Flag

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A]

/-- The king of value v, from box K. It is the dealer at index v mod m' of `ds`, where m' is the length of `ds`. -/
def kingOf (ds : List ℕ) (v : ℕ) : ℕ := ds.getD (v % ds.length) 0

/-- The dealers that are king of a value of a list of `len` values, from box K. These are the first `len` dealers of `ds`. -/
def kings (ds : List ℕ) (len : ℕ) : List ℕ := ds.take len

/-- The group of king `k`, from box K. It lists the 2f + 1 dealers of `ds` that start at the index of `k`, modulo the
length of `ds`. The group depends on the king `k` alone. -/
def groupOf (f : ℕ) (ds : List ℕ) (k : ℕ) : List ℕ :=
  (List.range (2 * f + 1)).map fun g => ds.getD ((ds.idxOf k + g) % ds.length) 0

/-- The group that the acts read. It equals `groupOf`, except that the flag `groupShort` drops its last dealer. -/
def groupIn (F : Faults) (f : ℕ) (ds : List ℕ) (k : ℕ) : List ℕ :=
  if F .groupShort then (groupOf f ds k).dropLast else groupOf f ds k

/-- The values v < `len` of which `k` is the king, in the order of the list. -/
def kingVals (ds : List ℕ) (len k : ℕ) : List ℕ := (List.range len).filter fun v => decide (kingOf ds v = k)

/-- Rule K3: the king adds the 2f + 1 parts of each of its values. `vec h` holds the parts of position `h`, and `len` is
the number of the king's values. Entry i is the sum, over the positions of `group`, of their part i. -/
def sumParts (group : List ℕ) (len : ℕ) (vec : ℕ → List A) : List A :=
  (List.range len).map fun i => (group.map fun h => (vec h).getD i 0).sum

/-- Rule K4: the sums of every king, in the order of the list. `vec k` holds the sums of king `k`. Value v reads entry v /
m' of the sums of its king, where m' is the length of `ds`. -/
def joinSums (ds : List ℕ) (len : ℕ) (vec : ℕ → List A) : List A :=
  (List.range len).map fun v => (vec (kingOf ds v)).getD (v / ds.length) 0

/-- Rule K2: the pairs i < l whose keys position `h` reads for its parts toward king `k`. There is one pair for each other
member of the group that the acts read, and `h` is one of its two positions. -/
def padPairs (F : Faults) (f : ℕ) (ds : List ℕ) (k h : ℕ) : List (ℕ × ℕ) :=
  ((groupIn F f ds k).filter fun l => decide (l ≠ h)).map fun l => (min h l, max h l)

/-- Rule K2: the use and index that the pad of value `v` reads. By default these are the use part and the step `st` at
index `v`. The flags `padOtherUse` and `padSameIndex` change this choice. -/
def padUse (F : Faults) (st : Step) (v : ℕ) : Use :=
  if F .padOtherUse then .point (.a v) else if F .padSameIndex then .part (.pre 0) 0 else .part st v

namespace Ctx

variable (c : Ctx K A P)

/-- Rule K2: the pad between positions i < l is value v of the stream for l of i's dealing 1, with the use part and the
step. Position i adds the pad and position l subtracts it. This function gives what position `h` adds for the pair
`y`, of which `h` is one position. -/
def padAt (F : Faults) (s : Sid P A) (st : Step) (key : ℕ → ℕ → A) (h v : ℕ) (y : ℕ × ℕ) : A :=
  if F .padBothAdd || decide (h = y.1) then c.strm s 1 y.1 y.2 (key y.1 y.2) (padUse F st v)
  else - c.strm s 1 y.1 y.2 (key y.1 y.2) (padUse F st v)

/-- Rule K1: each position `h` of the group sends the king its point of v. The point is multiplied by the Lagrange weight
of `h` at 0 over the positions of the group. The part also adds one pad for each other position of the group. The
result lists the parts of `h` toward king `k`, one for each value of `k`. -/
def partVals (F : Faults) (s : Sid P A) (st : Step) (ds : List ℕ) (k h : ℕ) (xs : List A) (key : ℕ → ℕ → A) :
    List A :=
  (kingVals ds xs.length k).map fun v =>
    (if F .partNoWeight then 1 else c.I.w (groupIn F s.f ds k) h 0) • xs.getD v 0 +
      if F .partNoPads then 0 else ((padPairs F s.f ds k h).map (c.padAt F s st key h v)).sum

end Ctx

end Gyre.Async
