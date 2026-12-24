import Gyre.Async.Statement.Model.Parameters
/-! # Dealings: rules D1 to D7, D12 and the tests of D14 and D16 as functions

This module defines how an honest dealer builds its points, items, leaves, totals and header from its keys. It also
defines how a member tests a key and item, a stub, a leaf, or a key with a total, and which dealings a DEAL counts.

The keys are an honest dealer's only random choice. The adversary's action names them, so the claims hold for each
choice of keys.

`prev` holds the shapes of the DEALs before the dealing, so the dealing's number b is the length of `prev` plus 1. The
functions read `prev` from the header. The acts of `Gyre.Async.Statement.Acts.Dealing` compare it with the DEALs that
the tester holds. -/

namespace Gyre.Async

namespace Flag
/-- Rule D7 accepts a stub only if it leads to root_l on the names sid, b, i, l and h. This flag drops the test of these
names. -/
def leafAnyName : Flag := ⟨1⟩
/-- Under rule D12, a dealing counts if the threshold T of members (code name `t`) say done on it. This flag counts a
dealing when only f members say done. -/
def countShort : Flag := ⟨2⟩
/-- Rule D7 accepts a stub only if it leads from h's place to root_l. This flag drops the test of the path. -/
def leafAnyPath : Flag := ⟨2315⟩
/-- Rule D7 passes a key and item only if their leaves and key hash give root_l. This flag drops that test where a member
tests what the dealer sent it. -/
def goodAnyRoot : Flag := ⟨2316⟩
/-- Rule D7 passes a key and item only if two conditions hold:
- The polynomials of the ends have degree f or less.
- The points of l give their values at l.

This flag drops these tests where a member tests what the dealer sent it. -/
def goodOffPolys : Flag := ⟨2317⟩
/-- Rule D7 passes a key and item only if the polynomials of the ends meet at 0. This flag drops that test where a member
tests what the dealer sent it. -/
def goodAnyProduct : Flag := ⟨2318⟩
/-- Under rule D12, a dealing counts if every member says good on it. This flag counts a dealing when only f + 1 members
say good. -/
def countSomeGood : Flag := ⟨2319⟩
/-- Under rule D14, a rebuild reads f + 1 valid leaves of l from distinct positions. A complaint holds as many stubs. This
flag drops the test that the positions are distinct, in both places. -/
def leavesRepeat : Flag := ⟨2415⟩
/-- Under rule R6, a statement counts only for the sid, dealing, dealer, header and digest that it names. This flag drops
the test of the dealing's number. It drops the test both on the statement and on the header that the statement names. -/
def stmtAnyDealing : Flag := ⟨3503⟩
/-- Under rule D14, a rebuild reads f + 1 valid leaves of l. A complaint holds exactly f + 1 valid stubs. This flag uses f
in place of f + 1 in both places. -/
def leavesFew : Flag := ⟨3820⟩
/-- Rule D7 passes a key and item only if N consists of f members other than i. This flag drops that test where a member
tests what the dealer sent it. -/
def goodAnyN : Flag := ⟨3821⟩
/-- Rule D7 passes a key and item only if they have the lengths that the plan gives. This flag drops that test where a
member tests what the dealer sent it. -/
def goodAnyLength : Flag := ⟨3822⟩
/-- Under rule D12, a dealing counts on a header if every member says good on it or if the threshold T of members say done
on it. This flag counts a good or a done at the dealer's place, whichever header it names. -/
def countAnyHeader : Flag := ⟨3823⟩
/-- Rule D7 passes a key and item only if the polynomials of the ends have degree f or less. This flag affects the places
where a member tests what the dealer sent it. There it reads a list in the header's field `shown` of any length as the
values of a polynomial at 0, 1 and onward. -/
def goodAnyDegree : Flag := ⟨3810⟩
/-- Box P reads the forms at one place: at 0 for a dealer, and at its own position for any other prover. This flag lets a
dealer's ends meet at its own position as well as at 0. It applies where a member tests what the dealer sent it. -/
def dealerAtPosition : Flag := ⟨3967⟩
/-- Rule D7 accepts a leaf only if the weighted sum of its slice equals the value of the total at h. This flag drops that
test. -/
def leafAnyTotal : Flag := ⟨5101⟩
/-- Rule D7 passes a key and item only if two conditions hold:
- The item's total is rooted and agrees with k_l(0) at l.
- Σ has degree f or less.

This flag drops these tests where a member tests what the dealer sent it. -/
def goodAnyTotal : Flag := ⟨5102⟩
end Flag

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

/-- The positions i + 1 to i + k, counted cyclically among the positions 1 to n. -/
def after (n i k : ℕ) : List ℕ := (List.range k).map fun x => (i + x) % n + 1

/-- The members after i in cyclic position order, without i (rule D3). -/
def Sid.cyc (s : Sid P A) (i : ℕ) : List ℕ := (after s.n i (s.n - 1)).filter fun l => decide (l ∈ s.members)

/-- Marks the values on which items are 0 for the first member after i, cyclically, outside N (rule D3). These are χ and
the masks. Such values have f + 1 stream positions, while a share or opening has f. -/
def Val.free : Val → Bool
  | .a _ | .mask _ => true
  | _ => false

/-- What a statement says at the place of dealer i, if anything (rule D8). -/
def Stmt.on (st : Stmt P A) (i : ℕ) : Option (Say P A) := (st.about[i - 1]?).join

/-- Whether the statement says good at the place of dealer i and on the header `H` (rule D8). -/
def Stmt.goodOn (st : Stmt P A) (i : ℕ) (H : Header P A) : Bool := (st.on i).any fun x => decide (x.hd = H) && x.good

/-- Whether the statement says done at the place of dealer i and on the header `H` (rules D8 and D11). -/
def Stmt.doneOn (st : Stmt P A) (i : ℕ) (H : Header P A) : Bool := (st.on i).any fun x => decide (x.hd = H) && x.done

/-- Whether N consists of f members other than i (rule D7). The model accepts N in any order. -/
def nOk (s : Sid P A) (i : ℕ) (N : List ℕ) : Bool := memberSet s N && decide (N.length = s.f ∧ i ∉ N)

/-- The first member after i, cyclically, that is outside N (rule D3). It is 0 if there is no such member. -/
def nextOut (s : Sid P A) (i : ℕ) (N : List ℕ) : ℕ := ((s.cyc i).find? fun l => decide (l ∉ N)).getD 0

namespace Ctx

variable (c : Ctx K A P)

/-- The value at x of the polynomial whose values at 0 to f are the elements of `g`. A missing element counts as 0. -/
def evalAt (f : ℕ) (g : List A) (x : ℕ) : A := c.I.interp (List.range (f + 1)) (fun y => g.getD y 0) x

/-- The positions at which l's item value of v is 0 and not sent, so that their points of v are their stream values (rule
D3). These positions are N, together with the next member outside N when v is free. -/
def strPositions (s : Sid P A) (i : ℕ) (N : List ℕ) (v : Val) : List ℕ := if v.free then N ++ [nextOut s i N] else N

/-- The values whose points go into the item of position l (rule D3). These are the values of the layout for which l is
not a stream position. -/
def itemVals (s : Sid P A) (i : ℕ) (prev : List Shape) (N : List ℕ) (l : ℕ) : List Val :=
  (c.layout s prev).filter fun v => decide (l ∉ strPositions s i N v)

/-- The key k_l, taken from a dealer's list of keys, which has one element per position (rule D2). It is empty if the list
has no element for l. -/
def keyOf (keys : List (List A)) (l : ℕ) : List A := keys.getD (l - 1) []

/-- A stream value for l (rule D2). It hashes sid, b, i, l, k_l(0), a use (point or part) and an index. -/
def stream (s : Sid P A) (b i l : ℕ) (key : List A) (u : Use) : A := c.strm s b i l (key.headD 0) u

/-- The stream value of l for the dealt value v under the dealer's keys (rule D3). The dealing's number is the length of
`prev` plus 1. -/
def strPt (s : Sid P A) (i : ℕ) (prev : List Shape) (keys : List (List A)) (v : Val) (l : ℕ) : A :=
  c.stream s (prev.length + 1) i l (keyOf keys l) (.point v)

/-- The value at x of a free value, that is χ or a mask. The stream points at its f + 1 stream positions fix this value. -/
def freePt (s : Sid P A) (i : ℕ) (prev : List Shape) (N : List ℕ) (keys : List (List A)) (v : Val) (x : ℕ) : A :=
  c.I.interp (strPositions s i N v) (c.strPt s i prev keys v) x

/-- The value at 0 of each dealt value, for a dealer with the shares and openings `sh` (rule D1). For a free value, it is
the value at 0 that the stream points fix. -/
def dealTot (s : Sid P A) (i : ℕ) (prev : List Shape) (N : List ℕ) (keys : List (List A)) (sh : Share A) : Val → A
  | .share k => (sh.getD k 0).1
  | .opn k => (sh.getD k 0).2
  | v => c.freePt s i prev N keys v 0

/-- The value at x of each dealt polynomial (rule D1). All dealt polynomials are fresh and have degree f. A free value is
fixed by its f + 1 stream points. Any other value is fixed by its value at 0 and by the stream points at the positions
of N. -/
def dealPt (s : Sid P A) (i : ℕ) (prev : List Shape) (N : List ℕ) (keys : List (List A)) (sh : Share A) (v : Val)
    (x : ℕ) : A :=
  if v.free then c.freePt s i prev N keys v x
  else c.I.interp (0 :: N) (fun y => if y = 0 then c.dealTot s i prev N keys sh v else c.strPt s i prev keys v y) x

/-- The item of l (rule D3). Rule D3 makes l's point equal to its stream value plus the value at its place in l's item.
The item lists, for each value that is sent, the point minus the stream value. -/
def mkItem (s : Sid P A) (i : ℕ) (prev : List Shape) (N : List ℕ) (keys : List (List A)) (sh : Share A) (l : ℕ) :
    List A :=
  (c.itemVals s i prev N l).map fun v => c.dealPt s i prev N keys sh v l - c.strPt s i prev keys v l

/-- The value of l's item at the place of v (rule D3). Item values are 0 and are not sent in two cases:
- at the positions of N;
- on χ and the masks, at the first member after i, cyclically, outside N. -/
def itemAt (s : Sid P A) (i : ℕ) (prev : List Shape) (N : List ℕ) (l : ℕ) (item : List A) (v : Val) : A :=
  if l ∈ strPositions s i N v then 0 else item.getD ((c.itemVals s i prev N l).idxOf v) 0

/-- The columns of the values x (rule D4). Points, stream values and items all take these columns. An empty place in a
column counts as 0. -/
def colVals (s : Sid P A) (prev : List Shape) (x : Val → A) : List (List A) :=
  (c.cols s prev).map (·.map (·.elim 0 x))

/-- The slice at h, which holds the values of the columns at h (rule D4). An item's slice holds 0 at each column that is
not sent. The specification omits these columns, which count as 0 in sums. -/
def slice (s : Sid P A) (prev : List Shape) (x : Val → A) (h : ℕ) : List A := (c.colVals s prev x).map (evalCol · h)

/-- The sum of the elements of `xs`, where the element at place u is weighted by `W u`. -/
def weighCols (W : ℕ → A →ₗ[K] A) (xs : List A) : A := (xs.zipIdx.map fun y => W y.2 y.1).sum

/-- The total of points, stream values or an item (rule D5). It is the weighted sum of their columns and has degree f over
K. The result lists its f + 1 coefficients. -/
def total (W : ℕ → A →ₗ[K] A) (s : Sid P A) (prev : List Shape) (x : Val → A) : List A :=
  (List.range (s.f + 1)).map fun g => weighCols W ((c.colVals s prev x).map (·.getD g 0))

/-- The key hash of l, which hashes sid, b, i, l and k_l(0) (rule D2). -/
def keyLeaf (s : Sid P A) (b i l : ℕ) (k : A) : Leaf P A := ⟨s, b, i, l, 0, k, []⟩

/-- The hash of the total of l's item, on the names sid, b, i and l (rule D5). The leaf takes the place n + 1. -/
def totLeaf (s : Sid P A) (b i l : ℕ) (tot : List A) : Leaf P A := ⟨s, b, i, l, s.n + 1, 0, tot⟩

/-- Leaf h of l, built from l's key and item (rule D4). It holds the key polynomial's value at h and the item's slice at
h. -/
def mkLeaf (s : Sid P A) (i : ℕ) (prev : List Shape) (N : List ℕ) (l : ℕ) (key item : List A) (h : ℕ) : Leaf P A :=
  ⟨s, prev.length + 1, i, l, h, c.evalAt s.f key h, c.slice s prev (c.itemAt s i prev N l item) h⟩

/-- The leaves under root_l (rule D4). root_l hashes the Merkle root of the members' leaves, in position order, together
with the key hash. This list holds the members' leaves in position order, followed by the key hash. -/
def mkRoot (s : Sid P A) (i : ℕ) (prev : List Shape) (N : List ℕ) (l : ℕ) (key item : List A) : List (Leaf P A) :=
  s.members.map (c.mkLeaf s i prev N l key item) ++ [keyLeaf s (prev.length + 1) i l (key.headD 0)]

/-- The header of an honest dealer (rules D5 and D6).
- The root of each position that is i or not a member is empty.
- By bytes A3, the tree of totals has all-zero digests at i and at empty items. The model renders these as a total's
hash toward position 0.
- The header shows the values at 0 to f of the three forms and of Σ. Σ is the polynomial whose value at each position
is the score of the total of its points. -/
def mkHeader (s : Sid P A) (i : ℕ) (prev : List Shape) (N : List ℕ) (keys : List (List A)) (sh : Share A) :
    Header P A :=
  let ro := s.positions.map fun l => if l ∈ s.members ∧ l ≠ i then
    c.mkRoot s i prev N l (keyOf keys l) (c.mkItem s i prev N keys sh l) else []
  let W := c.colW s i prev N ro
  let roots := ro ++ [s.members.map fun l =>
    if l = i ∨ c.itemVals s i prev N l = [] then totLeaf s (prev.length + 1) i 0 [] else
      totLeaf s (prev.length + 1) i l (c.total W s prev (c.itemAt s i prev N l (c.mkItem s i prev N keys sh l)))]
  let ms := c.masked s i prev N roots (c.dealTot s i prev N keys sh)
  ⟨prev, N, roots, ms, ((List.range 3).map fun k => (List.range (s.f + 1)).map fun x =>
    (c.forms s i prev N roots ms k).ev fun v => c.dealPt s i prev N keys sh v x) ++
      [(List.range (s.f + 1)).map fun x =>
        weighted (c.coefW s i prev N roots) (c.total W s prev fun v => c.dealPt s i prev N keys sh v x)]⟩

/-- The point of position l for the value v, computed from l's key and item under the header `H` (rule D3). It is the
stream value plus the item's value at the place of v. -/
def ptFrom (s : Sid P A) (i : ℕ) (H : Header P A) (l : ℕ) (key item : List A) (v : Val) : A :=
  c.stream s H.b i l key (.point v) + c.itemAt s i H.prev H.N l item v

/-- The leaves of root_l in a header. The result is empty if the header has no root for l. -/
def rootOf (H : Header P A) (l : ℕ) : List (Leaf P A) := H.roots.getD (l - 1) []

/-- The leaf at h's place under root_l, where the members stand in position order (rule D7). Only members have a place. -/
def leafAt (s : Sid P A) (H : Header P A) (l h : ℕ) : Option (Leaf P A) :=
  if h ∈ s.members then (rootOf H l)[s.members.idxOf h]? else none

/-- The weights of the columns under a header (rule D5). The first call hashes the roots of the positions and not the root
of the totals. -/
def weighs (s : Sid P A) (i : ℕ) (H : Header P A) : ℕ → A →ₗ[K] A := c.colW s i H.prev H.N (H.roots.take s.n)

/-- The score of a total under a header, which is the weighted sum of its coefficients (rule D5). -/
def score (s : Sid P A) (i : ℕ) (H : Header P A) (tot : List A) : A := weighted (c.coefW s i H.prev H.N H.roots) tot

/-- The rooted total of l, if there is one with f + 1 coefficients (rule D7). If N and the plan make l's item empty, the
rooted total is 0. Otherwise, a total is rooted exactly if its hash has a path at l's place to the root of the totals. -/
def totalAt (s : Sid P A) (i : ℕ) (H : Header P A) (l : ℕ) : Option (List A) :=
  if c.itemVals s i H.prev H.N l = [] then some (List.replicate (s.f + 1) 0)
  else (((H.roots.getD s.n [])[s.members.idxOf l]?).filter fun lf =>
    decide (lf = totLeaf s H.b i l lf.frag ∧ lf.frag.length = s.f + 1)).map (·.frag)

/-- Whether a value k and l's rooted total agree at l (rule D7). Two conditions must hold:
- k must give the key hash in which valid stubs of l end.
- The score of the rooted total plus the score of the total of k's stream must equal Σ(l).

The model adds the two scores, since a score is additive. -/
def agree (s : Sid P A) (i : ℕ) (H : Header P A) (l : ℕ) (k : A) : Bool :=
  decide ((rootOf H l)[s.m]? = some (keyLeaf s H.b i l k)) && (c.totalAt s i H l).any fun tot =>
    decide (c.score s i H tot + c.score s i H (c.total (c.weighs s i H) s H.prev fun v =>
      c.stream s H.b i l [k] (.point v)) = c.evalAt s.f (H.shown.getD 3 []) l)

/-- Whether the item's total is rooted and agrees with k_l(0) at l, and Σ has degree f or less (rule D7). -/
def totalOk (s : Sid P A) (i : ℕ) (H : Header P A) (l : ℕ) (key item : List A) : Bool :=
  decide (c.totalAt s i H l = some (c.total (c.weighs s i H) s H.prev (c.itemAt s i H.prev H.N l item)) ∧
    (H.shown.getD 3 []).length = s.f + 1) && c.agree s i H l (key.headD 0)

/-- Rule D7: the key `key` and item `item` pass for position `l` of dealer `i` under header `H`. The test holds only if
all of the following hold:
- `l` is a member other than `i`.
- The key has `f + 1` values and the item has the plan's length (`itemVals`).
- `H.N` names `f` members other than `i` (`nOk`).
- The item's total is rooted and agrees with the key at `l` (`totalOk`).
- The header's root for `l` equals the root that the key and item give (`mkRoot`).
- Each of the three polynomials that the header shows has `f + 1` coefficients, so degree `f` or less.
- The value of each such polynomial at `l` equals the value that the points of `l` give (`ptFrom`).
- The values at 0 of the first two polynomials multiply to the value at 0 of the third.

A dealing with no proof has ends of 0, and its header must show them. Only members other than `i` have a root (rule
D6). -/
def pass (s : Sid P A) (i : ℕ) (H : Header P A) (l : ℕ) (key item : List A) : Bool :=
  c.totalOk s i H l key item &&
  decide (l ≠ i ∧ l ∈ s.members ∧ key.length = s.f + 1 ∧ item.length = (c.itemVals s i H.prev H.N l).length) &&
  nOk s i H.N && decide (rootOf H l = c.mkRoot s i H.prev H.N l key item) &&
  (List.range 3).all (fun k => decide ((H.shown.getD k []).length = s.f + 1 ∧
    c.evalAt s.f (H.shown.getD k []) l =
      (c.forms s i H.prev H.N H.roots H.masked k).ev (c.ptFrom s i H l key item))) &&
  decide ((H.shown.getD 0 []).headD 0 * (H.shown.getD 1 []).headD 0 = (H.shown.getD 2 []).headD 0)

/-- Rule D7 with flags. With all flags off it makes the same tests as `pass`. Each of the following flags drops one test:
- `goodAnyTotal` drops the test of the total.
- `goodAnyLength` drops the tests of the lengths of key and item.
- `goodAnyN` drops the test of `N`.
- `goodAnyRoot` drops the test of the root.
- `goodOffPolys` drops the tests of the three shown polynomials.
- `goodAnyDegree` drops their degree bound and evaluates each polynomial at its full length.
- `goodAnyProduct` drops the product test.

The flag `dealerAtPosition` does not drop a test. It also accepts the product test when it holds at the dealer's
position `i` rather than at 0. -/
def passLoose (F : Faults) (s : Sid P A) (i : ℕ) (H : Header P A) (l : ℕ) (key item : List A) : Bool :=
  (F .goodAnyTotal || c.totalOk s i H l key item) &&
  (if F .goodAnyLength then decide (l ≠ i ∧ l ∈ s.members) else
    decide (l ≠ i ∧ l ∈ s.members ∧ key.length = s.f + 1 ∧ item.length = (c.itemVals s i H.prev H.N l).length)) &&
  (F .goodAnyN || nOk s i H.N) && (F .goodAnyRoot || decide (rootOf H l = c.mkRoot s i H.prev H.N l key item)) &&
  (F .goodOffPolys || (List.range 3).all fun k =>
    if F .goodAnyDegree then decide (c.evalAt ((H.shown.getD k []).length - 1) (H.shown.getD k []) l =
      (c.forms s i H.prev H.N H.roots H.masked k).ev (c.ptFrom s i H l key item))
    else decide ((H.shown.getD k []).length = s.f + 1 ∧ c.evalAt s.f (H.shown.getD k []) l =
      (c.forms s i H.prev H.N H.roots H.masked k).ev (c.ptFrom s i H l key item))) &&
  (F .goodAnyProduct ||
    decide ((H.shown.getD 0 []).headD 0 * (H.shown.getD 1 []).headD 0 = (H.shown.getD 2 []).headD 0) ||
    F .dealerAtPosition && decide (c.evalAt s.f (H.shown.getD 0 []) i * c.evalAt s.f (H.shown.getD 1 []) i =
      c.evalAt s.f (H.shown.getD 2 []) i))

theorem passLoose_none (s : Sid P A) (i : ℕ) (H : Header P A) (l : ℕ) (key item : List A) :
    c.passLoose Faults.none s i H l key item = c.pass s i H l key item := by
  simp only [passLoose, pass, Faults.none, Bool.false_or, Bool.false_eq_true, if_false, Bool.false_and, Bool.or_false]

/-- Rule D7: a stub holds the key's value at `h`, the hash of a slice, and a path that ends in a key hash. The stub `lf`
of member `h` for position `l` is valid if all of the following hold:
- `l` is a member other than `i` and `h` is a member.
- The header leads from the place of `h` to the root of `l` through this stub (`leafAt`).
- The stub names the session, the dealing number `H.b`, dealer `i`, `l` and `h`.

Only members other than `i` have a root (rule D6), and only members have a place. The flag `leafAnyPath` drops the
path test, and the flag `leafAnyName` drops the name test. -/
def stubOk (F : Faults) (s : Sid P A) (i : ℕ) (H : Header P A) (l h : ℕ) (lf : Leaf P A) : Bool :=
  decide (l ∈ s.members ∧ l ≠ i ∧ h ∈ s.members) && (F .leafAnyPath || decide (leafAt s H l h = some lf)) &&
  (F .leafAnyName || decide (lf.sid = s ∧ lf.b = H.b ∧ lf.i = i ∧ lf.l = l ∧ lf.h = h))

/-- Rules D4 and D7: the slice `xs` of the item of position `l` has the plan's lengths. It has one entry for each column.
It has 0 at each column that holds no value whose positions (`strPositions`) leave out `l`. -/
def sliceOk (s : Sid P A) (i : ℕ) (H : Header P A) (l : ℕ) (xs : List A) : Bool :=
  decide (xs.length = (c.cols s H.prev).length) && ((c.cols s H.prev).zip xs).all fun y =>
    (y.1.any fun v => v.any fun v => decide (l ∉ strPositions s i H.N v)) || decide (y.2 = 0)

/-- Rule D7: the leaf `lf` of member `h` for position `l` is valid if its stub is valid and its slice has the plan's
lengths. Its total must also be rooted, and the weighted sum of the slice must equal the total's value at `h`. The
flag `leafAnyTotal` drops the last equation but still requires a rooted total. -/
def leafOk (F : Faults) (s : Sid P A) (i : ℕ) (H : Header P A) (l h : ℕ) (lf : Leaf P A) : Bool :=
  stubOk F s i H l h lf && c.sliceOk s i H l lf.frag && (c.totalAt s i H l).any fun tot =>
    F .leafAnyTotal || decide (weighCols (c.weighs s i H) lf.frag = evalCol tot h)

/-- Rule D14: the leaves or stubs come from distinct positions, and there are exactly `f + 1` of them. The flag
`leavesRepeat` allows repeated positions. The flag `leavesFew` asks for `f` instead of `f + 1`. -/
def placesOk (F : Faults) (s : Sid P A) (lvs : List (Leaf P A)) : Bool :=
  (F .leavesRepeat || decide (lvs.map (·.h)).Nodup) && decide (lvs.length = if F .leavesFew then s.f else s.f + 1)

/-- Rule D14: the list holds `f + 1` valid leaves of `l` from distinct positions. -/
def leavesOk (F : Faults) (s : Sid P A) (i : ℕ) (H : Header P A) (l : ℕ) (lvs : List (Leaf P A)) : Bool :=
  placesOk F s lvs && lvs.all fun lf => c.leafOk F s i H l lf.h lf

/-- Rule D14: the list holds exactly `f + 1` valid stubs of `l` from distinct positions, and `l` has a rooted total. -/
def stubsOk (F : Faults) (s : Sid P A) (i : ℕ) (H : Header P A) (l : ℕ) (lvs : List (Leaf P A)) : Bool :=
  placesOk F s lvs && (lvs.all fun lf => stubOk F s i H l lf.h lf) && (c.totalAt s i H l).isSome

/-- The key that these leaves or stubs interpolate, given by its values at 0 to `f`. It interpolates the parts of the
leaves at their positions. -/
def keyFrom (s : Sid P A) (lvs : List (Leaf P A)) : List A :=
  (List.range (s.f + 1)).map fun x =>
    c.I.interp (lvs.map (·.h)) (fun h => ((lvs.find? fun lf => decide (lf.h = h)).map (·.part)).getD 0) x

/-- The value `v` that the slices `vec` at the positions `hs` give. The function finds the column that holds `v` and
interpolates the column's entries at `hs`. It then takes the coefficient at the place of `v` in that column. A value
in no column gives 0. Bytes A7: a rebuild or a decoding of relays drops the coefficients at fills. -/
def fromSlices (s : Sid P A) (prev : List Shape) (hs : List ℕ) (vec : ℕ → List A) (v : Val) : A :=
  (((c.cols s prev).zipIdx.find? fun y => decide (some v ∈ y.1)).map fun y =>
    c.I.coeff hs (fun h => (vec h).getD y.2 0) (y.1.idxOf (some v))).getD 0

/-- Rule D14: the item of position `l` that the member interpolates from these leaves. Each value of the item comes from
the slices of the leaves through `fromSlices`. -/
def itemFrom (s : Sid P A) (i : ℕ) (H : Header P A) (l : ℕ) (lvs : List (Leaf P A)) : List A :=
  (c.itemVals s i H.prev H.N l).map (c.fromSlices s H.prev (lvs.map (·.h)) fun h =>
    ((lvs.find? fun lf => decide (lf.h = h)).map (·.frag)).getD [])

/-- The key and item that these leaves give pass rule D7 for position `l`. No act makes this test. It names what a header
binds (`Ctx.passers`). -/
def rebuilds (s : Sid P A) (i : ℕ) (H : Header P A) (l : ℕ) (lvs : List (Leaf P A)) : Bool :=
  c.pass s i H l (c.keyFrom s lvs) (c.itemFrom s i H l lvs)

/-- The test of rule D14 on the header alone. The value at 0 of the key from these leaves or stubs must agree at `l` with
the rooted total of `l`. -/
def agreeOn (s : Sid P A) (i : ℕ) (H : Header P A) (l : ℕ) (lvs : List (Leaf P A)) : Bool :=
  c.agree s i H l ((c.keyFrom s lvs).headD 0)

/-- The number of members that have a statement in `sts` that passes the test `p`. -/
def sayers (s : Sid P A) (sts : Stmts P A) (p : Stmt P A → Bool) : ℕ :=
  (s.members.filter fun h => sts.any fun z => decide (z.1 = h) && p z.2).length

/-- Rule D12: the counted header of dealer `i` in DEAL `b`, if there is one. A dealing counts on a header if, by the
statements of the DEAL alone, either every member (`s.m`) says good on it, or `s.t` members (the threshold T) say done
on it. The header must carry the dealing's number `b`, as box D requires of every name, statement, stream, leaf, call
and DEAL. The result is the first header of `i` in the statements that passes. The following flags change the test:
- `stmtAnyDealing` drops the number test.
- `countSomeGood` asks for only `f + 1` members that say good.
- `countShort` asks for only `f` members that say done.
- `countAnyHeader` also counts good or done on any header of `i`. -/
def countedAt (F : Faults) (s : Sid P A) (b : ℕ) (sts : Stmts P A) (i : ℕ) : Option (Header P A) :=
  ((sts.filterMap fun z => z.2.on i).map (·.hd)).find? fun H => (F .stmtAnyDealing || decide (H.b = b)) &&
    (decide ((if F .countSomeGood then s.f + 1 else s.m) ≤
        sayers s sts fun st => F .countAnyHeader && (st.on i).any (·.good) || st.goodOn i H) ||
      decide ((if F .countShort then s.f else s.t) ≤
        sayers s sts fun st => F .countAnyHeader && (st.on i).any (·.done) || st.doneOn i H))

/-- Rules D12 and X1: the counted dealers of DEAL `b` in position order, each with its counted header. The list runs over
members only, since box D requires dealers to be members. -/
def counted (F : Faults) (s : Sid P A) (b : ℕ) (sts : Stmts P A) : List (ℕ × Header P A) :=
  s.members.filterMap fun i => (countedAt F s b sts i).map fun H => (i, H)

end Ctx

end Gyre.Async
