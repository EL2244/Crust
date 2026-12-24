import Rust.MoulinMajorityFull.Types.PackedDeal
import Rust.MoulinMajorityFull.Types.PackedShape
import Rust.MoulinMajorityFull.Types.PackedSizes
import Rust.Std.SpecFuns
/-! # The shape and the deals of a packed batch in the code and in the game

A packed batch is a task t of the game with k ≠ 0 slots. The code holds its parties as points: S in rising order, and
the signers as the first w of them. ShapeIs, SizesIs and DealsIs say that Shape, PackedSizes and PackedDeals
(shape.rs, sizes.rs and deal.rs in packed) hold the game's counts for t. SumsIs says that a Layout of packed/sums.rs
holds one field of one deal, with the two tables that Layout::new fills, which are stated here on lists of numbers.
The game's plain deal, kept deal and covers are the code's working deal, output deal and full-degree masks. -/
open MoulinMajority MoulinMajority.Check MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open MoulinMajority MoulinMajority.Packed Finset
variable {G : Setup}

/-- The code's shape holds the points of S, f, k and the number of signers of the task t. -/
structure ShapeIs (s : packed.shape.Shape) (t : MoulinMajority.Task G) : Prop where
  (parties : s.parties.val.map (·.val) = (holders t false).map G.point)
  (f : s.f.val = t.f)
  (k : s.k.val = t.slots)
  (w : s.w.val = #t.signers)

structure SizesIs (z : packed.sizes.PackedSizes) (t : MoulinMajority.Task G) : Prop where
  (c : z.c.val = polysPerUnit t)
  (groups : z.groups.val = attemptGroups t)
  (polynomials : z.polynomials.val = polysPerVector t)
  (cx : z.cx.val = 11 * polysPerUnit t * t.candidates)
  (signs : z.signs.val = roots t)
  (masks : z.masks.val = 3 * polysPerVector t + 1929 * attemptGroups t)
  (products : z.products.val = (plan t).products)

/-- The receivers that are open in dealing g: all but degree + 1 of them, taken in a cycle from place g of the list on. -/
def openN (listed : List ℕ) (degree g : ℕ) : List ℕ := (listed.rotate g).take (listed.length - degree - 1)
/-- The receivers that a dealer corrects in dealing g: all open ones if the dealer is no receiver, the other open ones if
it is open, and else all open ones but the first. -/
def toldN (listed : List ℕ) (degree dealer g : ℕ) : List ℕ := let O := openN listed degree g
  if dealer ∉ listed then O else if dealer ∈ O then O.erase dealer else O.tail
/-- The number of dealings that give count values at width outputs each, or 0 at width 0. -/
def dealingsN (width count : ℕ) : ℕ := if width = 0 then 0 else ceilDiv count width
/-- The number of dealings in turn g0 among r receivers, which are g0, g0 + r and so on, below dealings. -/
def turnsN (r dealings g0 : ℕ) : ℕ := if dealings ≤ g0 then 0 else ceilDiv (dealings - g0) r
/-- Whether dealer i corrects receiver j in the dealings of turn g0, at place (d g0 + i) r + j for d dealers and r
receivers. -/
def tellingN (dealers listed : List ℕ) (degree : ℕ) : List Bool := let d := dealers.length; let r := listed.length
  (List.range (r * d * r)).map fun x => decide (listed.getD (x % r) 0 ∈ toldN listed degree (dealers.getD (x / r % d) 0) (x / r / d))
/-- The number of corrections that the dealer at place i sends for the receiver at place j, over all dealings. -/
def tellsN (dealers listed : List ℕ) (degree dealings i j : ℕ) : ℕ :=
  ((List.range listed.length).map fun g0 => if listed.getD j 0 ∈ toldN listed degree (dealers.getD i 0) g0 then
    turnsN listed.length dealings g0 else 0).sum
/-- The place of dealer i's first correction for receiver j among the corrections of all dealers, at place (r + 1) i + j
for r receivers. At j = r it is the place past the dealer's last correction. -/
def startsN (dealers listed : List ℕ) (degree dealings : ℕ) : List ℕ := let r := listed.length
  (List.range ((r + 1) * dealers.length)).map fun x => let i := x / (r + 1); let j := x % (r + 1)
    ((List.range i).map fun a => ((List.range r).map fun b => tellsN dealers listed degree dealings a b).sum).sum +
      ((List.range j).map fun b => tellsN dealers listed degree dealings i b).sum

/-- The layout L holds one field of a deal: the dealers ds and the receivers ss by point, the degree, the width, the count
and the two tables. -/
structure SumsIs (L : packed.sums.Layout) (ds ss : List ℕ) (dg wd ct : ℕ) : Prop where
  (dealers : L.dealers.val.map (·.val) = ds)
  (parties : L.parties.val.map (·.val) = ss)
  (degree : L.degree.val = dg)
  (width : L.width.val = wd)
  (count : L.count.val = ct)
  (telling : L.telling.val = tellingN ds ss dg)
  (starts : L.starts.val.map (·.val) = startsN ds ss dg (dealingsN wd ct))

/-- The points of S, in order. -/
def sPts (t : MoulinMajority.Task G) : List ℕ := (holders t false).map G.point
/-- The points of the signers, in order. -/
def wPts (t : MoulinMajority.Task G) : List ℕ := (holders t true).map G.point
/-- The number of covers dealt: all outputs of the dealings of mixing and tied covers, and one for each opening of rounds
3 to 11 under a cover whose slots hold 0. -/
def coverCount (t : MoulinMajority.Task G) : ℕ := Packed.width t * (mixing t + tied t) + start t 12

/-- The code's deals are those of the task t, each dealt by all m parties of S with m - f outputs a dealing: the plain
deal to S at degree f + k - 1, the kept deal to the signers at degree f in both fields, and the covers to S at degree
m - 1. The further counts are the game's. -/
structure DealsIs (x : packed.deal.PackedDeals) (t : MoulinMajority.Task G) : Prop where
  (parties : x.parties.val.map (·.val) = sPts t)
  (plain : SumsIs x.plain (sPts t) (sPts t) (deg t) (Packed.width t) (count t false).1)
  (kept : SumsIs x.kept (sPts t) (wPts t) t.f (Packed.width t) (count t true).1)
  (kept_q : SumsIs x.kept_q (sPts t) (wPts t) t.f (Packed.width t) (count t true).2)
  (covers : SumsIs x.covers (sPts t) (sPts t) (#t.parties - 1) (Packed.width t) (coverCount t))
  (k : x.k.val = t.slots)
  (width : x.width.val = Packed.width t)
  (mixing : x.mixing.val = Packed.mixing t)
  (tied : x.tied.val = Packed.tied t)
  (cx : x.cx.val = 11 * polysPerUnit t * t.candidates)
  (signs : x.signs.val = roots t)
  (attempts : x.attempts.val = t.attempts)
end Refine.MoulinMajorityFull.Packed
