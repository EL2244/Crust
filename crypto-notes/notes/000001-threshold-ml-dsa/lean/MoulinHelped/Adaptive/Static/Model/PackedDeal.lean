-- Counterpart under static corruption: `MoulinHelped.Model.PackedDeal`.
import MoulinHelped.Adaptive.Static.Model.Task
/-! # Dealing in a packed batch

This file is the static model at a given set of corrupt parties (the class Bad). It claims nothing on falls.

All m parties of the batch deal. A value of the plain deal is a polynomial of degree d = f + k - 1 that holds k
secrets, one in each slot. A value of the kept deal has degree f among the holders. A cover has degree m - 1, and its slots hold 0 or a secret mask, in slots 1 to k - 1 plus an offset that the coordinator knows;
a cover for mixing holds the masks under the inverse of the mixing matrix. A dealer sends nothing to other parties: it tells the coordinator by how much its
polynomial misses the values of the pairwise streams, and the coordinator passes on one sum for each output. A party
numbers its points of a deal by place: the dealt values first, and then the polynomials that later replies give.

The model lets the coordinator hand a sum or a point to parties that an honest coordinator would leave out, which only
adds behaviour for the adversary.

Names against the specification: plain is a working value, kept an output value, cover a mask of full degree, tied the
unpacking masks, given a returned value, and roots the sources of signs. -/
open Moulin MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α : Type} (t : Task G)

/-- The degree f + k - 1 of a packed sharing. -/
def deg : ℕ := t.f + t.slots - 1
/-- The number of packed polynomials that hold 256 values. -/
def polysPerUnit : ℕ := ceilDiv 256 t.slots
/-- The number of groups of k attempts. -/
def attemptGroups : ℕ := ceilDiv t.attempts t.slots
/-- The number of packed polynomials of one vector over all nonce coordinates. -/
def polysPerVector : ℕ := 11 * polysPerUnit t * t.attempts
/-- The number m - f of outputs of one dealing. -/
def width : ℕ := #t.parties - t.f
/-- The number of packed random values whose squares open to give signs. -/
def roots : ℕ := 22 * polysPerVector t + 764 * attemptGroups t
/-- The evaluation point of slot s: 0, 129, 130 and so on. -/
def slotAt (s : ℕ) : ℕ := if s = 0 then 0 else 128 + s
/-- The number of dealings of masks for the Hadamard mixing. They come first in the plain deal. -/
def mixing : ℕ := polysPerUnit t * ceilDiv (11 * t.attempts) (width t)
/-- The number of dealings of covers whose slots hold kept values. They come first in the kept deal. -/
def tied : ℕ := ceilDiv (11 * polysPerUnit t * t.candidates + 242 * attemptGroups t) (width t)
/-- The place of polynomial p of the mixing masks and of its cover. -/
def mixAt (p : ℕ) : ℕ := let u := p / polysPerUnit t; width t * (polysPerUnit t * (u / width t) + p % polysPerUnit t) + u % width t
/-- The kept place of slot s of tied cover n. -/
def tieAt (n s : ℕ) : ℕ := width t * (t.slots * (n / width t) + s) + n % width t
/-- The first place after these in the plain (false) and the kept (true) deal. -/
def rest (b : Bool) : ℕ := width t * if b then t.slots * tied t else mixing t
/-- The number of openings in round n, from round 3 on, under covers whose slots hold 0. -/
def zeroed (n : ℕ) : ℕ := ([roots t, 3 * polysPerVector t + 764 * attemptGroups t] ++ [320, 352, 373, 75, 30, 15, 2].map (· * attemptGroups t)).getD (n - 3) 0
/-- The number of such openings before round n. -/
def start (n : ℕ) : ℕ := ∑ e ∈ Ico 3 n, zeroed t e
/-- The number of openings under mixing or tied covers that lead round 5 or 6. Those of round 11 follow the bits and are not counted here. -/
def ahead (n : ℕ) : ℕ := if n = 5 ∨ n = 6 then polysPerVector t else 0
/-- All openings of round n. -/
def openedIn (n : ℕ) : ℕ := ahead t n + zeroed t n + if n = 11 then 242 * attemptGroups t else 0
/-- The number of dealings of covers. -/
def coverDealings : ℕ := mixing t + tied t + ceilDiv (start t 12) (width t)
/-- The plan of the batch, with the number of products of the longer part of the check. -/
def plan : Plan := { t.plan with products := max (82 * polysPerVector t + 3457 * attemptGroups t + polysPerUnit t + 1) (2816 * t.attempts) }
/-- The number of dealt values of the plain (false) and the kept (true) deal. -/
def count (b : Bool) : ℕ × ℕ := if b then
  (rest t b + 2856 + 256 * t.attempts + 16 * (plan t).k1 + 16 * (plan t).k2 + t.macCount.1, 2816 * t.candidates + t.macCount.2 + 32)
  else (rest t b + start t 11 + 24, 0)
/-- The number of values mod P of deal b that reply n hands to a party. -/
def gives (b : Bool) (n : ℕ) : ℕ := if n = 2 then (count t b).1 else if b then (if n = 6 then t.slots * polysPerVector t else 0)
  else if n = 3 then 2 * roots t else if n ∈ Icc 4 10 then zeroed t n + if n = 5 then polysPerVector t else 0 else 0
/-- The first place that reply n fills. -/
def place (b : Bool) (n : ℕ) : ℕ := ∑ e ∈ range n, gives t b e

/-- The parties that get points of deal b: all parties for the plain deal, the holders for the kept deal. -/
def dealtTo (b : Bool) : List (Party G) := (if b then t.holders else t.parties).sort (· ≤ ·)
/-- The degree of a sharing in deal b. -/
def degree (b : Bool) : ℕ := if b then t.f else deg t
/-- The parties whose points of dealing g of deal b need a correction through the coordinator. -/
def openParties (b : Bool) (g : ℕ) : List (Party G) := ((dealtTo t b).rotate g).take ((dealtTo t b).length - degree t b - 1)
/-- The parties for which dealer i tells a correction in dealing g. -/
def toldParties (b : Bool) (i : Party G) (g : ℕ) : List (Party G) := let O := openParties t b g
  if i ∉ dealtTo t b then O else if i ∈ O then O.erase i else O.tail
variable (i : Party G) (o : PartyState G) (b : Bool)
/-- Dealer i's polynomials, one for each dealing, at the point x. -/
def poly (x : ℕ) : Vals := fun g =>
  MoulinMajority.through G.point ((dealtTo t b).toFinset.erase i \ (toldParties t b i g).toFinset) (fun j => nth ((o.streams j).1 (.point b)) g) x
/-- What dealer i tells the coordinator for party j. -/
def entry (j : Party G) : Vals := cut (ceilDiv (count t b).1 (width t), ceilDiv (count t b).2 (width t)) fun g =>
  if j ∈ toldParties t b i g then poly t i o b (G.point j) g - nth ((o.streams j).1 (.point b)) g else 0
/-- The extraction, on the values got j from the parties j of the batch. -/
def outputs (got : Party G → Vals) : Vals := fun n => ∑ j ∈ t.parties, (G.point j : Twin) ^ (n % width t) * got j (n / width t)
/-- Party i's points of dealt values and of values that the coordinator gave back as points. -/
def points : Vals := if i ∈ dealtTo t b then cut (place t b 11, (count t b).2) (o.received b i + cut (count t b)
  (outputs t fun j => if j = i then poly t i o b (G.point i) else nth ((o.streams j).2 (.point b)))) else 0
/-- Party i's point of a shared value. -/
def eval (x : Affine) : Fp := x fun b n => (points t i o b n).1
/-- The rounding masks mod P beside their partners mod q, with 2,816 places for each candidate. -/
def nonceMask : Vals := fun n => ((points t i o true (tieAt t (polysPerUnit t * (n / 256) + n % 256 % polysPerUnit t) (n % 256 / polysPerUnit t))).1, (points t i o true n).2)

/-- The Sylvester-Hadamard transform on the first 256 places of a unit, with the spare places as they are. -/
def mix [AddCommGroup α] [Module Fp α] (x : ℕ → α) (p : ℕ) : α :=
  if p < 256 then ∑ v ∈ range 256, (-1 : Fp) ^ Nonce.pop (p &&& v) 8 • x v else x p
/-- Its inverse. -/
def unmix [AddCommGroup α] [Module Fp α] (x : ℕ → α) (p : ℕ) : α := if p < 256 then (256 : Fp)⁻¹ • mix x p else x p
/-- The value that dealer i puts in slot s of cover dealing g. -/
def tie (g s : ℕ) : Fp :=
  if g < mixing t then unmix (fun p => (poly t i o false (slotAt (p / polysPerUnit t)) (g - g % polysPerUnit t + p % polysPerUnit t)).1) (polysPerUnit t * s + g % polysPerUnit t)
  else if g < mixing t + tied t then (poly t i o true 0 (t.slots * (g - mixing t) + s)).1 else 0
/-- Dealer i's covers at party j. Its own point is set so that slot 0 holds the right value. -/
def cover (j : Party G) : Vals := let z (j : Party G) : Vals := nth ((o.streams j).1 (.deal false))
  if j = i then (weightIn t.parties i)⁻¹ • (ofP (tie t i o · 0) - ∑ j ∈ t.parties.erase i, weightIn t.parties j • z j) else z j
/-- What dealer i tells the coordinator of its covers: by how much the other k - 1 slots miss their values. -/
def toldCovers : Vals := cut ((t.slots - 1) * coverDealings t, 0) (ofP fun n => let g := n / (t.slots - 1); let s := n % (t.slots - 1) + 1
  (MoulinMajority.through G.point t.parties (cover t i o) (slotAt s) g).1 - tie t i o g s)
/-- Party i's points of the covers. -/
def covers (n : ℕ) : Fp := (outputs t (fun j => if j = i then cover t i o i else nth ((o.streams j).2 (.deal false))) n).1
end MoulinHelped.Adaptive.Packed
