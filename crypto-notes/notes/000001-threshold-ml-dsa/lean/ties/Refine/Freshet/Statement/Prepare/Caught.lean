import Refine.Freshet.Statement.Prepare.Blame
/-!
# The preparation with a false dealer: what the tests catch

The dealer sends any bytes. The first claims say what a passed test gives: the scores of round 4, and the sums over the spares of
round 6, lie on polynomials. The next claims bound the chance that false values give such scores or sums, and that a false row passes
the decoder, for uniform weights and for values that are fixed before the weights. No claim shows that the digests of a run fix the
values before G gives the weights, and no claim counts the calls of G or the lists of parties among which a dealer can choose.

Limits.
* The bounds on sums and rows need the host's duty on seeds and salt (Blame). Under coins that its sender knows, a false row passes for sure.
* A list of f parties or fewer fits the slots whatever it holds, so the claims on spares have weight from f + 1 honest senders on. The
  scores of any f + 1 parties fit in the low row, and those of any e + 1 in the high row. At N = 4, 7 and 13 the N - f honest parties are
  e + 1, so there the bound on the high row has no case on honest parties alone.
* Examine reads the spares alone. No claim here speaks of kept lots, and a dealer whose false lots are all kept can pass. In a shape with
  no spares nobody is caught.
-/
noncomputable section
namespace Refine.Freshet.Prepare.Caught
open Aeneas Aeneas.Std Result Common Rust freshet Spec Classical Polynomial Blame
open scoped ENNReal
open Refine.RangeKeys.Code (Lengths)
open Refine.RangeKeys.Spec (Vals cut seedBytes inner robust)
open Refine.Nilas (byteList)
open freshet.prepare
variable (O : Oracles) (g : Group)

/-- One polynomial of degree at most d takes the values z at the first m slots and the values y at the parties of H. -/
def OnCurve (d m : ℕ) (H : List ℕ) (z y : ℕ → Fq) : Prop :=
  ∃ Q : Fq[X], Q.natDegree ≤ d ∧ (∀ u < m, Q.eval (slot u) = z u) ∧ ∀ l ∈ H, Q.eval (l : Fq) = y l
/-- The chance of E if each call of G for values mod q reads the same n uniform values. Each event below makes one such call, for its
weights. -/
def chance (n : ℕ) (E : Oracles → Prop) : ℝ≥0∞ :=
  (unif (Fin n → Fq)).toOuterMeasure {W | E { O with values := fun _ _ _ k => (List.ofFn W)[k]! }}

/-! ## The scores of round 4 -/
section
variable (sh : Shape) (sid : Bytes) (i : ℕ) (header : Bytes) (H : List ℕ) (v : ℕ → Vals)
/-- The 16 scores of the low points of the parties H lie on polynomials of degree f, and the 10 scores of their high points on
polynomials of degree e. Here v l holds the low points of l and then its high points. -/
def LowFit : Prop := ∀ r < 16, OnCurve g.s.f 0 H 0 fun l => (scores O g sh sid i header (v l))[r]!
def HighFit : Prop := ∀ r < 10, OnCurve g.s.degree 0 H 0 fun l => (scores O g sh sid i header (v l))[16 + r]!
end
/-- **Take.** A party that turns its verdict on dealer i to 0 holds points that passed the tests under the header of this front. -/
def Kept (x : Dealt) (i : ℕ) (front pc : Bytes) (r : Except Spec.Abort (ℕ × Dealt)) : Prop := let s := x.session
  x.verdicts[i - 1]! ≠ 0 → ∀ x', r = .ok (0, x') → ∃ z, receive O g s.shape s.sid i s.me (front.take g.headerLen) pc x.seeds[i - 1]! = .ok z ∧
    x'.held.low[i - 1]! = z.low ∧ x'.held.high[i - 1]! = z.high
/-- **Points that pass under one header have their scores on polynomials.** -/
def Agree : Prop := ∀ sh sid i header (H : List ℕ) (pc seed : ℕ → Bytes) (z : ℕ → Received),
  (∀ l ∈ H, receive O g sh sid i l header (pc l) (seed l) = .ok (z l)) → let v l := (z l).low ++ (z l).high
    (∀ l ∈ H, (z l).low.length = sh.low g ∧ (z l).high.length = sh.high g) ∧ LowFit O g sh sid i header H v ∧ HighFit O g sh sid i header H v
/-- **False points seldom give such scores.** If the points of H at one place, a mask among them, lie on no polynomial of the degree of
their row, the scores of this row fit with chance at most (2/q)^16 or (2/q)^10. The dealer may choose its polynomials after the weights. -/
def ScoresMiss : Prop := ∀ sh sid i header (H : List ℕ) (v : ℕ → Vals), (∀ l ∈ H, (v l).length = sh.low g + sh.high g) →
  let n := 16 * weightCount (sh.low g - 16) 128 + 10 * weightCount (sh.high g - 10) g.s.width
  ((∃ a < sh.low g, ¬ OnCurve g.s.f 0 H 0 fun l => (v l)[a]!) → chance O n (LowFit · g sh sid i header H v) ≤ (2 / q) ^ 16) ∧
  ((∃ a < sh.high g, ¬ OnCurve g.s.degree 0 H 0 fun l => (v l)[sh.low g + a]!) → chance O n (HighFit · g sh sid i header H v) ≤ (2 / q) ^ 10)

/-! ## The sums over the spares -/

/-- The lot that the decoded seed gives for spare m of the dealer at place k, and the values of all these lots at slot u. -/
def opened (j : Judging) (k m : ℕ) : Lot := let c := j.counted; let sh := c.dealt.shape; let i := c.dealers[k]!
  form O g sh c.dealt.sid i c.sorted[i - 1]!.spare[m]! (seedBytes (cut j.seeds (sh.opened * k + 17 * m) 17))
def atSlot (j : Judging) (k u : ℕ) : Vals :=
  (List.range j.counted.sorted[j.counted.dealers[k]! - 1]!.spare.length).flatMap fun m => (opened O g j k m).atSlot g.s u
/-- Both sums over the values z at the slots and over the points v of the parties H lie on polynomials of degree e. -/
def SumsFit (sh : Shape) (deal : Bytes) (i : ℕ) (H : List ℕ) (z v : ℕ → Vals) : Prop := ∀ r < 2,
  OnCurve g.s.degree g.s.slots H (fun u => (spotSums O g sh deal i (z u))[r]!) fun l => (spotSums O g sh deal i (v l))[r]!
/-- **Examine**, with the result e for any dealer at place k. -/
structure Fitted (j : Judging) (k : ℕ) (e : Examined) : Prop where
  /-- The third test. A dealer is caught, fails and is named if the decoded opening of a spare key lot is not the one that its seed gives. -/
  opens : let c := j.counted; let sh := c.dealt.shape; let i := c.dealers[k]!; let spare := c.sorted[i - 1]!.spare
    ∀ m < spare.length, spare[m]! < sh.keyLots → (opened O g j k m).vals ≠ cut j.seeds (sh.opened * k + 17 * (spare.length + m)) 17 →
      e.caught = true ∧ e.passes = false ∧ ∀ es, e ∈ es → i ∈ j.named es
  /-- The sums of all senders but the misfits lie on polynomials of degree e through the sums at the slots. -/
  fits : let c := j.counted; ∀ r < 2, OnCurve g.s.degree g.s.slots (j.senders.filter (· ∉ e.misfits))
    (fun u => (spotSums O g c.dealt.shape c.deal c.dealers[k]! (atSlot O g j k u))[r]!) fun l => (j.sums[j.senders.idxOf l]!)[2 * k + r]!
  /-- A dealer passes exactly if it is not caught and 2f senders are no misfits. -/
  passes : e.passes = true ↔ e.caught = false ∧ e.misfits.length + 2 * g.s.f ≤ j.senders.length
/-- The results of examine for all counted dealers, and the state and the results after the listed showings: sender, dealers, bytes. -/
def results (j : Judging) : List Examined := (List.range j.counted.dealers.length).map (j.examine O g)
def hearing (j : Judging) (L : List (ℕ × List ℕ × Bytes)) : Judging × List Examined :=
  L.foldl (fun r a => r.1.settle O g r.2 a.1 a.2.1 a.2.2) (j, results O g j)
/-- The parties H follow the protocol beside the coordinator c, their replies of round 6 are among the replies, and s gives their states. -/
def Replied (c : Checking) (req : Bytes) (replies : List Bytes) (H : List ℕ) (s : ℕ → Spared) : Prop :=
  ∀ l ∈ H, ∃ y out x, Facing O g y out c x ∧ me y = l ∧ Sends O g x req replies (s l)
/-- Each party of H that is a misfit of the dealer at place k has shown for it. -/
def Showed (j : Judging) (k : ℕ) (L : List (ℕ × List ℕ × Bytes)) (H : List ℕ) (s : ℕ → Spared) : Prop :=
  ∀ l ∈ H, l ∈ (j.examine O g k).misfits → ∃ D w, (l, D, w) ∈ L ∧ D.Sublist j.counted.dealers ∧ j.counted.dealers[k]! ∈ D ∧
    (s l).show O g (byteList D) = .ok w
/-- The points that l holds of the spares of the dealer at place k. -/
def heldBy (j : Judging) (k : ℕ) (s : ℕ → Spared) (l : ℕ) : Vals := let i := j.counted.dealers[k]!
  gather g (s l).earlier.held.high[i - 1]! j.counted.sorted[i - 1]!.spare
/-- The sums over the points that the parties H hold fit those at the slots. -/
def Holds (j : Judging) (k : ℕ) (H : List ℕ) (s : ℕ → Spared) : Prop :=
  SumsFit O g j.counted.dealt.shape j.counted.deal j.counted.dealers[k]! H (atSlot O g j k) (heldBy g j k s)
/-- **After the showings L**, with the results es. A dealer, honest or not, that still passes after each honest misfit has shown has the
sums over the points of all honest senders on polynomials of degree e through the slots of its opened spares. Other showings are any bytes. -/
def Sifted (j : Judging) (L : List (ℕ × List ℕ × Bytes)) (es : List Examined) : Prop :=
  ∀ c req replies H s, Opens O g c req replies j → Replied O g c req replies H s → ∀ k < j.counted.dealers.length, Showed O g j k L H s →
    es[k]!.passes = true → let n := g.s.width * c.shape.spares
      Holds O g j k H s ∧ (∀ u, (atSlot O g j k u).length = n) ∧ ∀ l ∈ H, (heldBy g j k s l).length = n
/-- **False points seldom give such sums.** If at one place no polynomial of degree e takes the values z at the slots and the points v
of H, both sums fit with chance at most (2/q)^2. -/
def SumsMiss : Prop := ∀ (sh : Shape) deal i (H : List ℕ) (z v : ℕ → Vals), let n := g.s.width * sh.spares
  (∀ u < g.s.slots, (z u).length = n) → (∀ l ∈ H, (v l).length = n) →
  (∃ a < n, ¬ OnCurve g.s.degree g.s.slots H (fun u => (z u)[a]!) fun l => (v l)[a]!) →
    chance O (2 * weightCount n g.s.width) (SumsFit · g sh deal i H z v) ≤ (2 / q) ^ 2

/-- **Expose**, on the strings W for the dealer at place k, with the state z after it. -/
structure Exposed (j : Judging) (k : ℕ) (W : List Bytes) (z : Judging) : Prop where
  /-- Beside the dealer, it names exactly the senders whose string has the length of a showing and does not stand. -/
  names : ∀ p ≠ j.counted.dealers[k]!, p ∈ z.counted.dealt.named ↔ p ∈ j.counted.dealt.named ∨ p ∈ j.came g W ∧ ¬ j.Stands O g k p W[p - 1]!
  /-- The part that an honest sender shows has this length and stands. -/
  stands : ∀ y out c x req replies s, Facing O g y out c x → Opens O g c req replies j → Sends O g x req replies s →
    Part O g j s j.counted.dealers[k]! W[me y - 1]! → me y ∈ j.came g W ∧ j.Stands O g k (me y) W[me y - 1]!
  /-- An honest dealer whose values are decoded is named only for its own string, if each sender's string of this length opens
  its root only to the points that it dealt. -/
  clears : ∀ y out c x req replies, Facing O g y out c x → Opens O g c req replies j → j.counted.dealers[k]! = me y → Decoded g j k y →
    (∀ l ∈ j.came g W, let spare := j.counted.sorted[me y - 1]!.spare
      ∀ v ∈ shown O g c.shape (pair c.sid (me y) l) (cut out.front (g.rootsAt + 48 * (l - 1)) 48) spare W[l - 1]!,
        v = gather g (y.dealing.highAt g (me y) l) spare) →
    me y ∈ z.counted.dealt.named → me y ∈ j.counted.dealt.named ∨ me y ∈ j.came g W ∧ ¬ j.Stands O g k (me y) W[me y - 1]!
  /-- Let distinct honest senders H show their parts. If they are more than f, the dealer is named or the sums over their points fit its
  slots. If they are N - f and fewer than 2f senders fit in examine, the dealer is named. Other strings are any bytes. -/
  catches : ∀ c req replies H s, Opens O g c req replies j → Replied O g c req replies H s → H.Nodup →
    (∀ l ∈ H, Part O g j (s l) j.counted.dealers[k]! W[l - 1]!) → let Named := j.counted.dealers[k]! ∈ z.counted.dealt.named
      (g.s.f < H.length → Named ∨ Holds O g j k H s) ∧ (g.s.t ≤ H.length → ¬ j.Fixed g (j.examine O g k) → Named)

/-! ## The decoder of rounds 6 and 8 -/

/-- **A false row passes both folds with chance at most 1/q^2.** -/
def FoldsMiss : Prop := ∀ seed (a b : Vals), a.length = b.length → a ≠ b → let n := a.length
  chance O (2 * n) (fun O => let w := coins O seed (2 * n); inner a (w.take n) = inner b (w.take n) ∧ inner a (w.drop n) = inner b (w.drop n)) ≤
    (1 / q) ^ 2
/-- **The decoder under uniform coins.** Let 2f + 1 of the senders x send the values of polynomials p of degree f, and let at most f send
other rows. Except with chance 1/q^2 for each false sender, the decoder gives the values at zero and names the false senders alone. -/
def Sifts : Prop := ∀ seed (x : List ℕ) (row : ℕ → Vals) (n : ℕ) (p : ℕ → Fq[X]), g.s.Rising x → (∀ l ∈ x, (row l).length = n) →
  (∀ k, (p k).natDegree ≤ g.s.f) → let wrong := x.filter fun l => row l ≠ (List.range n).map fun k => (p k).eval (l : Fq)
  wrong.length ≤ g.s.f → wrong.length + 2 * g.s.f < x.length →
    chance O (2 * n) (fun O => robust x (x.map row) g.s.f (coins O seed (2 * n)) ≠ some ((List.range n).map fun k => (p k).eval 0, wrong)) ≤
      wrong.length * (1 / q) ^ 2

/-! ## The claims -/

/-- **What passed tests give, in the specification.** -/
def Tests : Prop := ∀ O g, g.s.Ok → Lengths O.toRange → Agree O g ∧
  (∀ x : Dealt, x.Ok g → ∀ i front pc, Kept O g x i front pc (x.take O g i front pc)) ∧ ∀ j : Judging, j.Ok g →
    (∀ k < j.counted.dealers.length, Fitted O g j k (j.examine O g k)) ∧ ∀ L, Sifted O g j L (hearing O g j L).2
/-- **The chances, for uniform weights.** The bounds are about 2^-352 and 2^-220 for the scores, 2^-44 for the sums and 2^-46 for a false
row, which gives 2^-41 for 33 false senders. -/
def Chances : Prop := ∀ O g, g.s.Ok → ScoresMiss O g ∧ SumsMiss O g ∧ FoldsMiss O ∧ Sifts O g
/-- **The same tests on the crate's calls**, from states that keep their invariants, on the group of their session. By Judges in Prepare.Claims, the crate's named gives the
names on a list that matches. The host hears the showings in turn, from the
results of examine on, with no call of expose between them. -/
def OnCode : Prop := ∀ [X : Ext] O grp g, On X O grp g → Lengths O.toRange →
  (∀ x (i : Usize) (front pc : Slice U8), DealtGood g x → x.take grp i front pc ⦃ r x' => Kept O g (dealtOf x) i.val (bytes front.val)
    (bytes pc.val) (match r with | .Ok v => .ok (v.val, dealtOf x') | .Err e => .error e) ⦄) ∧
  ∀ j, JudgingGood g j → (checkingOf j.counted.dealt).Began g O →
    (∀ k : Usize, k.val < j.counted.dealers.val.length → j.examine grp k ⦃ e => Fitted O g (judgingOf j) k.val (examinedOf e) ⦄) ∧
    ∀ (es : Slice coordinator.Examined) (L : List (Usize × Slice U8 × Slice U8)), es.val.map examinedOf = results O g (judgingOf j) →
      (∀ e ∈ es.val, e.deal = j.counted.deal) → (∀ a ∈ L, a.2.1.val.length < 2 ^ 32) → L.foldlM (fun r a => r.1.settle grp r.2 a.1 a.2.1 a.2.2) (j, es) ⦃ r =>
        Sifted O g (judgingOf j) (L.map fun a => (a.1.val, nats a.2.1.val, bytes a.2.2.val)) (r.2.val.map examinedOf) ⦄
/-- **What expose gives**, in the specification and on the crate's call, from states that keep their invariants, on the group of their
session. It fails no dealer, and does not test that the dealer is short. -/
def Exposure : Prop := (∀ O g, g.s.Ok → Lengths O.toRange → ∀ j : Judging, j.Ok g → ∀ k < j.counted.dealers.length, ∀ W,
    Exposed O g j k W (j.expose O g k W)) ∧
  ∀ [X : Ext] O grp g, On X O grp g → Lengths O.toRange → ∀ j, JudgingGood g j → (checkingOf j.counted.dealt).Began g O →
    ∀ (k : Usize) (rs : Refine.RangeKeys.Strings), k.val < j.counted.dealers.val.length →
      j.expose grp k rs ⦃ z => Exposed O g (judgingOf j) k.val (owned rs.val) (judgingOf z) ⦄
/-- **A run meets the premises of the first half of Exposed.catches**, on chosen outside calls. Of seven parties the honest senders 1, 2 and 3
show their parts for dealer 7, the sums over their points do not fit its slots, and expose names the dealer alone. The dealer passes
examine, so no run here reaches the second half. -/
def ExposedLive : Prop := ∃ O g, g.s = ⟨7⟩ ∧ Lengths O.toRange ∧ ∃ c req replies j k s W, j.Ok g ∧ Opens O g c req replies j ∧
  Replied O g c req replies [1, 2, 3] s ∧ k < j.counted.dealers.length ∧ j.counted.dealers[k]! = 7 ∧
    (∀ l ∈ [1, 2, 3], Part O g j (s l) 7 W[l - 1]!) ∧ ¬ Holds O g j k [1, 2, 3] s ∧
      (j.counted.dealt.named = [] ∧ (j.examine O g k).passes = true) ∧ ∀ p, p ∈ (j.expose O g k W).counted.dealt.named ↔ p = 7
/-- **Control: true values fit under all weights.** So the chances above are 1 without their premise on a false place. -/
def TrueFit : Prop := ∀ O g, g.s.Ok → ∀ (sh : Shape) (H : List ℕ) (v : ℕ → Vals) (i : ℕ),
  (∀ sid header, (∀ l ∈ H, (v l).length = sh.low g + sh.high g) →
    ((∀ a < sh.low g, OnCurve g.s.f 0 H 0 fun l => (v l)[a]!) → LowFit O g sh sid i header H v) ∧
    ((∀ a < sh.high g, OnCurve g.s.degree 0 H 0 fun l => (v l)[sh.low g + a]!) → HighFit O g sh sid i header H v)) ∧
  ∀ deal (z : ℕ → Vals) n, (∀ u < g.s.slots, (z u).length = n) → (∀ l ∈ H, (v l).length = n) →
    (∀ a < n, OnCurve g.s.degree g.s.slots H (fun u => (z u)[a]!) fun l => (v l)[a]!) → SumsFit O g sh deal i H z v
/-- **A run meets the premises of Sifted**, on the standards' hashes and the stand-ins of HonestLive, with the crate's counts of spare lots.
Of seven parties five honest ones reply, a sixth sender is a misfit and shows, and the dealer still passes. -/
def SiftedLive : Prop := ∃ O g, Honest.Hashed [] O ∧ g.s = ⟨7⟩ ∧ Lengths O.toRange ∧ ∃ c req replies j L s, j.Ok g ∧
  c.shape = ⟨[1], 0, 1, 1, 48, 15, 0⟩ ∧ Opens O g c req replies j ∧ Replied O g c req replies [1, 2, 3, 4, 5] s ∧ 0 < j.counted.dealers.length ∧ Showed O g j 0 L [1, 2, 3, 4, 5] s ∧
    (j.examine O g 0).misfits = [6] ∧ L.map (·.1) = [6] ∧ (hearing O g j L).2[0]!.passes = true
/-- **Control: the showings are needed**, on chosen outside calls. Of seven parties, dealer 7 passes examine although the sums over the points of the honest
senders 1, 2 and 3 do not fit its slots. Party 3 is its misfit, and the showing of party 3 fails the dealer and names it. -/
def ShowingNeeded : Prop := ∃ O g, g.s = ⟨7⟩ ∧ Lengths O.toRange ∧ ∃ c req replies j k s w, j.Ok g ∧ Opens O g c req replies j ∧
  Replied O g c req replies [1, 2, 3] s ∧ k < j.counted.dealers.length ∧ j.counted.dealers[k]! = 7 ∧ (j.examine O g k).passes = true ∧
    ¬ Holds O g j k [1, 2, 3] s ∧ disputes (results O g j) 3 = [7] ∧ (s 3).show O g (byteList [7]) = .ok w ∧
      let r := hearing O g j [(3, [7], w)]; r.2[k]!.passes = false ∧ 7 ∈ r.1.counted.dealt.named ∧ 3 ∉ r.1.counted.dealt.named

end Refine.Freshet.Prepare.Caught
