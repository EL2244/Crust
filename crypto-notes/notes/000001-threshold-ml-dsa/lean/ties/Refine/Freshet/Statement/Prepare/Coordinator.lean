import Refine.Freshet.Statement.Prepare.Party
/-!
# The preparation on bytes: the coordinator

Replies come as one string for each party. A missing string reads as empty, and strings past the N-th are not read.
-/
noncomputable section
namespace Refine.Freshet.Prepare
open Common Rust Classical Spec
open Refine.Nilas (byteList bodyBytes)
open Refine.RangeKeys.Spec (Vals cut zeros seedBytes shuffled robust Fault Stop keyIn bodyOf padFrom)
variable (O : Oracles) (g : Group)

/-- For each party, the tags that all senders made for it, with zeros for a malformed echo. -/
def relay (echoes : List Bytes) : List Bytes := (List.range g.s.n).map fun l => (List.range g.s.n).flatMap fun i =>
  if echoes[i]!.length = 32 * g.s.n then cut echoes[i]! (32 * l) 32 else zeros 32
/-- The lives, with zeros for a party that sent none. -/
def lives (hellos : List Bytes) : Bytes :=
  (List.range g.s.n).flatMap fun l => if hellos[l]!.length = 64 then hellos[l]! else zeros 64
/-- The senders of well-formed vectors of count values, and these vectors. -/
def vectors (replies : List Bytes) (count : ℕ) : List ℕ × List Vals :=
  (g.s.parties.filterMap fun l => if l ≤ replies.length then (readVals replies[l - 1]! count).toOption.map (l, ·) else none).unzip
/-- Adds a party to a list that does not hold it. -/
def note (list : List ℕ) (l : ℕ) : List ℕ := if l ∈ list then list else list ++ [l]

/-! ## Joins, dealings and verdicts -/

/-- The digests of the keys in a join if its keys and its signature pass, and else nothing. -/
def admitted (sid : Bytes) (l : ℕ) (join : Bytes) : Bytes :=
  let e := 1568 * (g.s.n - 1)
  let keys := g.s.parties.flatMap fun i => if i = l then zeros 64 else keyDig O (keyIn join i l)
  if join.length = e + 3309 ∧ (∀ i ∈ g.s.parties, i ≠ l → O.kemValid (keyIn join i l) = true) ∧
    g.m.Signed O l (joinBody O sid l keys) (join.drop e) then keys else []
/-- The digests of each party's keys, the dealings taken, the dealers left out, and the parties found to have cheated. -/
structure Checking where (shape : Shape) (sid lives : Bytes) (keys fronts backs : List Bytes) (out : List Bool) (named : List ℕ)
namespace Checking
/-- From the joins to the requests of round 3. A party that did not join gets none. -/
def new (sh : Shape) (lives : Bytes) (joins : List Bytes) : Except Fault (Checking × List Bytes) :=
  let n := g.s.n; let sid := sessionId O g.mark lives sh
  let keys := g.s.parties.map fun l => admitted O g sid l joins[l - 1]!
  let P := g.s.parties.filter fun l => keys[l - 1]! ≠ []
  if ¬ sh.Fits g ∨ lives.length ≠ 64 * n then .error .request else if P.length < g.s.t then .error .tooFew else
  .ok (⟨sh, sid, lives, keys, .replicate n [], .replicate n [], .replicate n false, []⟩, g.s.parties.map fun i => if i ∉ P then [] else
    (g.s.parties.map fun l => if l ∈ P then (1 : Fin 256) else 0) ++ (P.filter (· ≠ i)).flatMap fun l =>
      keys[l - 1]! ++ keyIn joins[l - 1]! i l ++ joins[l - 1]!.drop (1568 * (n - 1)))
variable (x : Checking)
def Joined (l : ℕ) : Prop := x.keys[l - 1]! ≠ []
/-- Keeps the first dealing of i whose parts match its sealed header, unless i was left out. -/
def take (i : ℕ) (front back : Bytes) : Bool × Checking :=
  if i ∈ g.s.parties ∧ x.Joined i ∧ (x.fronts[i - 1]! = [] ∧ x.out[i - 1]! = false) ∧ front.length = x.shape.frontLen g ∧
    back.length = x.shape.listedAt g (x.shape.lots g) ∧ cut front 64 64 = backDig O back ∧
    Sealed O g x.sid i (cut x.lives (64 * (i - 1)) 64) front
  then (true, { x with fronts := x.fronts.set (i - 1) front, backs := x.backs.set (i - 1) back }) else (false, x)
/-- This is the parcel that the header of dealer i names for l. -/
def Fits (i l : ℕ) (pc : Bytes) : Prop :=
  i ∈ g.s.parties ∧ l ∈ g.s.parties ∧ i ≠ l ∧ x.fronts[i - 1]! ≠ [] ∧ x.Joined l ∧ pc.length = x.shape.parcelLen g i l ∧
    Named O x.fronts[i - 1]! l (cut x.keys[l - 1]! (64 * (i - 1)) 64) pc
def leaveOut (i : ℕ) : Checking :=
  { x with fronts := x.fronts.set (i - 1) [], backs := x.backs.set (i - 1) [], out := x.out.set (i - 1) true }
/-- The complaint of l with this seed and parcel convicts dealer i. -/
def Convicts (i l : ℕ) (seed pc : Bytes) : Prop :=
  cut x.keys[l - 1]! (64 * (i - 1)) 64 = keyDig O (O.kemKey seed) ∧ x.Fits O g i l pc ∧
    ¬ (receive O g x.shape x.sid i l (x.fronts[i - 1]!.take g.headerLen) pc seed).toBool
end Checking
/-- The complaints of l on the listed dealers, in turn. A convicted dealer is named and left out, and a false complaint names l
and ends the hearing. A complaint about a dealer whose dealing is not kept changes nothing. -/
def hear (l : ℕ) : List ℕ → Bytes → Checking → Checking
  | [], _, x => x
  | i :: C, rest, x =>
    let e := x.shape.parcelLen g i l
    if x.fronts[i - 1]! = [] then hear l C (rest.drop (64 + e)) x
    else if x.Convicts O g i l (rest.take 64) (cut rest 64 e) then
      hear l C (rest.drop (64 + e)) ({ x with named := note x.named i }.leaveOut i)
    else { x with named := note x.named l }
/-- Takes the reply of l in round 4. -/
def Checking.judge (x : Checking) (l : ℕ) (verdicts : Bytes) : Checking :=
  let C := g.s.parties.filter fun i => verdicts[i - 1]! = (2 : Fin 256)
  if l ∈ g.s.parties ∧ x.Joined l ∧ verdicts.length = g.s.n + (C.map fun i => 64 + x.shape.parcelLen g i l).sum then
    hear O g l C (verdicts.drop g.s.n) x else x
structure Counted where (dealt : Checking) (dealers : List ℕ) (deal : Bytes) (sorted : List Sorted)
/-- The request of round 5. -/
def Checking.count (x : Checking) (salt : Bytes) : Except Fault (Counted × Bytes) :=
  let S := g.s.parties.filter fun i => x.fronts[i - 1]! ≠ []
  let deal := dealDig O x.sid (salt ++ byteList S) (S.flatMap fun i => headerDig O x.sid i (x.fronts[i - 1]!.take g.headerLen))
  if S.length < g.s.t then .error .tooFew else .ok (⟨x, S, deal, sortAll O g x.shape deal S⟩, salt ++ byteList S)

/-! ## Spares and the plan -/

namespace Counted
variable (x : Counted)
def noted (S : List ℕ) : Counted := { x with dealt := { x.dealt with named := S.foldl note x.dealt.named } }
def body (i a : ℕ) : Bytes :=
  cut x.dealt.backs[i - 1]! (x.dealt.shape.bodyAt g a) (x.dealt.shape.bodyAt g (a + 1) - x.dealt.shape.bodyAt g a)
def digests (i : ℕ) : Bytes := x.dealt.fronts[i - 1]!.drop (g.headerLen + 7219)
/-- The opening that the list and the master give for nonce lot a. -/
def opening (i a : ℕ) (master : Bytes) : Bytes :=
  listed O x.dealt.sid i a master (cut x.dealt.backs[i - 1]! (x.dealt.shape.listedAt g a) 48)
end Counted
/-- The opened seeds of all spares, and the senders with their sums. -/
structure Judging where (counted : Counted) (seeds : Vals) (senders : List ℕ) (sums : List Vals)
def Counted.spares (x : Counted) (replies : List Bytes) (seed : Bytes) : Except Fault Judging :=
  let len := x.dealt.shape.opened * x.dealers.length
  let v := vectors g replies (len + 2 * x.dealers.length)
  match robust v.1 (v.2.map (·.take len)) g.s.f (coins O seed (2 * len)) with
  | none => .error .tooFew
  | some (seeds, liars) => .ok ⟨x.noted liars, seeds, v.1, v.2.map (·.drop len)⟩
/-- What the seeds and sums show of one dealer: whether it passes, whether a spare differs from its seed, the openings of its
spare nonce lots, and the senders whose sums do not fit. -/
structure Examined where (dealer : ℕ) (passes caught : Bool) (openings : Bytes) (misfits : List ℕ)
instance : Inhabited Examined := ⟨⟨0, false, false, [], []⟩⟩
namespace Judging
variable (x : Judging)
/-- Forms the spares of the counted dealer at place j again, and finds the senders whose sums do not fit. -/
def examine (j : ℕ) : Examined :=
  let c := x.counted; let sh := c.dealt.shape; let i := c.dealers[j]!; let spare := c.sorted[i - 1]!.spare
  let o := sh.opened * j; let places := List.range spare.length
  let lot y := form O g sh c.dealt.sid i spare[y]! (seedBytes (cut x.seeds (o + 17 * y) 17))
  let good := ∀ y ∈ places, (lot y).body = c.body g i spare[y]! ∧ (spare[y]! < sh.keyLots →
    cut (c.digests g i) (64 * spare[y]!) 64 = (lot y).digest ∧ (lot y).vals = cut x.seeds (o + 17 * (spare.length + y)) 17)
  let z r := (List.range g.s.slots).map fun u => (spotSums O g sh c.deal i (places.flatMap fun y => (lot y).atSlot g.s u))[r]!
  let misfits := ((List.range x.senders.length).filter fun k =>
    ¬ ∀ r < 2, Meets g x.senders (x.sums.map (·[2 * j + r]!)) (z r) k).map (x.senders[·]!)
  ⟨i, good ∧ 2 * g.s.f ≤ x.senders.length - misfits.length, ¬ good,
    places.flatMap fun y => if spare[y]! < sh.keyLots then [] else (lot y).op, misfits⟩
/-- The showing of l holds the committed points of the dealer at place j, and these give the sums of l. -/
def Stands (j l : ℕ) (showing : Bytes) : Prop :=
  let c := x.counted; let i := c.dealers[j]!
  l ∈ x.senders ∧ ∃ v ∈ shown O g c.dealt.shape (pair c.dealt.sid i l) (cut c.dealt.fronts[i - 1]! (g.rootsAt + 48 * (l - 1)) 48)
    c.sorted[i - 1]!.spare showing, spotSums O g c.dealt.shape c.deal i v = cut x.sums[x.senders.idxOf l]! (2 * j) 2
/-- At least 2f senders fit the sums of this result. -/
def Fixed (e : Examined) : Prop := 2 * g.s.f ≤ x.senders.length - e.misfits.length
/-- The name that a showing which stands gives: the dealer, if 2f senders fit. -/
def blamed (e : Examined) : List ℕ := if x.Fixed g e then [e.dealer] else []
/-- Takes the showing of l for the dealers that it was asked for, where the last of two equal entries counts, and hears the parts for
dealers of which l is a misfit. A part that stands fails the dealer, and names it if 2f senders fit. One that does not names l and ends the hearing. -/
def settle (examined : List Examined) (l : ℕ) (asked : List ℕ) (showing : Bytes) : Judging × List Examined :=
  let each := x.counted.dealt.shape.showingLen g
  if l ∉ g.s.parties ∨ showing.length ≠ each * asked.length then (x, examined) else
  let r := (List.range examined.length).foldl (fun (r : Bool × List ℕ × List Examined) j =>
    let e := r.2.2[j]!
    if r.1 = true ∧ e.dealer ∈ asked ∧ l ∈ e.misfits then
      if x.Stands O g j l (cut showing (each * (asked.length - 1 - asked.reverse.idxOf e.dealer)) each) then
        (true, r.2.1 ++ x.blamed g e, r.2.2.set j { e with passes := false }) else (false, r.2.1 ++ [l], r.2.2)
    else r) (true, [], examined)
  ({ x with counted := x.counted.noted r.2.1 }, r.2.2)
/-- The dealers that are not caught and that fewer than 2f senders fit, or none if they are more than f. -/
def short (examined : List Examined) : List ℕ :=
  let S := (examined.filter fun e => e.caught = false ∧ ¬ x.Fixed g e).map (·.dealer); if g.s.f < S.length then [] else S
/-- The state with the senders S and their sums alone. -/
def narrowed (S : List ℕ) : Judging := { x with senders := S, sums := S.map fun l => x.sums[x.senders.idxOf l]! }
/-- The senders whose string has the length of one showing. -/
def came (W : List Bytes) : List ℕ := x.senders.filter fun l => W[l - 1]!.length = x.counted.dealt.shape.showingLen g
/-- Takes one string of each party for the dealer at place j. It names each sender whose string has the length of a showing and does not
stand, and the dealer if more than f showings stand and examine finds a misfit among their senders alone. -/
def expose (j : ℕ) (W : List Bytes) : Judging :=
  let S := (x.came g W).filter fun l => x.Stands O g j l W[l - 1]!
  let fallen := (x.came g W).filter fun l => ¬ x.Stands O g j l W[l - 1]!
  let bad := g.s.f < S.length ∧ ((x.narrowed S).examine O g j).misfits ≠ []
  { x with counted := x.counted.noted (fallen ++ if bad then [x.counted.dealers[j]!] else []) }
/-- The parties found to have cheated so far, with the dealers whose spares differ from their seeds. -/
def named (examined : List Examined) : List ℕ :=
  ((examined.filter (·.caught)).map (·.dealer)).foldl note x.counted.dealt.named
end Judging
/-- The passing dealers of which party l is a misfit. -/
def disputes (examined : List Examined) (l : ℕ) : List ℕ := (examined.filter fun e => e.passes = true ∧ l ∈ e.misfits).map (·.dealer)
structure Planned where (counted : Counted) (plan : Plan) (digest : Bytes) (openings : List Bytes)
/-- The request of round 7. -/
def Judging.plan (x : Judging) (examined : List Examined) (seed : Bytes) : Except Fault (Planned × Bytes) :=
  let c := x.counted.noted ((examined.filter (·.caught)).map (·.dealer))
  let good := examined.filter (·.passes); let S := good.map (·.dealer)
  let P := shuffled S (fun j => (coins O seed S.length)[j]!.val) S.length
  let K := g.s.parties.filter (· ∈ P.take (g.s.f + 1))
  let sums := (List.range c.dealt.shape.keys).map fun k => (K.map fun i => bodyOf (c.body g i c.sorted[i - 1]!.keys[k]!)).sum
  let req := sums.flatMap bodyBytes ++ byteList K ++ byteList P
  if S.length ≤ g.s.f then .error .tooFew else
  .ok (⟨c, ⟨P, K, sums⟩, planDig O c.deal req, g.s.parties.map fun i => ((good.find? (·.dealer = i)).map (·.openings)).getD []⟩, req)

/-! ## Keys, entries, the table and the card -/

/-- The keys, the openings of their lots, and the master of each passing dealer whose list fits its spares. -/
structure Tabling where (planned : Planned) (keys opened : Bytes) (masters : List Bytes)
/-- From the replies of round 8 to the keys. Beside a bad lot stand the names that a pass would keep, and beside another fault none. -/
def Planned.open (x : Planned) (replies : List Bytes) (seed : Bytes) : Except Stop Tabling :=
  let c := x.counted; let P := x.plan.passing; let a := x.plan.sums.length * x.plan.makers.length
  let len := 17 * (a + P.length); let v := vectors g replies len
  match robust v.1 v.2 g.s.f (coins O seed (2 * len)) with
  | none => .error (.tooFew, [])
  | some (u, liars) =>
    let master i := seedBytes (cut u (17 * (a + P.idxOf i)) 17)
    let Lists i := let spare := c.sorted[i - 1]!.spare
      (spare.drop (spare.length - c.dealt.shape.spareNonces)).flatMap (c.opening O g i · (master i)) = x.openings[i - 1]!
    let opened := seedBytes (u.take (17 * a)); let next := c.noted (P.filter (¬ Lists ·) ++ liars)
    match x.plan.keys O g c.dealt.sid c.sorted (g.s.parties.map fun i => if i ∈ P then c.digests g i else []) opened with
    | .error i => .error (.badLot i, next.dealt.named)
    | .ok keys => .ok ⟨{ x with counted := next }, keys, opened,
        g.s.parties.map fun i => if i ∈ P ∧ Lists i then master i else []⟩
namespace Tabling
variable (x : Tabling)
def nonces : ℕ := x.planned.counted.dealt.shape.nonces g x.planned.plan.passing.length
/-- The entry of nonce v under the best of 512 times count shifts, or nothing if one of its dealers listed falsely. -/
def entry (v count : ℕ) : Bytes :=
  let p := x.planned; let c := p.counted; let b := g.s.bits
  let e j := place g c.sorted p.plan.passing v j
  let master j := x.masters[(e j).1 - 1]!
  let sum : Pad b := ∑ j ∈ Finset.range (g.s.f + 1), rot (spin O p.digest v j)
    (padFrom b (c.body g (e j).1 (e j).2) - cover O c.dealt.sid (e j).1 (e j).2 (c.opening O g (e j).1 (e j).2 (master j)) b)
  if ∀ j ≤ g.s.f, master j ≠ [] then (steer O g.a.2 v (ShortLived.dec sum) count).bytes else []
/-- The table and the request of round 9. In the block of each key, the entries that are not empty serve the first views. -/
def close (entries : List Bytes) : Except Fault (Table × Bytes) :=
  let p := x.planned; let sh := p.counted.dealt.shape
  let all := (List.range sh.views).flatMap fun v =>
    ((((List.range' (v / sh.span * sh.span) sh.span).map (entries[·]!)).filter (· ≠ []))[v % sh.span]?).getD
      (be 4 noNonce ++ zeros 770)
  match tableFrom O g sh p.digest x.keys (p.counted.dealers.take g.s.t) all with
  | .ok T => .ok (T, x.opened ++ all)
  | .error _ => .error .request
end Tabling
/-- The card, from the first count vouches that verify. -/
def card (T : Table) (vouches : List Bytes) (count : ℕ) : Except Fault Bytes :=
  let S := (g.s.parties.filter fun l => l ≤ vouches.length ∧
    g.m.Signed O l (vouchBody g.m T.tab T.terms) vouches[l - 1]!).take count
  if S.length < count then .error .tooFew else .ok (T.tab ++ T.terms.bytes ++ listHead g.s S ++ S.flatMap fun l => vouches[l - 1]!)

end Refine.Freshet.Prepare
