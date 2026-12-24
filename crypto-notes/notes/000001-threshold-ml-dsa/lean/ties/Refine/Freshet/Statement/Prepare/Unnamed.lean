import Refine.Freshet.Statement.Prepare.Blame
/-!
# The preparation with cheaters: an honest party stays unnamed

The claims of Blame go call by call. This file adds the names of rounds 6 and 8, where the coordinator decodes rows of values, and joins
the calls from the verdicts of round 4 to the keys of round 8. The coordinator is honest, one party y follows the protocol, and the
duties of host and links are those of Blame, with the link from y authentic in round 8 too. The premises speak of the bytes at hand, and
no claim bounds the chance that they fail.

Limits. The low rows of all counted dealers must have degree f at the true senders, which is what the test of round 4 is for. Decoding
needs 2f + 1 true rows, so with N = 3f + 1 and f false rows all honest parties must reply. A false row that passes both weighted sums can
frame an honest dealer, and under coins that its sender knows it passes for sure. The counts of true and false rows and sums are premises
here, and Prepare.Counts derives them from at most f corrupt parties and 2f + 1 honest replies. No claim says that each cheater is named:
a party that stays silent or sends malformed bytes is not, and nor is one that gives false sums and shows nothing.
A refusal names one maker for its lot, also where the lots of several makers are bad.
-/
noncomputable section
namespace Refine.Freshet.Prepare.Unnamed
open Aeneas Aeneas.Std Result Common Rust freshet Spec Classical Honest Blame Polynomial
open Refine.RangeKeys (A32 A64 Wide Strings)
open Refine.RangeKeys.Code (Lengths)
open Refine.RangeKeys.Spec (Vals cut inner seedBytes Fault Stop)
open Refine.Nilas (byteList)
open freshet.prepare
variable (O : Oracles) (g : Group)

/-! ## Rows and their decoding -/

/-- Rows of len values. At each place, the value in row l is that of one polynomial of degree f at l. -/
def OnCurve (len : ℕ) (r : ℕ → Vals) : Prop :=
  (∀ l, (r l).length = len) ∧ ∀ k < len, ∃ p : Fq[X], p.natDegree ≤ g.s.f ∧ ∀ l : ℕ, (r l)[k]! = p.eval (l : Fq)
/-- Replies of count values each. The first len values are decoded under the weights w, and right gives the true rows. -/
structure Round where (replies : List Bytes) (count len : ℕ) (w : Vals) (right : ℕ → Vals)
namespace Round
variable (ρ : Round)
/-- The row of party l, if its reply is well formed. -/
def row (l : ℕ) : Option Vals := (readVals ρ.replies[l - 1]! ρ.count).toOption.map (·.take ρ.len)
/-- The senders of false rows. -/
def liars : List ℕ := g.s.parties.filter fun l => ∃ v ∈ ρ.row l, v ≠ ρ.right l
/-- At least 2f + 1 parties send true rows, and at most f send false ones. -/
def Near : Prop := 2 * g.s.f < (g.s.parties.filter fun l => ρ.row l = some (ρ.right l)).length ∧ (ρ.liars g).length ≤ g.s.f
/-- One of the two weighted sums parts each false row from the true one. -/
def Apart : Prop := ∀ l ∈ ρ.liars g, ∀ v ∈ ρ.row l, inner v (ρ.w.take ρ.len) ≠ inner (ρ.right l) (ρ.w.take ρ.len) ∨
  inner v (ρ.w.drop ρ.len) ≠ inner (ρ.right l) (ρ.w.drop ρ.len)
end Round
def sixth (k : Counted) (replies : List Bytes) (seed : Bytes) (right : ℕ → Vals) : Round :=
  let len := k.dealt.shape.opened * k.dealers.length; ⟨replies, len + 2 * k.dealers.length, len, coins O seed (2 * len), right⟩
def eighth (p : Planned) (replies : List Bytes) (seed : Bytes) (right : ℕ → Vals) : Round :=
  let len := 17 * (p.plan.sums.length * p.plan.makers.length + p.plan.passing.length); ⟨replies, len, len, coins O seed (2 * len), right⟩

/-- **Round 6**, with the result r. The call passes and adds senders of false rows alone. If the sums part them, it adds them all and
opens the values at zero. -/
def Sifted (k : Counted) (ρ : Round) (r : Except Fault Judging) : Prop := OnCurve g ρ.len ρ.right → ρ.Near g → ∃ j, r = .ok j ∧
  (∀ p ∈ j.counted.dealt.named, p ∈ k.dealt.named ∨ p ∈ ρ.liars g) ∧ k.dealt.named ⊆ j.counted.dealt.named ∧
    (ρ.Apart g → j.seeds = ρ.right 0 ∧ ρ.liars g ⊆ j.counted.dealt.named)
/-- Under the master among the values u, the list of dealer i gives the openings of its spare nonce lots. -/
def Lists (p : Planned) (u : Vals) (i : ℕ) : Prop :=
  let c := p.counted; let spare := c.sorted[i - 1]!.spare
  let master := seedBytes (cut u (17 * (p.plan.sums.length * p.plan.makers.length + p.plan.passing.idxOf i)) 17)
  (spare.drop (spare.length - c.dealt.shape.spareNonces)).flatMap (c.opening O g i · master) = p.openings[i - 1]!
/-- An opening among the values u does not give the digest of a kept key lot of maker i. The openings go by key, then by maker. -/
def BadLot (p : Planned) (u : Vals) (i : ℕ) : Prop :=
  let c := p.counted; let K := p.plan.makers
  ∃ x < p.plan.sums.length * K.length, K[x % K.length]! = i ∧ let a := c.sorted[i - 1]!.keys[x / K.length]!
    cut (c.digests g i) (64 * a) 64 ≠ (commit O c.dealt.sid i a (seedBytes (cut u (17 * x) 17))).1
/-- **Round 8**, with the result r. The call passes or refuses the lot of a maker. It keeps the earlier names, and adds senders of false rows and passing dealers, after a
pass only those that get no master. If the sums part the false rows, it refuses only a bad lot, and it adds exactly the false senders and the false lists, to
its state after a pass and to the list beside a refusal. -/
def Tabled (p : Planned) (ρ : Round) (r : Except Stop Tabling) : Prop := OnCurve g ρ.len ρ.right → ρ.Near g →
  let old := p.counted.dealt.named; let P := p.plan.passing
  match r with
  | .ok t => let new := t.planned.counted.dealt.named
    (old ⊆ new ∧ ∀ i ∈ new, i ∈ old ∨ i ∈ ρ.liars g ∨ i ∈ P ∧ t.masters[i - 1]! = []) ∧ (ρ.Apart g → (∀ i, ¬ BadLot O g p (ρ.right 0) i) ∧
      ∀ i, i ∈ new ↔ i ∈ old ∨ i ∈ ρ.liars g ∨ i ∈ P ∧ ¬ Lists O g p (ρ.right 0) i)
  | .error e => ∃ i ∈ p.plan.makers, e.1 = .badLot i ∧ (old ⊆ e.2 ∧ ∀ l ∈ e.2, l ∈ old ∨ l ∈ ρ.liars g ∨ l ∈ P) ∧ (ρ.Apart g →
      BadLot O g p (ρ.right 0) i ∧ ∀ l, l ∈ e.2 ↔ l ∈ old ∨ l ∈ ρ.liars g ∨ l ∈ P ∧ ¬ Lists O g p (ρ.right 0) l)

/-! ## The premises of each step -/
section
variable (y : Drawn) (out : Deal) (d : ℕ → ℕ → Vals)

/-- Round 4. Bytes in the name of y are its reply. Where the bytes of another party show a seed of the listed key and a parcel with the
named digest, the parcel is the true one, and Decaps gives the secret of y. -/
def Hears (c : Checking) (x : Dealt) (l : ℕ) (b : Bytes) : Prop := if l = me y then b = x.check.2 else
  ∀ seed pc, seed ++ pc <:+: b → pc.length = c.shape.parcelLen g (me y) l → let key := keyDig O (O.kemKey seed)
    key = y.keys.digests[l - 1]! → Named O out.front l key pc →
      pc = out.parcels[l - 1]! ∧ O.decaps seed y.keys.ciphertexts[l - 1]! = y.keys.secrets[l - 1]!
/-- The values d i l stand for the low row of dealer i at the point l. They have degree f, those of y are the points that it deals, and
the points that y holds are among them. -/
def Points (x : Dealt) (S : List ℕ) : Prop := d (me y) = y.dealing.lowAt g (me y) ∧
  ∀ i ∈ S, OnCurve g (x.session.shape.low g) (d i) ∧ (x.held.low[i - 1]! ≠ [] → x.held.low[i - 1]! = d i (me y))
/-- The true rows of round 6 and of round 8. -/
def spareRow (k : Counted) (l : ℕ) : Vals := let sh := k.dealt.shape
  k.dealers.flatMap fun i => let spare := k.sorted[i - 1]!.spare
    seedsOf (d i l) spare ++ seedsOf ((d i l).drop (sh.openingsAt g)) (spare.take (sh.keys * sh.spareKeys))
def keyRow (p : Planned) (l : ℕ) : Vals := let sh := p.counted.dealt.shape
  ((List.range sh.keys).flatMap fun κ => p.plan.makers.flatMap fun i =>
    cut (d i l) (sh.openingsAt g + 17 * p.counted.sorted[i - 1]!.keys[κ]!) 17) ++
      p.plan.passing.flatMap fun i => cut (d i l) (sh.masterAt g) 17
/-- The senders that give other sums than those of the points that y dealt them. -/
def falseSums (j : Judging) : List ℕ :=
  j.senders.filter fun l => ¬ Gave O g j (j.counted.dealers.idxOf (me y)) l (y.dealing.highAt g (me y) l)
/-- Round 6, with the result j. The reply of y is its own or missing, the rows decode, and at most f senders give false sums for y. -/
def Sifts (x : Dealt) (req : Bytes) (k : Counted) (replies : List Bytes) (seed : Bytes) (j : Judging) : Prop :=
  let ρ := sixth O k replies seed (spareRow g d k)
  (replies[me y - 1]! = [] ∨ ∃ s, Sends O g x req replies s) ∧ ρ.Near g ∧ ρ.Apart g ∧
    (me y ∈ k.dealers → (falseSums O g y j).length ≤ g.s.f)
def results (j : Judging) : List Examined := (List.range j.counted.dealers.length).map (j.examine O g)
/-- A showing. The host asks l for any counted dealers, in order. Bytes in the name of y are its showing, or any bytes if its reply of
round 6 is missing, and the bytes of another party open the root of y only to the points that y dealt. -/
def Shows (x : Dealt) (req : Bytes) (replies : List Bytes) (j : Judging) (l : ℕ) (D : List ℕ) (w : Bytes) : Prop :=
  let c := j.counted.dealt; let spare := j.counted.sorted[me y - 1]!.spare
  D.Sublist j.counted.dealers ∧ if l = me y then me y ∉ j.senders ∨ ∃ s, Sends O g x req replies s ∧ s.show O g (byteList D) = .ok w else
    ∀ part, part <:+: w → part.length = c.shape.showingLen g →
      ∀ v ∈ shown O g c.shape (pair c.sid (me y) l) (cut out.front (g.rootsAt + 48 * (l - 1)) 48) spare part,
        v = gather g (y.dealing.highAt g (me y) l) spare
/-- The strings W for the dealer at place k. The string in the name of y is empty or its part for this dealer, or any bytes if its reply
of round 6 is missing, and the string of another party opens the root of y only to the points that y dealt. -/
def Bares (x : Dealt) (req : Bytes) (replies : List Bytes) (j : Judging) (k : ℕ) (W : List Bytes) : Prop :=
  let c := j.counted.dealt; let spare := j.counted.sorted[me y - 1]!.spare
  k < j.counted.dealers.length ∧
    (W[me y - 1]! = [] ∨ me y ∉ j.senders ∨ ∃ s, Sends O g x req replies s ∧ Part O g j s j.counted.dealers[k]! W[me y - 1]!) ∧
    ∀ l ∈ g.s.parties, l ≠ me y → W[l - 1]!.length = c.shape.showingLen g →
      ∀ v ∈ shown O g c.shape (pair c.sid (me y) l) (cut out.front (g.rootsAt + 48 * (l - 1)) 48) spare W[l - 1]!,
        v = gather g (y.dealing.highAt g (me y) l) spare
/-- The party passed round 6, echoes the plan and passes the test of echoes, and its reply is among the replies of round 8. -/
def Answers (x : Dealt) (req plan : Bytes) (replies : List Bytes) : Prop := ∃ r₆ s e a tags o, Sends O g x req r₆ s ∧
  s.echo O g plan = .ok (e, a) ∧ e.open O g tags = .ok (o, replies[x.session.me - 1]!)
/-- Round 8. The reply of y is its own or missing, and the rows decode. -/
def Unlocks (x : Dealt) (req : Bytes) (p : Planned) (plan : Bytes) (replies : List Bytes) (seed : Bytes) : Prop :=
  let ρ := eighth O p replies seed (keyRow g d p)
  (replies[me y - 1]! = [] ∨ Answers O g x req plan replies) ∧ ρ.Near g ∧ ρ.Apart g

/-! ## Runs -/

/-- The state of the coordinator, with the state x of the party after round 4, the requests, the replies of round 6 and their result j₀. -/
inductive Stage
  | checking (c : Checking) (x : Dealt)
  | counted (x : Dealt) (req : Bytes) (k : Counted)
  | judging (x : Dealt) (req : Bytes) (replies : List Bytes) (j₀ j : Judging) (es : List Examined)
  | planned (x : Dealt) (req : Bytes) (p : Planned) (plan : Bytes)
  | opened (r : Except Stop Tabling)
/-- The parties that the coordinator names, in its list or in a refusal. -/
def Stage.names : Stage → List ℕ
  | .checking c _ => c.named
  | .counted _ _ k => k.dealt.named
  | .judging _ _ _ _ j es => j.named es
  | .planned _ _ p _ => p.counted.dealt.named
  | .opened (.ok t) => t.planned.counted.dealt.named
  | .opened (.error (.badLot i, N)) => i :: N
  | .opened (.error (_, N)) => N
/-- The stages of runs that begin where y is not named, as after Checking.new, and meet the premises of each step. -/
inductive Reached : Stage → Prop
  | starts {c x} : Facing O g y out c x → me y ∉ c.named → Reached (.checking c x)
  | keeps {c x} i front back : Reached (.checking c x) →
      (i = me y → front = out.front ∧ back = out.back) → Reached (.checking (c.take O g i front back).2 x)
  | takes {c x v x'} i pc : Reached (.checking c x) → x.take O g i c.fronts[i - 1]! pc = .ok (v, x') → Reached (.checking c x')
  | hears {c x} l b : Reached (.checking c x) → Hears O g y out c x l b → Reached (.checking (c.judge O g l b) x)
  | drops {c x} i : Reached (.checking c x) → Reached (.checking (c.leaveOut i) x)
  | counts {c x k req} salt : Reached (.checking c x) → salt.length = 32 → c.count O g salt = .ok (k, req) → Points g y d x k.dealers →
      Reached (.counted x req k)
  | sifts {x req k j} replies seed : Reached (.counted x req k) → k.spares O g replies seed = .ok j → Sifts O g y d x req k replies seed j →
      Reached (.judging x req replies j j (results O g j))
  | settles {x req replies j₀ j es} l D w : Reached (.judging x req replies j₀ j es) → Shows O g y out x req replies j₀ l D w →
      Reached (.judging x req replies j₀ (j.settle O g es l D w).1 (j.settle O g es l D w).2)
  | exposes {x req replies j₀ j es} k W : Reached (.judging x req replies j₀ j es) → Bares O g y out x req replies j₀ k W →
      Reached (.judging x req replies j₀ (j.expose O g k W) es)
  | plans {x req replies j₀ j es p plan} seed : Reached (.judging x req replies j₀ j es) → j.plan O g es seed = .ok (p, plan) →
      Reached (.planned x req p plan)
  | opens {x req p plan} replies seed : Reached (.planned x req p plan) → Unlocks O g y d x req p plan replies seed →
      Reached (.opened (p.open O g replies seed))
end

/-! ## The claims -/

/-- **The names of rounds 6 and 8, in the specification.** -/
def Decodings : Prop := ∀ O g, g.s.Ok → ∀ replies seed right,
  (∀ k : Counted, k.Ok g → Sifted g k (sixth O k replies seed right) (k.spares O g replies seed)) ∧
  ∀ p : Planned, p.counted.Ok g → p.plan.Ok g p.counted.dealt.shape p.counted.dealers →
    Tabled O g p (eighth O p replies seed right) (p.open O g replies seed)
/-- **An honest party stays unnamed, in the specification.** Its replies hold true rows. It serves in the plan exactly if it was counted
and 2f senders gave true sums for it. -/
def Stays : Prop := ∀ O g, g.s.Ok → Lengths O.toRange → ∀ y out d, let R := Reached O g y out d
  (∀ s, R s → me y ∉ s.names) ∧
  (∀ x req k replies seed s, R (.counted x req k) → Sends O g x req replies s →
    (sixth O k replies seed (spareRow g d k)).row (me y) = some (spareRow g d k (me y))) ∧
  (∀ x req p plan replies seed, R (.planned x req p plan) → Answers O g x req plan replies →
    (eighth O p replies seed (keyRow g d p)).row (me y) = some (keyRow g d p (me y))) ∧
  ∀ x req replies j₀ j es seed p, R (.judging x req replies j₀ j es) → j.plan O g es seed = .ok p →
    (me y ∈ p.1.plan.passing ↔ me y ∈ j₀.counted.dealers ∧ (falseSums O g y j₀).length + 2 * g.s.f ≤ j₀.senders.length)
/-- The result of a call, as the specification writes it. -/
def read {α β ε ε' : Type} (k : ε → ε') (f : α → β) : core.result.Result α ε → Except ε' β
  | .Ok a => .ok (f a)
  | .Err e => .error (k e)
/-- **The same on the crate's calls of the coordinator.** Each call returns and, unless count, spares or plan refuses, leads from a stage of a run to the next one, and the lists
that the crate gives do not name y. Prepares ties examine, disputes, short and the calls of the party. -/
def OnCalls : Prop := ∀ [X : Ext] O grp g, On X O grp g → Lengths O.toRange →
  (∀ (rs : Strings) (seed : A64) right,
    (∀ k, (countedOf k).Ok g → (checkingOf k.dealt).Began g O → k.spares grp rs seed ⦃ r =>
      Sifted g (countedOf k) (sixth O (countedOf k) (owned rs.val) (bytes seed.val) right) (read faultOf judgingOf r) ⦄) ∧
    ∀ p, CoPlannedGood g p → (checkingOf p.counted.dealt).Began g O → coordinator.Planned.open p grp rs seed ⦃ r =>
      Tabled O g (coPlannedOf p) (eighth O (coPlannedOf p) (owned rs.val) (bytes seed.val) right) (read stopOf tablingOf r) ⦄) ∧
  ∀ y out d x, let R := Reached O g y out d
  (∀ c (l : Usize) (a b : Slice U8), R (.checking (checkingOf c) x) → me y ∉ nats c.named.val ∧
    ((l.val = me y → bytes a.val = out.front ∧ bytes b.val = out.back) →
      c.take grp l a b ⦃ _ z => R (.checking (checkingOf z) x) ⦄) ∧
    (Hears O g y out (checkingOf c) x l.val (bytes b.val) → c.judge grp l b ⦃ z => R (.checking (checkingOf z) x) ⦄) ∧
    c.leave_out l ⦃ z => R (.checking (checkingOf z) x) ⦄ ∧
    ∀ salt : A32, c.count grp salt ⦃ r => ∀ k, r = .Ok k → Points g y d x (nats k.1.dealers.val) →
      R (.counted x (bytes k.2.val) (countedOf k.1)) ⦄) ∧
  ∀ req (seed : A64),
  (∀ k (rs : Strings), R (.counted x req (countedOf k)) → k.spares grp rs seed ⦃ r => ∀ j, r = .Ok j → JudgingGood g j ∧
    (Sifts O g y d x req (countedOf k) (owned rs.val) (bytes seed.val) (judgingOf j) →
      R (.judging x req (owned rs.val) (judgingOf j) (judgingOf j) (results O g (judgingOf j)))) ⦄) ∧
  (∀ replies j₀ j (es : alloc.vec.Vec coordinator.Examined), JudgingGood g j → (∀ e ∈ es.val, e.deal = j.counted.deal) →
    R (.judging x req replies j₀ (judgingOf j) (es.val.map examinedOf)) → j.named es.deref ⦃ r => me y ∉ nats r.val ⦄ ∧
    (∀ (l : Usize) (D w : Slice U8), Shows O g y out x req replies j₀ l.val (nats D.val) (bytes w.val) →
      j.settle grp es.deref l D w ⦃ j' fs => JudgingGood g j' ∧ (∀ e ∈ fs.val, e.deal = j'.counted.deal) ∧
        R (.judging x req replies j₀ (judgingOf j') (fs.val.map examinedOf)) ⦄) ∧
    (∀ (k : Usize) (rs : Strings), Bares O g y out x req replies j₀ k.val (owned rs.val) → j.expose grp k rs ⦃ j' => JudgingGood g j' ∧
      (∀ e ∈ es.val, e.deal = j'.counted.deal) ∧ R (.judging x req replies j₀ (judgingOf j') (es.val.map examinedOf)) ⦄) ∧
    j.plan grp es seed ⦃ r => ∀ p, r = .Ok p → CoPlannedGood g p.1 ∧ me y ∉ nats p.1.counted.dealt.named.val ∧
      R (.planned x req (coPlannedOf p.1) (bytes p.2.val)) ⦄) ∧
  ∀ p plan (rs : Strings), CoPlannedGood g p → R (.planned x req (coPlannedOf p) plan) →
    Unlocks O g y d x req (coPlannedOf p) plan (owned rs.val) (bytes seed.val) → coordinator.Planned.open p grp rs seed ⦃ r =>
      R (.opened (read stopOf tablingOf r)) ∧ match r with
        | .Ok t => t.named ⦃ N => me y ∉ nats N.val ⦄
        | .Err e => (∃ i, e.1 = .BadLot i ∧ i.val ≠ me y) ∧ me y ∉ nats e.2.val ⦄
/-- **The premises can be met beside two cheaters**, on the standards' hashes and the stand-ins of HonestLive, with seven parties, the
crate's counts of spare lots and y as party 1. Its complaint names dealer 7. The count names 7 too. The proof takes it after this complaint, and no clause says
so. Party 6 gives a false sum for y, and is named on its showing, by settle or by expose. If the host plans without this
hearing, y serves and replies in round 8, which passes, and a false row names party 6 there. -/
def StaysLive : Prop := Wide → ∃ X O grp g y out d c x k req replies s₆ s₇ s₈ j w, Hashed [] O ∧ Made X O 7#usize grp g ∧ me y = 1 ∧
  k.dealt.shape = ⟨[1], 0, 1, 1, 48, 15, 0⟩ ∧ [s₆, s₇, s₈].Nodup ∧
  let R := Reached O g y out d; let Names (s : Stage) (N : List ℕ) := R s ∧ ∀ p ∈ g.s.parties, p ∈ s.names ↔ p ∈ N
  Names (.checking c x) [] ∧ Hears O g y out c x 1 x.check.2 ∧ Names (.checking (c.judge O g 1 x.check.2) x) [7] ∧
  Names (.counted x req k) [7] ∧ replies[0]! ≠ [] ∧ k.spares O g replies s₆ = .ok j ∧ Sifts O g y d x req k replies s₆ j ∧
  falseSums O g y j = [6] ∧ (1 ∈ disputes (results O g j) 6 ∧ 6 ∉ j.counted.dealt.named) ∧ Shows O g y out x req replies j 6 [1] w ∧
  (let W := [[], [], [], [], [], w]; j.counted.dealers[0]! = 1 ∧ Bares O g y out x req replies j 0 W ∧
    Names (.judging x req replies j (j.expose O g 0 W) (results O g j)) [6, 7]) ∧
  Names (.judging x req replies j (j.settle O g (results O g j) 6 [1] w).1 (j.settle O g (results O g j) 6 [1] w).2) [6, 7] ∧
  ∃ p plan last, j.plan O g (results O g j) s₇ = .ok (p, plan) ∧ Names (.planned x req p plan) [7] ∧ 1 ∈ p.plan.passing ∧
    Answers O g x req plan last ∧ Unlocks O g y d x req p plan last s₈ ∧ (eighth O p last s₈ (keyRow g d p)).liars g = [6] ∧
    Names (.opened (p.open O g last s₈)) [6, 7] ∧ ∃ t, p.open O g last s₈ = .ok t
/-- **The refusal of round 8 is reached** under all premises of Tabled, on the standards' hashes and the stand-ins of HonestLive, with seven parties. The false sender 6, which was not
named before, and the earlier name 7 stand beside the bad lot. The state keeps its invariants and began on a group that the crate makes. No
run from the start to this state is shown. -/
def RefusalLive : Prop := Wide → ∃ (O : Oracles) (g : Group) (p : Planned) (last : List Bytes) (seed : Bytes) (right : ℕ → Vals),
  Hashed [] O ∧ g.s = ⟨7⟩ ∧ (∃ X grp, Made X O 7#usize grp g) ∧ p.counted.dealt.Began g O ∧ p.counted.Ok g ∧
  p.plan.Ok g p.counted.dealt.shape p.counted.dealers ∧ let ρ := eighth O p last seed right
  OnCurve g ρ.len ρ.right ∧ ρ.Near g ∧ ρ.Apart g ∧ ρ.liars g = [6] ∧ 6 ∉ p.counted.dealt.named ∧ 7 ∈ p.counted.dealt.named ∧
    ∃ i N, p.open O g last seed = .error (.badLot i, N) ∧ 6 ∈ N ∧ 7 ∈ N

end Refine.Freshet.Prepare.Unnamed
