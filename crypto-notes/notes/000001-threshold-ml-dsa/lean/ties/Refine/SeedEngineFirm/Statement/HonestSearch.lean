import Refine.SeedEngineFirm.Statement.Claiming
import Refine.SeedEngineFirm.Statement.HonestDesk
import Refine.SeedEngineFirm.Statement.HonestBlame
/-! # True answers in a search

The first claims read no code. They take the view v of a preparer that answers truly, and what its points, messages and keys give. No step
names such a preparer but in two cases, which rest on the caller and are closed in SearchOwner: as the owner of a row, and in the last test on ties.
The last claims lead from the machines of a party and of the coordinator to these premises, under duties of the caller. -/
noncomputable section
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
open seed_engine.program.firm (Test Last Summed Tallied)
open Honest (Beside OneSetup)

section Ring
variable {R T : Type} [CommRing R] (C : Dead R T) (v : View R) (o : Own R) (log : ℕ → ℕ → Bytes)
/-- The rank of the preparer, its points on the lanes of row i of a line, and its form there in slot s. -/
def place : ℕ := rank v.P o.me
def lanesOn (L : Line) (i : ℕ) : List R := (reads v.P L i).map fun a => point C v.toSeen a.1 a.2
def formOn (k i s : ℕ) : R := formOf C v (line v.P k) i (lanesOn C v (line v.P k) i) s
/-- The keys of the vector of a place, each with its set. -/
def padKeys (c : Carrier) : List (ℕ × Bytes) :=
  if c.load.Packed then o.covers else ((listed c.load.senders).erase o.me).map fun l => (2 ^ o.me + 2 ^ l, o.pairs l)
/-- Lane i of the message at place p is the term t, or the forms of its element, with the values of the keys. -/
def Sent (p i : ℕ) (t : R) : Prop := Padded v.P p i ∧ ∃ c ∈ carrier v.P p, c.load.senders.testBit o.me → ∃ m ∈ vectorOf log v.P p c o.me,
  let l := c.load; let ring := (step v.P p).ring; let e := if l.Packed then (c.first + i) % l.count else i
  let all := entries v.P l e; let form (a : ℕ × ℕ × ℕ × ℕ) := (lineOf v.P a.2.2.1).elim 0 (formOn C v · a.2.2.2 a.1)
  let pads := ((padKeys o c).map fun a => let s := siteOf v.P v.rid v.views p c i a.1
    keyWeight C v l o.me a.1 * (keyValue C ring s (spotValue o.setup a.2 s)).getD 0).sum
  let sum := pads + if l.Packed then (all.map fun a => C.pick (indicatorAt v.P.terms l.slots o.me a.1) * C.z ^ a.2.1 * form a).sum else t
  (∀ a ∈ all, (∃ k ∈ lineOf v.P a.2.2.1, k ∈ Slots.order v.t ∧ (line v.P k).slot.elim 0 (·.val) = a.1) ∧ (∃ y, C.Coords y (form a)) ∧ (a.2.2 = (p, i) → C.Agree (bitsOf ring) (form a) t)) ∧
    if IsWhole ring then C.lane ring m e = sum else C.Agree (bitsOf ring) (C.lane ring m e) sum
/-- The part of the preparer on all terms of a sum. -/
def whole (S : Sum R) : R := (part C v o S (0, S.terms.length)).getD 0
/-- What the state of a true preparer gives by itself. -/
structure Standing : Prop where
  keys : o.me ∈ members (preparers v.P) ∧ o.covers.map (·.1) = (crewSets v.P.terms (preparers v.P)).filter (·.testBit o.me)
  replay : ∃ σ : ℕ → Slots.Claims R, σ 0 = (List.range v.P.terms.slots.val).map (Slots.claim C.toField v.P v.t v.x v.w false) ∧
    (∀ l < v.t.levels.val.length, σ (l + 1) = Slots.next C.toField (σ l) v.x (Slots.blocks v.t l) (v.t.split && l == 0)
      (C.values (keptAt v.P v.x (nats v.t.levels.val)[l]!)) (v.z l)) ∧ o.replay = Slots.replay C.toField v.P v.t v.x σ o.me o.gap
  points : Kept v ∧ (∀ n, Carries C v.toSeen n → ∃ y ∈ o.carried n, ∃ l, C.Coords l y) ∧ (∀ w < v.P.nodes.val.length, ∃ d,
    IsVec (deg v.P) (deg v.P) (node v.P w).ring (node v.P w).count.val d (v.x.points w)) ∧ ∀ a ∈ given v.P, ∀ i, let ring := (node v.P a.1).ring
      point C v.toSeen a.2.1 i = point C v.toSeen a.1 i + C.lane ring (v.x.publics a.2.2) i
  values : (∀ k a b, ∀ S ∈ sumOf C v k a b, ∀ t ∈ S.terms, ∃ y ∈ value C v o t.1, WholeAt v.P t.1 ∨ ∃ l, C.Coords l y) ∧
    ∀ k ∈ Slots.order v.t, ∀ i < (line v.P k).count.val, ∀ y ∈ lanesOn C v (line v.P k) i, IsWhole (line v.P k).ring ∨ ∃ l, C.Coords l y
  there : Slots.RowsThere v.P v.t v.x ∧ ∀ l < v.t.levels.val.length, Slots.KeptThere v.P v.t v.x l
  idle : ∀ s < v.P.terms.slots.val, v.t.gap.val.getD s none = none → o.gap.getD s 0 = 0
/-- And what ties this state to its messages, and its wires to each other. -/
structure Faithful : Prop extends Standing C v o where
  entry : revealed C v log (place v o) = some (o.word + o.replay.terms.sum)
  lanes : ∀ w i, ∀ S ∈ sumOf C v 3 w i, shownOf v.P w = none → point C v.toSeen w i = whole C v o S + S.constant
  gap : ∀ s < v.P.terms.slots.val, o.gap.getD s 0 =
    (((gaps v.P C.whole).filter (·.2 = s)).map fun a => whole C v o (gap C v a.1 a.2) + (gap C v a.1 a.2).constant).sum -
      if s = 0 ∧ C.whole = .F then ((summed v.P).zipIdx.map fun a => (sumOf C v 5 a.2 0).elim 0 (whole C v o) + ∑ i ∈ Finset.range
        (node v.P a.1.mu.val).count.val, laneWeight C v (a.2, i) * C.lane .Residue (shownAt v.P v.x a.1.place.val) i).sum else 0
  rows : ∀ k ∈ Slots.order v.t, ∀ p ∈ placeOf v.P k, ∀ i < (line v.P k).count.val,
    Sent C v o log p i (sent C v p o.me ((line v.P k).slot.elim 0 (·.val)) (formOn C v k i))
  nodes : ∀ p ∈ v.t.levels.val.zipIdx, ∀ m < (step v.P p.1.val).count.val, let f := (factors C v o).getD 0 0
    Sent C v o log p.1.val m ((o.replay.levels.getD p.2 []).getD m 0 * f - f * (step v.P p.1.val).mask.elim 0 (point C v.toSeen ·.val m))
  lasts : ∀ a ∈ v.t.lasts.val, Sent C v o log a.place.val 0
    (C.weight v.P.terms (step v.P a.place.val).senders.val o.me a.slot.val * o.replay.x.getD a.slot.val 0)
/-- What waits for the answer of the preparer is what it has truly claimed. -/
def Truthful (W : Walk R) : Prop := let j := place v o; let n (i : ℕ) := W.ask.n[i]!; let f := W.factors.getD j []
  match W.wait with
  | .start => W.ask.kind = 0 ∧ f = (List.range v.P.terms.slots.val).map (C.weight v.P.terms (preparers v.P) o.me)
  | .levels left sums => W.ask.kind = 1 ∧ f = factors C v o ∧ (∀ a ∈ v.t.lasts.val.zipIdx, cell left a.2 j = o.replay.x.getD a.1.slot.val 0) ∧
      ∀ s < v.P.terms.slots.val, v.t.rows.val.getD s none ≠ none → cell sums s j = o.replay.rows.getD s 0
  | .sum y => if W.ask.kind = 2 then ∀ S ∈ sumOf C v (n 0) (n 1) (n 2), part C v o S (n 3, n 4) = some (y.getD j 0)
      else if W.ask.kind = 3 then f = factors C v o ∧ y.getD j 0 = term C v o (n 0, n 1)
      else ∀ l, l ≠ o.me → n 0 = 2 ^ o.me + 2 ^ l → y.getD ((listed (n 0)).idxOf o.me) 0 = weighedPads C v o l (n 1, n 2)
  | .term y => W.ask.kind = 4 ∧ y.getD j 0 = (lines C v)[n 2]?.elim 0 (factor C · (n 1)) * rowTerm C v (line v.P (n 0)) (n 1) (lanesOn C v (line v.P (n 0)) (n 1)) f
  | .part y => W.ask.kind = 4 ∧ n 0 ∈ Slots.order v.t ∧ y.getD j 0 = formOn C v (n 0) (n 1) ((line v.P (n 0)).slot.elim 0 (·.val))
  | .pads y => W.ask.kind = 5 ∧ Sent C v o log (n 0) (n 1) (y.getD j 0)
  | .claim q a b => o.me ∈ members W.asked → ∃ key, (q.set, key) ∈ o.covers ++ ((listed (preparers v.P)).map fun l => (2 ^ o.me + 2 ^ l, o.pairs l)) ∧
      (if (listed W.asked).idxOf o.me = 0 then a else b) = spotValue o.setup key q
  | .key q a b => a.by' ≠ b.by' ∧ ∀ e ∈ [a, b], e.by' ∈ members q.set ∧ (e.by' = o.me → ∃ key, (q.set, key) ∈ o.covers ++
      ((listed (preparers v.P)).map fun l => (2 ^ o.me + 2 ^ l, o.pairs l)) ∧ e.values = spotValue o.setup key q)
  | .ties gap => W.ask.kind = 6 ∧ ∀ s < v.P.terms.slots.val, cell gap s j = o.gap.getD s 0
  | _ => True
/-- The true answer to the open question. Under a claim on a key it repeats its values and signs them. -/
def TrueAnswer (W : Walk R) (board : Board) (x : Bytes) : Prop := match W.wait with
  | .claim q a b => let y := if (listed W.asked).idxOf o.me = 0 then a else b
      ∃ sig, x = y ++ sig ∧ sig ≠ [] ∧ Claimed board o.setup q ⟨o.me, y, sig⟩
  | _ => answer C v o W.ask = some x
/-- The value of the preparer on a basic row. -/
def ownRow : Row → R
  | .lane w i => point C v.toSeen w i
  | .carried _ n => (o.carried n).getD 0
  | _ => o.word
/-- The answer x of rank j on ties gives its earlier parts of the gap. -/
def GivesGap (gap : List (List R)) (j : ℕ) (x : Bytes) : Prop :=
  let all := listed (preparers v.P); let parts := gaps v.P C.whole; let sums := if C.whole = .F then (summed v.P).zipIdx else []
  let constants := parts.map (fun a => (Dispute.gap C v a.1 a.2).constant) ++ sums.map fun a =>
    ∑ i ∈ Finset.range (node v.P a.1.mu.val).count.val, laneWeight C v (a.2, i) * C.lane .Residue (shownAt v.P v.x a.1.place.val) i
  let others := if C.whole = .F then (all.erase all[j]!).filter fun l => shared v.P (2 ^ all[j]! + 2 ^ l) ≠ [] else []
  ∃ c ∈ C.takeAll (.replicate ((tieSums C v).length + others.length) True) x, ∀ s < gap.length, cell gap s j =
    ((parts.zipIdx.filter (·.1.2 = s)).map fun a => c.getD a.2 0 + constants.getD a.2 0).sum -
      if s = 0 then (sums.map fun a => c.getD (parts.length + a.2) 0 + constants.getD (parts.length + a.2) 0).sum else 0
/-- The namings that rest on the caller: the owner of a row, and the last test on ties, after all answers have given their gap. -/
def Excused (W : Walk R) (answers : List Bytes) (U : ℕ) : Prop := match W.wait with
  | .term _ | .part _ => U = 2 ^ o.me ∧ ∃ F ∈ v.P.firm, ∃ a ∈ F.owners.val, a.1.val = W.ask.n[0]! ∧ a.2.val = o.me
  | .ties gap => ∀ j < answers.length, GivesGap C v gap j answers[j]!
  | _ => False
end Ring

/-- In one ring. Each question to a true preparer but those on keys has its answer, no step but on a key names it outside Excused or counts it as late, its claims stay
true, and the claim on which it must give an account is its own value. -/
def SparedOn {R T : Type} [CommRing R] (D : ℕ → Dead R T) : Prop := ∀ (v : View R) len o log, let C := D (deg v.P)
  Rules v.toSeen len → Shown v.toSeen → Tested C v → Faithful C v o log → Truthful C v o log (begin C v).2 ∧
  ∀ W, W.Ok C v → Truthful C v o log W →
    (o.me ∈ members W.asked → (∀ q a b, W.wait ≠ .claim q a b ∧ ∀ x y, W.wait ≠ .key q x y) → W.wait ≠ .over → (answer C v o W.ask).isSome) ∧
    ∀ board (U : ℕ) (answers : List (Option Bytes)), (∀ q a b, W.wait ≠ .key q a b) →
      (o.me ∈ members U → ∃ x, answers[(listed U).idxOf o.me]? = some (some x) ∧ TrueAnswer C v o W board x) →
      let y := take C v W log board o.setup U answers
      Truthful C v o log y.2 ∧ (∀ V, y.1 = .late V → ¬ V.testBit o.me) ∧ (∀ V, y.1 = .named V → V.testBit o.me → Excused C v o W answers.reduceOption V) ∧
        ∀ row ring l, y.1 = .accounts row ring l → l.getD (place v o) 0 = ownRow C v o row
/-- **True answers break no identity of the search.** -/
def Spared : Prop := Words64 → SparedOn deadK ∧ SparedOn (fun _ => deadF) ∧ SparedOn (fun _ => deadP) ∧ SparedOn deadL
/-- **The step on a key names no honest holder** and counts none as late. Let each signer in A have claimed truly with the keys of its crew,
and let each member of A that is asked send its point. -/
def KeySpared : Prop := ∀ {R T : Type} [CommRing R] (C : Dead R T) (v : View R) setup seed A k kid log W board q a b (U : ℕ)
    (answers : List (Option Bytes)), Honest.Among v.P.terms A → OneSetup v.P.terms setup seed A k → W.Ok C v → W.wait = .key q a b →
  q.set < 2 ^ v.P.terms.n.val → preparers v.P < 2 ^ v.P.terms.n.val →
  (∀ e ∈ [a, b], e.by' ∈ members A → ∃ c, ∃ o : Own R, IsCrew (k e.by') kid (preparers v.P) c ∧ o.me = e.by' ∧ o.setup = setup ∧
    (∀ l < v.P.terms.n.val, o.pairs l = (keyList c.pairs)[l]!) ∧ o.covers = (nats c.sets.val).zip (keyList c.covers) ∧ Truthful C v o log W) →
  (∀ l ∈ members U ∩ members A, answers[(listed U).idxOf l]? = some (some (kBytes (keyPoint (k l) kid q.set)))) →
  ∀ V, (take C v W log board setup U answers).1 = .named V ∨ (take C v W log board setup U answers).1 = .late V →
    Disjoint (members V) (members A)
/-- **The steps read public values alone.** -/
def PublicSteps : Prop := ∀ {R T : Type} [CommRing R] (C : Dead R T) (v : View R) (x : Mem), x.publics = v.x.publics →
  let u : View R := { v with x := x }; begin C u = begin C v ∧ take C u = take C v

/-! ## From the machines -/
/-- The party y has stood beside the desk D up to a last tally that failed, and has opened its batch. -/
def Failed (aes : Cipher) (d : Dying) (D : Desk) : Prop := ∃ y, Beside aes d.k y D none ∧ y.plan.run = false ∧ D.passed = some false ∧
  D.views.length = rounds y.plan + 1 ∧ d.x = { y.openBatch.2 with asked := d.x.asked } ∧ d.Searched
/-- What the caller owes: the crew of the keys, the view of the state, the sizes and readings of given wires, the streams of a batch, and
lines that read values. -/
structure Owed (d : Dying) : Prop where
  seen : d.b.P = d.x.plan ∧ d.b.x = d.x.mem ∧ d.b.rid = d.x.rid ∧ d.views.val.map (bytes ·.val) = d.x.views ∧
    (∀ r < d.views.val.length, d.b.views r = Slots.view d.views r) ∧
    d.b.link = if d.b.P.link.isSome then Trace.drawn d.b.P d.b.x d.b.rid else none
  keys : ∀ c ∈ d.x.crew, IsCrew d.k d.kid (preparers d.b.P) c
  sizes : (d.b.P.nodes.val.map (·.count.val)).sum < 2 ^ 56 ∧ (d.b.P.link.isSome → d.b.link.isSome)
  streams : ∀ G ∈ d.b.P.regions.val, G.stream = .Source ∨ G.stream = .Mask ∨ G.stream = .Blind
  values : ∀ L ∈ d.b.P.lines.val, ∀ u ∈ L.public, ∀ l, d.b.x.publics u.val ≠ .lanes l
  reads : ∀ w < d.b.P.own_wires.val, ∀ i < (node d.b.P w).count.val, (node d.b.P w).op = .Given → ¬ IsWhole (node d.b.P w).ring →
    (d.b.reads w i).1.length < cap ∧ ∀ a ∈ (.carried 0, (d.b.reads w i).2) :: (d.b.reads w i).1, ReadOk d.b.P (node d.b.P w).ring a
/-- **A party that can be searched meets the premises of its claims.** -/
def Opened : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ d : Dying, let m := deg d.b.P
  Member.Reached aes { d.x with asked := some 0 } → Either d.k → d.Searched → Owed d →
  d.Ok ∧ Passes (deadK m) d ∧ Passes deadF d ∧ Passes deadP d ∧ Passes (deadL m) d
/-- **The desk holds all messages,** the digests of the party before the last round, and its public vectors that are not given. -/
def Logs : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ d D, Either d.k → Failed aes d D → let P := d.x.plan
  D.log.length = rounds P + 1 ∧ (∀ m ∈ D.log, m.length = (members (preparers P)).card) ∧ Logged P (fun r j => (D.log.getD r []).getD j []) ∧
    (∀ r < rounds P, D.views[r]! = d.x.views[r]!) ∧ ∀ u < P.publics.val.length, ¬ (shown P u).given → D.publics u = d.x.mem.publics u
def StandsOn {R T : Type} [CommRing R] (D : ℕ → Dead R T) (aes : Cipher) (d : Dying) : Prop := let C := D (deg d.b.P)
  ∀ i < (ringsOf d.b.P 0).length, (ringsOf d.b.P 0)[i]! = C.whole → ∀ carried, let v := viewIn C d.b i
    (∀ n, Carries C v.toSeen n → ∃ y ∈ carried n, ∃ l, C.Coords l y) → Standing C v (ownIn C aes d carried i)
/-- **A party that can be searched has the state of a true preparer.** -/
def Stood : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ (d : Dying) (O : Type) (J : firm.dispute.Outer O) a,
  Member.Reached aes { d.x with asked := some 0 } → Either d.k → d.Searched → Owed d → IsOuter J a d.b →
  StandsOn deadK aes d ∧ StandsOn (fun _ => deadF) aes d ∧ StandsOn (fun _ => deadP) aes d ∧ StandsOn deadL aes d
/-- Each shown wire belongs to one mask. Programs keep this rule, and FirmOk does not hold it. -/
def OwnWires (P : Plan) : Prop := ((given P).map (·.2.1)).Nodup
/-- Lines and places belong together, and each test holds all lines of its class. Programs keep these rules, and FirmOk does not hold them. -/
structure LinesAt (P : Plan) : Prop where
  same : ∀ k < P.lines.val.length, ∀ p ∈ placeOf P k, let s := step P p; let L := line P k
    s.form = some L.form ∧ s.dot = L.dot ∧ s.parts = L.parts ∧ Build.Rowed s L ∧ lineOf P p = some k ∧
      ∀ d ∈ dealers P, ∀ w ∈ rowWires L, w ∉ nats [d.left, d.right, d.claims, d.last]
  packed : ∀ p < P.steps.val.length, (step P p).packed.isSome → (lineOf P p).isSome
  tested : ∀ t ∈ (tallies P)[0]!.tests.val, ∀ k < P.lines.val.length, classOf (line P k).ring = classOf t.ring → k ∈ Slots.order t
/-- The wires that the link gives differ. -/
def OwnLate (P : Plan) : Prop := ((dealers P).flatMap fun d => nats [d.left, d.right, d.claims, d.last]).Nodup
/-- The states of a batch whose caller gives each wire and each public vector once, and no wire of the link. -/
inductive GivenOnce (aes : Cipher) : Member → Prop
  | start k c s q (held : Slice U8) P (coins : Array U8 64#usize) x out : Either k → FirmOk P → Manned P.terms c →
      q.body.val.length < 2 ^ 32 → Member.start aes k c s q (bytes held.val) P (bytes coins.val) = .ok (x, out) → GivenOnce aes x
  | take x k (reply : Slice U8) a : GivenOnce aes x → Either k → x.take aes k (bytes reply.val) = .ok a → GivenOnce aes a.2
  | send x k a : GivenOnce aes x → Either k → x.send aes k = .ok a → GivenOnce aes a.2
  | settle x : GivenOnce aes x → GivenOnce aes x.settle.2
  | close x : GivenOnce aes x → GivenOnce aes x.close
  | openBatch x : GivenOnce aes x → GivenOnce aes x.openBatch.2
  | gift x y : GivenOnce aes x → Gift x.toParty y → (∀ w, (x.mem.points w).There → y.mem.points w = x.mem.points w) →
      (∀ u, (x.mem.publics u).There → y.mem.publics u = x.mem.publics u) →
      (∀ d ∈ dealers x.plan, ∀ w ∈ nats [d.left, d.right, d.claims, d.last], y.mem.points w = x.mem.points w) → GivenOnce aes (x.on y)
/-- The given wires of this class are the sums that the signing layer names, and the side of a sum place is μ plus the reply. -/
def ReadsHold {R T : Type} [CommRing R] (C : Dead R T) (v : View R) (o : Own R) : Prop :=
  (∀ n, Carries C v.toSeen n → ∃ y ∈ o.carried n, ∃ l, C.Coords l y) ∧ (∀ w < v.P.own_wires.val, (node v.P w).op = .Given → ∀ i,
    ∀ S ∈ sumOf C v 3 w i, point C v.toSeen w i = whole C v o S + S.constant) ∧
  (C.whole = .F → ∀ a ∈ summed v.P, ∀ w ∈ sides v.P a.tie.val, ∀ i < (node v.P w).count.val,
    point C v.toSeen w i = point C v.toSeen a.mu.val i + C.lane .Residue (shownAt v.P v.x a.place.val) i)
def FaithfulOn {R T : Type} [CommRing R] (D : ℕ → Dead R T) (aes : Cipher) (d : Dying) (E : Desk) : Prop := let C := D (deg d.b.P)
  ∀ i < (ringsOf d.b.P 0).length, (ringsOf d.b.P 0)[i]! = C.whole → ∀ carried, let v := viewIn C d.b i; let o := ownIn C aes d carried i
    ReadsHold C v o → Faithful C v o fun r j => (E.log.getD r []).getD j []
/-- **A party beside the desk is faithful.** -/
def Faithfully : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ d E (O : Type) (J : firm.dispute.Outer O) a,
  GivenOnce aes { d.x with asked := some 0 } → Either d.k → Failed aes d E → Owed d → IsOuter J a d.b → OwnWires d.b.P → OwnLate d.b.P →
  LinesAt d.b.P →
  FaithfulOn deadK aes d E ∧ FaithfulOn (fun _ => deadF) aes d E ∧ FaithfulOn (fun _ => deadP) aes d E ∧ FaithfulOn deadL aes d E

end Refine.SeedEngineFirm.Dispute
