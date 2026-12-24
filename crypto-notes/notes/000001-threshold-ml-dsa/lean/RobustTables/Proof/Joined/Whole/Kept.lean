import RobustTables.Proof.Joined.Whole.Defs
import RobustTables.Proof.Batches.Leaves.Steady

/-! # All tools on messages: values under fixed functions, and the invariants -/
noncomputable section
namespace RobustTables.Whole.Knit.Hop
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (PairKeys IsPad Keys logged)
open RobustTables.Both (Links Records recordOf Seats)
open Adaptive.Records (Scheme)
open Firm Batch
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
variable (Z : Setup E J) (a : Under E J) (t : PairKeys Y.firm)

/-! ## Values -/
/-- The streams that honest parties read under a description. -/
def streamsOf (e : Eng E) (d : Told F) : F.Streams := (e.2.table (d.order.program (Z.X.layout d.order))).src d.rid
/-- The pieces of the mask of an attempt. -/
def pieceOf (L : Book' C C' J) (n : Name) : Sets p.Party p.f → Fin 256 → Short := update (((L.fixed.map fun y : _ × Beside Y => y.2.1).getD 0) n) C' (a.hidden n)
/-- The true values under the wires. -/
def worldOf (s : Inside E J.toJoint) (L : Book' C C' J) (src : Sources Y) (side : Y.firm.Side) : World J.toJoint C :=
  let o : Values F.R := values Z.key {}; let T := s.1.1.track
  { rest := ({ named L src side with
        values := { s₁ := o.s₁, gram := o.gram }, pair := t, key := some Z.key
        keys n := if n ∈ src.attempts.map (·.1) then a.low (.inr (.inr n)) else 0
        masks d := if d ∈ src.disputes then latesOf a.low (.inr d) else 0 },
      { under := ⟨0, Z.key.2, 0⟩, known := T.known, offers := fun b => if b ∈ src.runs then T.offers b else none, words := Z.w, tally := Z.t })
    pieces n := if n ∈ src.attempts.map (·.1) then pieceOf a L n else 0
    streams n := (src.batches[n]?).elim (fun _ => (default, 0)) (streamsOf Z s.2) }
/-- What the simulator holds of them. -/
def falseOf (L : Book' C C' J) (src : Sources Y) (side : Y.firm.Side) : World J.toJoint C :=
  { rest := ({ named L src side with
        pair e := if Meets C e then t e else 0
        masks d := if d ∈ src.disputes then fun e => if Meets C e then latesOf a.low (.inr d) e else 0 else 0 },
      { known := L.known, offers := fun b => if b ∈ src.runs then (L.offers b).map (·, 0) else none })
    pieces n := if n ∈ src.attempts.map (·.1) then ((L.fixed.map fun y : _ × Beside Y => y.2.1).getD 0) n else 0
    streams n := (src.batches.map fun d => withRounds ((L.fixed.map (·.1.src d.rid)).getD fun _ => (default, 0)) (Z.υ d.rid d.order.crew)).getD n
      fun _ => (default, 0) }
/-- The party is honest and has sent the values of the claim. -/
def Sent' (s : Inside E J.toJoint) (j : p.Party) (c : Y.firm.Fore ⊕ Y.firm.Aft) : Prop := j ∉ C ∧ c.elim (· ∈ s.1.1.said j) (· ∈ s.1.1.home.held.told j)
/-- The party holds the list, has answered its dispute, and l is another signer. -/
def Holding (s : Inside E J.toJoint) (j : p.Party) (n : Name) (l : p.Party) : Prop :=
  ∃ y ∈ s.1.1.home.held.answered j n, (j, n) ∈ s.1.1.home.held.holds ∧ l ∈ y.1.view.list.signers.erase j
/-- The statement for a matter, if the party has sent its values. -/
def statedOf (s : Inside E J.toJoint) (L : Book' C C' J) (j : p.Party) : J.Matter → Option (Statement J)
  | .inl c => if Sent' s j c then some fun r => Groups.lone (Whole.wider (Joint.wider (Sworn.statementOf J.Y a.low (L.slots j) j c)) r) else none
  | .inr y => if L.records j y.1 = some y.2 then some (wider (J.account y.1 j y.2)) else none
/-- The public record after a move. -/
def logAfter (L : Book' C C' J) : (x : Chain.Act E J.R) → x.Reply → Book' C C' J
  | .run x, r => { L.after Z.X (.run x : Chain.Act E J.R) r with records := recordOf a.links L.records x r }
  | x, r => L.after Z.X x r
/-- What the dealer gives to j, from the named points m. -/
def dealtTo (C' : Sets p.Party p.f) (key : Key) (m : Named F.R) (j : p.Party) : Named F.R where
  s₁ := fun t _ l => F.R.ptsQ.fill (F.R.lanes.x t) C'.1 (key.2.1 l) (m.s₁ t · l) j
  gram := fun i _ => F.R.ptsL.fill 0 C'.1 (F.R.up (Row.three.gain * gram key.2 i)) (m.gram i) j
/-- The points that a description gives to j. -/
def heldOf (e : Eng E) (d : Told F) (j : p.Party) : Mine F := learn Y (fun _ => {}) d.rid d.order.crew (d.result Z.X (streamsOf Z e d) j)
/-- The points without those that come with the reply of the run. -/
def bare (m : Named F.R) : Named F.R := { m with second := 0 }
/-- The points of j of the keys of an attempt. -/
def keysAt (L : Book' C C' J) (n : Name) (j : p.Party) : Y.firm.Keys :=
  keyPoints C'.1 (((L.fixed.map fun y : _ × Beside Y => y.2.2).getD 0) n) n (a.low (.inr (.inr n))) j
/-- What the steps of j in the run on the batch b read, once it stands. -/
def groundOf (s : Inside E J.toJoint) (L : Book' C C' J) (j : p.Party) (b : Name) : Option J.R.Ground :=
  s.1.1.track.known.bind fun k => (s.1.1.track.offers b).bind fun o => (L.kept j b).map fun d =>
    Chain.ground C' Z.key k o (fun n => if n ∈ Y.firm.attempts b ∧ d.order.Makes Y d.rid (.attempt n) then pieceOf a L n else 0) (heldOf Z s.2 d j) j
/-- The entry of j in the tally on the view u. -/
def entryOf (G : J.R.Ground) (b : Name) (j : p.Party) (u : J.R.Sight) : (J.R.tallying C).Entry :=
  Tallying.real Z.t (.enter u.last j ⟨Y.crew b, univ, u.name⟩ (Chain.entering C' u G b j))

/-! ## Invariants -/
/-- The state without the record of ideal signatures. -/
def wiped (s : Inside E J.toJoint) : Inside E J.toJoint := (({ s.1.1 with home := { s.1.1.home with held := { s.1.1.home.held with signed := ∅ } } }, s.1.2), s.2)
/-- The description holds the request, the name and the strings that the run has taken. -/
structure Follows (X : Rules F C C') (d : Told F) (v : (F.setting C C').Live) : Prop where
  prog : v.req.prog = d.order.program (X.layout d.order)
  rid : v.view.rid = d.rid
  len : v.view.len = d.replies.length
  read : ∀ r (h : r < d.replies.length), (X.read v.req.prog (r + 1) d.replies[r]).map (v.req.prog.keep (r + 1)) = some (v.view.seen.step (r + 1)).e
/-- The public record follows the parties of batches. -/
structure Engine (fix : Option ((F.setting C C').Table × Beside Y)) (salts : p.Party → ℕ) (runs : p.Party → ℕ → Option (Told F)) (e : Eng E) : Prop where
  known : e.2.known.map (·.1) = fix.map fun k P => { k.1 with src := fun rid => withRounds (k.1.src rid) (Z.υ rid P.preparers) }
  count : e.2.count = salts
  asked : ∀ j n d, runs j n = some d → fix ≠ none ∧ ∃ y, Z.X.request y = some d.order
  live : ∀ j n v, e.2.runs j n = some v → ∃ d, runs j n = some d ∧ Follows Z.X d v
  sound : Leaves.Steadily.Sound e.1 e.2
/-- The public record follows the memory of the holders. -/
structure Ties (s : Chain.Hall J.R) (L : Book' C C' J) : Prop where
  fixed : s.home.fixed = L.fixed.map (·.2)
  salts : s.home.salts = L.salts
  runs : ∀ j n, s.home.runs j n = (L.runs j n).map fun d => (d.rid, d.order)
  known : L.known = s.track.known
  offers : ∀ b, L.offers b = (s.track.offers b).map (·.1)
  takers : ∀ b, (s.home.takers b).Nonempty ↔ ∃ j, L.kept j b ≠ none
  set : s.home.set = fun _ => none
  named : s.home.held.desk.named = fun _ => none
  keyed : s.home.held.desk.book.key ≠ none → s.home.held.desk.book.keyed
  dealt : L.dealt = none ↔ s.home.held.desk.book.key = none
  has : ∀ j y, y ∈ s.home.has j ↔ ∃ b d, L.kept j b = some d ∧ d.order.Makes Y d.rid y
/-- The run of j on b is over, and its points of the second form come from the reply in its record. -/
def Lifted (s : Chain.Hall J.R) (L : Book' C C' J) (j : p.Party) (b : Name) : Prop := (∃ u, s.track.runs j b = some (u, .over)) ∧
  ∃ r, L.records j b = some r ∧ ∀ n ∈ Y.firm.attempts b, (s.home.mine j (some (.attempt n))).second = fun c _ => lifted (pieceOf a L n) (r.now.first.1 n) c j
/-- Sums and single keys that were sent are those of the description and of the named points. -/
def Said (s : Inside E J.toJoint) (L : Book' C C' J) (j : p.Party) : Y.firm.Fore → Prop
  | .sums n K u y => ∃ d, L.kept j (Y.batch (.attempt n)) = some d ∧
      y = sums {j} (heldOf Z s.2 d j (some (.attempt n))) (fun _ => keysAt a L n j) n 0 0 0 (a.low (.inr (.inl (.blend n K u)))) j
  | .keys n y => L.fixed ≠ none ∧ y = keysAt a L n j
/-- What each party holds. -/
structure Own (s : Inside E J.toJoint) (L : Book' C C' J) : Prop where
  dealt : ∀ m, L.dealt = some m → (∀ i l, m.gram i l ∈ F.R.up.range) ∧ ∀ j, s.1.1.home.mine j none = dealtTo C' Z.key m j
  kept : ∀ j b d, L.kept j b = some d → b = Y.lot d.rid d.order.crew ∧ (∃ y, Z.X.request y = some d.order) ∧ L.fixed ≠ none ∧
    s.1.1.home.front.stage j b ≠ .fresh ∧ s.1.1.home.front.stage j b ≠ .locked ∧
    ∀ y, Y.batch y = b → bare (s.1.1.home.mine j (some y)) = heldOf Z s.2 d j (some y)
  ready : ∀ j b, s.1.1.home.front.stage j b = .ready ∨ s.1.1.home.front.stage j b = .passed → L.kept j b ≠ none
  passed : ∀ j b, s.1.1.home.front.stage j b = .passed → Lifted a s.1.1 L j b
  marks : ∀ j y, s.1.1.home.held.desk.book.mark j y ≠ none → L.kept j (Y.batch y) ≠ none ∧ ∀ n, y = .attempt n → Lifted a s.1.1 L j (Y.batch y)
  said : ∀ j, ∀ c ∈ s.1.1.said j, Said Z a s L j c
/-- The desk on which a party with the points m acts. -/
def deskOf (W : Y.firm.Held) (m : Mine F) : Desk F.R := { W.desk with named := fun y => some (m y) }
variable (C) in
/-- What holds of the record after the message, on the own points of each party. -/
structure Rear (key : Key) (a : All Y.firm) (W : Y.firm.Held) (mine : p.Party → Mine F) : Prop where
  marks : ∀ j y, W.desk.book.mark j y ≠ none → W.desk.book.key ≠ none
  lists : ∀ j n o, W.desk.book.lists j n = some o → W.seen j n = some o
  seen : ∀ j n o, W.seen j n = some o → o.view.list.coin = n ∧ After.Stands (X := Y.firm) W.desk j o.view ∧ o.chals.length = o.view.total ∧ o.sent = done o.view ∧
    Regular o.view
  answered : ∀ j n d ψ, W.answered j n = some (d, ψ) → ∀ l ∈ d.view.list.signers.erase j, ψ l = After.sketchOf C (wiresOf a) (latesOf a) d s(j, l)
  told : ∀ j, ∀ c ∈ W.told j, After.About W.desk j c ∧ After.Holds {j} (key.1, 0) (wiresOf a) (latesOf a) (deskOf W (mine j)) {} j c
  rows : ∀ j d m ψ, .row d m ψ ∈ W.told j → Regular d.view ∧ W.answered j d.view.list.coin = some (d, ψ)
/-- What holds of the runs, their seats and their records. -/
structure Ran (s : Inside E J.toJoint) (L : Book' C C' J) : Prop where
  seats : ∀ j b u, s.1.1.track.runs j b = some (u, .committed) → ∃ G ∈ groundOf Z a s L j b, ∃ x, s.1.2.1.seat u.last j = some x ∧ x.m = entryOf Z G b j u
  runs : ∀ j b, s.1.1.track.runs j b ≠ none → L.records j b ≠ none
  records : ∀ j b r, L.records j b = some r → (∃ u ph, s.1.1.track.runs j b = some (u, ph) ∧ (ph ≠ .over → u = r.now)) ∧
    ∃ G ∈ groundOf Z a s L j b, (∀ y ∈ r.said, y.2 = Wording.real Z.w (y.1.sending C {j} G b j)) ∧ ∀ e ∈ r.entry, e = entryOf Z G b j r.now ()
/-- All invariants of the game below and the public record. -/
structure Kept (s : Inside E J.toJoint) (L : Book' C C' J) : Prop where
  engine : Engine Z L.fixed L.salts L.runs s.2
  ties : Ties s.1.1 L
  own : Own Z a s L
  rear : Rear C Z.key a.low s.1.1.home.held s.1.1.home.mine
  ran : Ran Z a s L
/-- What was named or kept stays. -/
structure Grew (s : Inside E J.toJoint) (L : Book' C C' J) (s' : Inside E J.toJoint) (L' : Book' C C' J) : Prop where
  dealt : L.dealt ≠ none → L'.dealt = L.dealt
  fixed : L.fixed ≠ none → L'.fixed = L.fixed ∧ s'.2.2.table = s.2.2.table
  known : s.1.1.track.known ≠ none → s'.1.1.track.known = s.1.1.track.known
  offers : ∀ b, s.1.1.track.offers b ≠ none → s'.1.1.track.offers b = s.1.1.track.offers b
  kept : ∀ j b, L.kept j b ≠ none → L'.kept j b = L.kept j b
variable (g : Fns E J)
/-- What holds of signatures and accounts. -/
structure Books (s : Inside E J.toJoint) (L : Book' C C' J) (O : Oath J C) (A : Acts C J) (b : Keys J.Y) (N : Note C J) : Prop where
  fair : ¬ A.foul
  shown : ∀ j ∈ b.shown, j ∈ C
  signed : ∀ j m, (j, m) ∈ b.signed →
    (∃ src st S t k, let z : Summary J C := ⟨j, src, st, S, t, fun _ => [], fun _ => (0, 0)⟩
      m = J.Y.code (.summary j (more g (.summary z))) ∧ Asked g N (.summary z) ∧ O.fixed = some k ∧ L.Stands Z.many src ∧
      A.proved j st = some (S, fun l => withKnown k.2 j st S l (hand Z.X src (worldOf Z (mid g) (keysIn g) s L src k.1) l), some t)) ∨
    ∃ l d, m = J.Y.code (.sketch j (more g (.sketch s(j, l) d)) (After.sketchOf C (wiresOf (mid g).low) (latesOf (mid g).low) d s(j, l))) ∧ Asked g N (.sketch s(j, l) d)
  proved : ∀ j st, A.proved j st ≠ none → ∃ c, O.proved j c ≠ none ∧ Asked g N (.name j c) ∧ more g (.name j c) = st
  first : ∀ j sm y, A.first j sm = some y → ∃ z k, z.prover = j ∧ Asked g N (.summary z) ∧ more g (.summary z) = sm ∧ O.fixed = some k ∧
    L.Stands Z.many z.sources ∧ y = z.points Z.X k.2 (worldOf Z (mid g) (keysIn g) s L z.sources k.1) sm
/-- The two games hold one record. Here g gives the functions of the simulation. -/
structure Tied (l : Left E J) (r : Right E J) : Prop where
  state : l.1.1 = wiped r.2.2.2.2.1
  log : l.1.2.1 = r.1.1
  oath : l.1.2.2 = r.1.2
  said : l.2.1.said = r.2.1.said
  book : l.2.2.1 = r.2.2.1
  kept : Kept Z (mid g) r.2.2.2.2.1 r.1.1
  books : Books Z g r.2.2.2.2.1 r.1.1 r.1.2 l.2.1 r.2.2.1 r.2.2.2.1
/-- On this call both games give one reply, unless a bad event has come. -/
def Matches (g g' : Fns E J) (x : Bytes ⊕ Deed E J) : Prop := ∀ l r, Tied Z g' l r →
  Coupled (fun u v => Bad (keysIn g') v.2.2.2.2.1 ∨ u.1 = v.1 ∧ Tied Z g' u.2 v.2) 1 0 (left Z g x l) (right Z g' x r)
/-- The premises of all claims. -/
structure Good (ε : ℝ) : Prop where (tied : Chain.Tied E J.R Z.X ε) (ok : J.Ok C)

end RobustTables.Whole.Knit.Hop
