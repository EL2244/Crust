import Refine.SeedEngineFirm.Statement.HonestCheck
import Refine.SeedEngineFirm.Statement.HonestDesk
import Refine.SeedEngineFirm.Statement.HonestRound
import Refine.SeedEngineFirm.Statement.HonestRows
import Refine.SeedEngine.Statement.HonestRun
/-! # Each tally of an honest batch or run passes

These claims read no code. All preparers follow the machine of a party, beside the coordinator. A table lists their points, the values of
wires and the public vectors. -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)

/-- The points of holder j in the table, with the public vectors. -/
def pointsOf (T : Table) (j : ℕ) : Mem := { T.mem with points := T.points j }
/-- A call on one party between two messages: settle, a gift that is no note of the lock, or the filling of an audit. -/
inductive Alone (x : Member) : Member → Prop
  | settle y : x.settle = (.ok (), y) → Alone x y
  | gift y : Gift x.toParty y → (∀ p ∈ locks x.plan, y.mem.handed p = x.mem.handed p) → Alone x (x.on y)
  | pour t Q s u y : Stands Q s u → Alike Q x.plan t → x.pour t x.me u = (.ok (), y) → Alone x y
/-- The plan, the states of all preparers and of the coordinator, and the messages that are on their way. The preparers of a batch hold crews
of their keys k. All arrives as it was sent, and no step is refused. The table holds the points and public vectors of each party after it
starts, sends, takes a reply or grows. -/
inductive Together (aes : Cipher) (k : ℕ → keys.Keys) (T : Table) : Plan → (ℕ → Member) → Desk → Option (ℕ → Bytes) → Prop
  | start P (c s : ℕ → _) q (held : Slice U8) (coins : ℕ → Array U8 64#usize) x m : FirmOk P → q.body.val.length < 2 ^ 32 →
      (∀ j ∈ members (preparers P), IsCrew (k j) (bytes q.kid.val) (preparers P) (c j) ∧
        Member.start aes (k j) (c j) (s j) q (bytes held.val) P (bytes (coins j).val) = .ok (x j, m j)) →
      Together aes k T P x (blank (firmName q (bytes held.val)) 0) (some m)
  | «open» P (id : Array U8 64#usize) (names : Slice (Array U8 64#usize)) (coins : ℕ → Array U8 64#usize) x : FirmOk P →
      (∀ j ∈ members (preparers P), Member.open aes (k j) (bytes id.val) (names.val.map (bytes ·.val)) P (bytes (coins j).val) = .ok (x j) ∧
        Within (x j).mem (pointsOf T j)) → Together aes k T P x (blank (bytes id.val) 1) none
  | send P x D m y : Together aes k T P x D none →
      (∀ j ∈ members (preparers P), (x j).send aes (k j) = .ok (.ok (m j), y j) ∧ Within (y j).mem (pointsOf T j)) → Together aes k T P y D (some m)
  | reply P x D m b replies D' y : Together aes k T P x D (some m) → answer P D ((listed (preparers P)).map m) b = (.ok replies, D') →
      (∀ j ∈ members (preparers P), (x j).take aes (k j) replies[rank (x j)]! = .ok (.ok (), y j) ∧ Within (y j).mem (pointsOf T j)) →
      Together aes k T P y D' none
  | grow P x D Q y : Together aes k T P x D none → FirmOk Q →
      (∀ j ∈ members (preparers P), (x j).grow aes (k j) Q = (.ok (), y j) ∧ Within (y j).mem (pointsOf T j)) →
      Together aes k T Q y { D with publics := fun p => if p < P.publics.val.length then D.publics p else .none } none
  | alone P x D j y : Together aes k T P x D none → j ∈ members (preparers P) → Alone (x j) y → Together aes k T P (Function.update x j y) D none
  | given P x D o i v : Together aes k T P x D o → (shown P i).given → Together aes k T P x { D with publics := Function.update D.publics i v } o

/-- Rules that FirmOk does not list. Each shown wire has one place, and each place of a check serves once. The mask of a level lies in slot 0,
and the blinds of a sum take the same pieces in all slots. -/
structure Sited (P : Plan) : Prop where
  wires : (P.steps.val.flatMap fun s => s.out.toList ++ s.also.val.map (·.2)).Nodup
  checks : ((tallies P).flatMap fun c => c.tests.val.flatMap fun t => nats t.levels.val ++ t.lasts.val.map (·.place.val)).Nodup
  tests : ∀ c ∈ tallies P, ∀ t ∈ c.tests.val, (∀ p ∈ t.levels.val, ∀ a ∈ (step P p.val).mask, (node P a.val).slot.val = 0) ∧
    ∀ l ∈ [t.rows.val, t.gap.val], ∀ a b G H i n, some a ∈ l → some b ∈ l → (node P a.val).op = .Drawn G i → (node P b.val).op = .Drawn H n →
      i = n ∧ region P G.val = { region P H.val with slot := (region P G.val).slot, copy := (region P G.val).copy }
/-- A notion in the ring of the test t, with its points and slots. -/
def InRing (P : Plan) (t : Test) (X : ∀ {R T : Type} [CommRing R], Field R T → (ℕ → R) → (ℕ → R) → Prop) : Prop := match t.ring with
  | .K => X fieldK (pointE (deg P)) (slotE P.terms)
  | .F => X fieldF Check.pointF Check.slotF
  | .L n => X (fieldL (deg P) n.val) (pointZ (deg P) n.val) (slotZ P.terms n.val)
  | _ => X fieldP (inP <| pointS ·) (inP <| - ·)
/-- In each ring of check c the table shares what the rows read, and the rows hold on its values. The gap of the ties, under the weights that
the parties x hold, is shared and adds up to zero. -/
def Sound (T : Table) (P : Plan) (c : ℕ) (x : ℕ → Member) : Prop := ∀ i < (ringsOf P c).length, let t := testAt P c i
  InRing P t fun C pt slot => RowsOn C pt slot P t (pointsOf T) T.mem ∧ RowsHold C P t T.mem ∧
    GapOn C pt slot P t fun j => Member.gap { x j with mem := pointsOf T j } c i
/-- The coin of a level in round r, from the digest g, is a node. -/
def NodeIn (P : Plan) (g : Bytes) (r : ℕ) : Prop := ∃ c < (tallies P).length, ∃ t ∈ (tallies P)[c]!.tests.val,
  t.weighed.val < r ∧ r ≤ t.weighed.val + t.levels.val.length ∧
    InRing P t fun C _ _ => ∃ a ∈ C.draw (coinsOf g c t.ring) 1 0, Meets C.nodes (a.1.getD 0 0)

/-- **Each tally passes.** Let all preparers hold keys of one set-up and send the reveal of check c in round r, on a table that is sound for c.
Then the coordinator answers with a pass. Outside an audit, which ends with its reveal, each party reads the pass wherever take does not
halt, and takes the reply unless a coin of this round is a node. -/
def TallyPasses : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ P setup seed k T x D m r c (b : Bytes), let U := preparers P
  OneSetup P.terms setup seed U k → (∀ j ∈ members U, Either (k j)) → Sited P → Together aes k T P x D (some m) →
  (∀ j ∈ members U, (x j).done + 1 = r) → revealIn P r = some c → Sound T P c x → b.length = appended P r →
  ∃ replies D', answer P D ((listed U).map m) b = (.ok replies, D') ∧ D'.passed = some true ∧ (¬ IsAudit P → ∀ j ∈ members U, ∀ a,
    (x j).take aes (k j) replies[rank (x j)]! = .ok a → a.2.passed[c]? = some true ∧ (a.1 = .ok () ∨ NodeIn P D'.g r))

/-! ## The rows of places -/
/-- The table shares wire w in slot s with degree f. -/
def SharedIn (T : Table) (P : Plan) (s w : ℕ) : Prop :=
  Shared P (node P w).ring (node P w).count.val s (preparers P) P.terms.f.val (T.points · w) (T.values w)
/-- The mask and all wires of the form of a place are shared in its slot, and further parts in theirs. Its senders decode the degree of the form. -/
def Backs (T : Table) (P : Plan) (s : Step) : Prop := ∀ f ∈ s.form,
  (∀ w ∈ nats s.mask.toList ++ reads f ++ dotWires s, SharedIn T P s.slot.val w) ∧ (∀ w ∈ nats s.parts.val, SharedIn T P (node P w).slot.val w) ∧
  (if s.inner.isSome then 3 else if s.dot.isSome ∨ f.products.val ≠ [] ∨ f.star.isSome then 2 else 1) * P.terms.f.val ≤ decoded P s
/-- The reply to a place is its value on the table: the form less the mask, and further parts. -/
def Shows (T : Table) (s : Step) : Prop :=
  ∀ u ∈ s.public, T.publics u.val = s.parts.val.foldl (fun v a => v.add (T.values a.val)) (masked T.values s .none)
/-- **Replies show values.** If the table backs all places, each place with a form shows its value once its round is past. -/
def RepliesShow : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ P setup seed k T x D o, let U := preparers P
  OneSetup P.terms setup seed U k → (∀ j ∈ members U, Either (k j)) → Together aes k T P x D o → (∀ s ∈ P.steps.val, Backs T P s) →
  ∀ s ∈ P.steps.val, s.form.isSome → (∀ j ∈ members U, s.round.val ≤ (x j).done) → Shows T s
/-- The line is the row of the place s, which is not early. -/
def Repeats (L : Line) (s : Step) : Prop := s.form = some L.form ∧ L.dot = s.dot ∧ L.parts = s.parts ∧ s.inner = none ∧ Build.Rowed s L
/-- **The rows of places hold.** Let u list some lines of a test t. Let each repeat a past place, which is backed and shows its value, and whose
wire is shared in its slot. Then their rows hold on the table. So RowsHold rests on own claims, copied lines and the rows of the link and of early places. -/
def PlaceRows : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ P setup seed k T x D o, let U := preparers P
  OneSetup P.terms setup seed U k → (∀ j ∈ members U, Either (k j)) → Sited P → Together aes k T P x D o →
  ∀ c ∈ tallies P, ∀ t ∈ c.tests.val, ∀ u : Test,
  (∀ i ∈ Slots.order u, i ∈ Slots.order t ∧ ∃ s ∈ P.steps.val, Repeats (line P i) s ∧ (∀ j ∈ members U, s.round.val ≤ (x j).done) ∧
    Backs T P s ∧ Shows T s ∧ ∀ o ∈ s.out, SharedIn T P s.slot.val o.val) →
  InRing P t fun C _ _ => RowsHold C P u T.mem

end Refine.SeedEngineFirm.Honest
