import Refine.Freshet.Statement.Prepare.Holds
/-!
# The claims on the code of the preparation

One claim for each step of a party and of the coordinator. The parts that they call have one lemma each in
Refine.Freshet.Proof.Prepare. Incoming bytes are any strings of under 2^61 bytes, and values that the host passes have the
bounds that each claim names. Each claim gives the whole result: the reply, the next state with its invariant, or the kind of
refusal. A party's state refuses a group with another seed or another hash of members. A party's claims take a group whose members
fit its setting, and the coordinator's take its states on the group on which their session began. Prepare.Guards says what the calls refuse.
-/
noncomputable section
namespace Refine.Freshet.Prepare
open Aeneas Aeneas.Std Result Common Rust freshet Spec Classical
open Refine.RangeKeys (fq Red Wide Gives Moves Replies A32 A64 Strings)
open Refine.RangeKeys.Spec (numbers)
open freshet.prepare

/-- A party's state keeps its invariant for a group with its mark. With another mark, each step refuses. -/
def Own (g : Group) (group : Std.Array U8 96#usize) (I : Prop) : Prop := bytes group.val = g.mark → I
variable (O : Oracles)

/-- The group from the deployment's domain, and shapes on any values of their fields. -/
def Groups : Prop :=
  (∀ [X : Ext] x s m (domain : A32), Under X O x s → shape.Group.new x m domain ⦃ r =>
    let ρ := fix 32 (bytesG O "freshet/rho" (bytes domain.val) 32); GroupIs r ⟨s, membersOf m, ρ, O.mat ρ⟩ ∧
      Refine.Nilas.Within q 6 r.basis.column.val ∧ Refine.Nilas.modQ 6 r.basis.column.val = ShortLived.column (O.mat ρ) ⦄) ∧
  (∀ note first views span, shape.Shape.new note first views span ⦃ r =>
    shapeOf r = ⟨bytes note.val, first.val, views.val, span.val, 48, 15, 0⟩ ⦄) ∧
  ∀ x : shape.Shape, (∀ keys, x.terms keys ⦃ τ => termsOf τ = (shapeOf x).terms (bytes keys.val) ⦄) ∧
    (Wide → Short x.note.val → x.encode ⦃ r => bytes r.val = (shapeOf x).bytes ⦄) ∧
    ∀ grp g, Wide → GroupIs grp g → x.fits grp ⦃ r =>
      r = if g.m.Fit g.s ∧ (shapeOf x).Fits g then .Ok () else .Err .Malformed ⦄

variable (g : Group)
/-- The sizes of a group, and those of a shape that fits. -/
def Sizes : Prop := Wide → ∀ grp, GroupIs grp g →
  shape.Group.«name» grp ⦃ r => bytes r.val = g.mark ⦄ ∧ grp.roots_at ⦃ r => r.val = g.rootsAt ⦄ ∧
  grp.scores_at ⦃ r => r.val = g.scoresAt ⦄ ∧ grp.scores ⦃ r => r.val = g.scores ⦄ ∧ grp.header_len ⦃ r => r.val = g.headerLen ⦄ ∧
  grp.width ⦃ r => r.val = g.s.width ⦄ ∧ grp.shown_join_len ⦃ r => r.val = g.shownJoinLen ⦄ ∧
  (∀ S : Slice U8, grp.rising S ⦃ b => b = true ↔ g.s.Rising (nats S.val) ⦄) ∧
  (∀ i : Usize, i.val ∈ g.s.parties → grp.low_base i ⦃ r => Red r.val ∧ fq r.val = g.lowBase i.val ⦄ ∧
    grp.high_base i ⦃ r => Red r.val ∧ fq r.val = g.highBase i.val ⦄ ∧
    ∀ l : Usize, l.val ∈ g.s.parties → grp.streams i l ⦃ b => b = true ↔ g.Streams i.val l.val ⦄) ∧
  ∀ x : shape.Shape, let sh := shapeOf x; sh.Fits g →
    x.keys ⦃ r => r.val = sh.keys ⦄ ∧ x.key_lots ⦃ r => r.val = sh.keyLots ⦄ ∧ x.kept grp ⦃ r => r.val = sh.kept g ⦄ ∧
    x.lots grp ⦃ r => r.val = sh.lots g ⦄ ∧ x.spares ⦃ r => r.val = sh.spares ⦄ ∧ x.opened ⦃ r => r.val = sh.opened ⦄ ∧
    x.openings_at grp ⦃ r => r.val = sh.openingsAt g ⦄ ∧ x.master_at grp ⦃ r => r.val = sh.masterAt g ⦄ ∧
    x.locks_at grp ⦃ r => r.val = sh.locksAt g ⦄ ∧ x.low grp ⦃ r => r.val = sh.low g ⦄ ∧ x.high grp ⦃ r => r.val = sh.high g ⦄ ∧
    x.front_len grp ⦃ r => r.val = sh.frontLen g ⦄ ∧ x.showing_len grp ⦃ r => r.val = sh.showingLen g ⦄ ∧
    (∀ p : Usize, p.val ≤ 256 → x.nonces grp p ⦃ r => r.val = sh.nonces g p.val ⦄) ∧
    (∀ a : Usize, a.val ≤ sh.lots g → x.body_at grp a ⦃ r => r.val = sh.bodyAt g a.val ⦄ ∧
      (sh.keyLots ≤ a.val → x.listed_at grp a ⦃ r => r.val = sh.listedAt g a.val ⦄)) ∧
    ∀ i l : Usize, i.val ∈ g.s.parties → l.val ∈ g.s.parties → x.parcel_len grp i l ⦃ r => r.val = sh.parcelLen g i.val l.val ⦄

/-- Rounds 1 to 4 of a party. -/
def Dealings : Prop := ∀ [X : Ext] (grp : shape.Group), On X O grp g → ∀ (seed : A64) (lasting : A32) (req : Slice U8),
  (∀ me, party.hello grp me seed lasting ⦃ r =>
    Moves id greetedOf (GreetedGood g) r (hello O g me.val (bytes seed.val) (bytes lasting.val)) ⦄) ∧
  (∀ (x : party.Greeted) sh, Own g x.group (GreetedGood g x) → x.join grp sh req seed lasting ⦃ r =>
    Gives id (fun y => (joinedOf y.1, bytes y.2.1.val, bytes y.2.2.val)) (fun y => (joinedOf y.1).Ok g) r
      ((greetedOf x).join O g (shapeOf sh) (bytes req.val) (bytes seed.val) (bytes lasting.val)) ⦄) ∧
  (∀ sid (l : Usize), Short req.val → party.join_body sid l req ⦃ r => bytes r.val = joinBody O (bytes sid.val) l.val (bytes req.val) ⦄) ∧
  (∀ x : party.Joined, Own g x.session.group ((joinedOf x).Ok g) →
    x.draw grp req seed lasting ⦃ r =>
      Gives id drawnOf (DrawnGood g) r ((joinedOf x).draw O g (bytes req.val) (bytes seed.val) (bytes lasting.val)) ⦄ ∧
    x.deal grp req seed lasting ⦃ r => Gives id (fun y => (dealtOf y.1, dealOf y.2)) (fun y => DealtGood g y.1) r
      ((joinedOf x).deal O g (bytes req.val) (bytes seed.val) (bytes lasting.val)) ⦄) ∧
  (∀ x : party.Drawn, Own g x.joined.session.group (DrawnGood g x) → party.Drawn.«seal» x grp ⦃ r =>
    Gives id (fun y => (dealtOf y.1, dealOf y.2)) (fun y => DealtGood g y.1) r ((drawnOf x).«seal» O g) ⦄) ∧
  (∀ (x : party.Dealt) i (pc : Slice U8), Own g x.session.group (DealtGood g x) → x.take grp i req pc ⦃ r y =>
    Steps (·.val) dealtOf (DealtGood g) x r y ((dealtOf x).take O g i.val (bytes req.val) (bytes pc.val)) ⦄) ∧
  ∀ x : party.Dealt, DealtGood g x → x.check ⦃ y r => (checkedOf y, bytes r.val) = (dealtOf x).check ∧ CheckedGood g y ⦄
/-- Rounds 5 to 8, and the plan with its keys. -/
def Decisions : Prop := ∀ [X : Ext] (grp : shape.Group), On X O grp g → ∀ req : Slice U8, Short req.val →
  (∀ x : party.Checked, Own g x.session.group (CheckedGood g x) → x.echo grp req ⦃ r =>
    Moves id echoedOf (EchoedGood g) r ((checkedOf x).echo O g (bytes req.val)) ⦄) ∧
  (∀ x : party.DealEchoed, Own g x.session.group (EchoedGood g x) → x.spares grp req ⦃ r =>
    Gives id (fun y => (sparedOf y.1, bytes y.2.1.val, owned y.2.2.val)) (fun y => SparedGood g y.1) r
      ((echoedOf x).spares O g (bytes req.val)) ⦄) ∧
  (∀ x : party.Spared, Own g x.earlier.session.group (SparedGood g x) →
    party.Spared.«show» x grp req ⦃ r => Replies id r ((sparedOf x).show O g (bytes req.val)) ⦄ ∧
    x.echo grp req ⦃ r => Moves id plannedOf (PlannedGood g) r ((sparedOf x).echo O g (bytes req.val)) ⦄) ∧
  (∀ x : party.PlanEchoed, Own g x.earlier.earlier.session.group (PlannedGood g x) → party.PlanEchoed.open x grp req ⦃ r =>
    Moves id openedOf (OpenedGood g) r ((plannedOf x).open O g (bytes req.val)) ⦄) ∧
  (∀ sh (S : Slice U8), (shapeOf sh).Fits g → party.Plan.decode grp sh S req ⦃ r =>
    Gives id planOf (PlanGood g (shapeOf sh) (nats S.val)) r (readPlan g (shapeOf sh) (nats S.val) (bytes req.val)) ⦄) ∧
  ∀ (π : party.Plan) sh sid (sorted : Slice lot.Sorted) (ds : Strings), sh.Fits g → PlanGood g sh g.s.parties π →
    SortedFor g (sorted.val.map sortedOf) sh (planOf π).makers → ds.val.length = g.s.n →
    (∀ i ∈ (planOf π).makers, (owned ds.val)[i - 1]!.length = 64 * sh.keyLots) → 51 * sh.keys * (g.s.f + 1) ≤ req.val.length →
    π.keys grp sid sorted ds req ⦃ r => Gives (·.val) (bytes ·.val) (·.val.length = 1952 * sh.keys) r
      ((planOf π).keys O g (bytes sid.val) (sorted.val.map sortedOf) (owned ds.val) (bytes req.val)) ⦄
/-- Round 9, on any columns, and the table of a session from parts of under 2^60 bytes in all. -/
def Vouches [Lock] : Prop := ∀ [X : Ext] (grp : shape.Group), On X O grp g → ∀ req : Slice U8,
  (∀ (x : party.Opened) (columns : Strings) (seed : A64) (lasting : A32), Own g x.session.group (OpenedGood g x) →
    (∀ c ∈ columns.val, Short c.val) → x.vouch grp req columns seed lasting ⦃ r => Gives id finishedOf (TableGood ·.table) r
      ((openedOf x).vouch O g (bytes req.val) (owned columns.val) (bytes seed.val) (bytes lasting.val)) ⦄) ∧
  ∀ sh plan (keys : alloc.vec.Vec U8) (base : Slice U32),
    sh.note.val.length + keys.val.length + base.val.length + req.val.length < 2 ^ 60 → party.table grp sh plan keys base req ⦃ r =>
      Gives id tableOf TableGood r (tableFrom O g (shapeOf sh) (bytes plan.val) (bytes keys.val) (nats base.val) (bytes req.val)) ⦄

/-- The coordinator up to the first decision, on any list of replies. Joined, front and leave_out are read here for parties
from 1 to N (Guards has the other numbers), and the host adds no party twice to the list of those named. -/
def Checks : Prop := ∀ [X : Ext] (grp : shape.Group), At X O grp g →
  (∀ rs : Strings, coordinator.lives grp rs ⦃ r => bytes r.val = lives g (owned rs.val) ⦄ ∧
    coordinator.relay grp rs ⦃ r => owned r.val = relay g (owned rs.val) ⦄ ∧
    ∀ sh (ls : Slice U8), g.m.Fit g.s → coordinator.Checking.new grp sh ls rs ⦃ r =>
      Gives faultOf (fun y => (checkingOf y.1, owned y.2.val)) (fun y => (checkingOf y.1).Ok g) r
        (Checking.new O g (shapeOf sh) (bytes ls.val) (owned rs.val)) ⦄) ∧
  ∀ x, (checkingOf x).Ok g →
    ((checkingOf x).Began g O → ∀ (i : Usize) (a b : Slice U8),
      x.take grp i a b ⦃ r y => (r, checkingOf y) = (checkingOf x).take O g i.val (bytes a.val) (bytes b.val) ∧ (checkingOf y).Ok g ⦄ ∧
      (∀ l : Usize, x.fits grp i l a ⦃ r => r = true ↔ (checkingOf x).Fits O g i.val l.val (bytes a.val) ⦄) ∧
      x.judge grp i a ⦃ y => checkingOf y = (checkingOf x).judge O g i.val (bytes a.val) ∧ (checkingOf y).Ok g ⦄) ∧
    (∀ i : Usize, i.val ∈ g.s.parties → x.joined i ⦃ r => r = true ↔ (checkingOf x).Joined i.val ⦄ ∧
      x.front i ⦃ r => bytes r.val = (checkingOf x).fronts[i.val - 1]! ⦄ ∧
      x.leave_out i ⦃ y => checkingOf y = (checkingOf x).leaveOut i.val ∧ (checkingOf y).Ok g ⦄) ∧
    ∀ salt : A32, (checkingOf x).Began g O → x.count grp salt ⦃ r =>
      Moves faultOf countedOf (fun y => (countedOf y).Ok g) r ((checkingOf x).count O g (bytes salt.val)) ⦄
/-- The list holds one result for each counted dealer, in order, and each names this deal. -/
def Matches (x : coordinator.Judging) (l : List coordinator.Examined) : Prop :=
  l.map (·.dealer) = x.counted.dealers.val ∧ ∀ e ∈ l, e.deal = x.counted.deal
/-- The test on spares, and the second decision. Examine and disputes are read here for dealers and parties that exist (Guards has the
other numbers). The host gives back one result for each counted dealer, in order, and asks for under 2^32 showings. -/
def Judges : Prop := ∀ [X : Ext] (grp : shape.Group), At X O grp g →
  (∀ x (rs : Strings) (seed : A64), (countedOf x).Ok g →
    coordinator.Counted.impl.dealers x ⦃ r => nats r.val = (countedOf x).dealers ⦄ ∧ ((checkingOf x.dealt).Began g O → x.spares grp rs seed ⦃ r =>
      Gives faultOf judgingOf (JudgingGood g) r ((countedOf x).spares O g (owned rs.val) (bytes seed.val)) ⦄)) ∧
  ∀ x, JudgingGood g x → let B := (checkingOf x.counted.dealt).Began g O; x.dealers ⦃ r => r.val = x.counted.dealers.val.length ⦄ ∧
    (∀ j : Usize, B → j.val < x.counted.dealers.val.length → x.examine grp j ⦃ e =>
      examinedOf e = (judgingOf x).examine O g j.val ∧ e.deal = x.counted.deal ⦄) ∧
    (∀ es : Slice coordinator.Examined,
      (Matches x es.val → x.named es ⦃ r => nats r.val = (judgingOf x).named (es.val.map examinedOf) ⦄) ∧
      (∀ l : Usize, l.val ∈ g.s.parties → x.disputes es l ⦃ r => nats r.val = disputes (es.val.map examinedOf) l.val ⦄) ∧
      ∀ (l : Usize) (asked showing : Slice U8), B → Matches x es.val → asked.val.length < 2 ^ 32 →
        x.settle grp es l asked showing ⦃ y fs => (judgingOf y, fs.val.map examinedOf) =
          (judgingOf x).settle O g (es.val.map examinedOf) l.val (nats asked.val) (bytes showing.val) ∧
          JudgingGood g y ∧ Matches y fs.val ⦄) ∧
    ∀ (es : alloc.vec.Vec coordinator.Examined) (seed : A64), B → Matches x es.val → x.plan grp es seed ⦃ r =>
      Moves faultOf coPlannedOf (CoPlannedGood g) r ((judgingOf x).plan O g (es.val.map examinedOf) (bytes seed.val)) ⦄
/-- The hearing on dealers that too few senders fit. Short is read here on a list that matches, and expose for dealers that exist (Guards
has the other cases). -/
def Exposes : Prop := ∀ [X : Ext] (grp : shape.Group), At X O grp g → ∀ x, JudgingGood g x →
  (checkingOf x.counted.dealt).Began g O →
  (∀ es : Slice coordinator.Examined, Matches x es.val →
    x.short grp es ⦃ r => nats r.val = (judgingOf x).short g (es.val.map examinedOf) ⦄) ∧
  ∀ (j : Usize) (rs : Strings), j.val < x.counted.dealers.val.length →
    x.expose grp j rs ⦃ y => judgingOf y = (judgingOf x).expose O g j.val (owned rs.val) ∧ JudgingGood g y ⦄

/-- Keys, entries, the table and the card. Entries are read here for nonces that exist, under 512 times 16 shifts at most
(Guards has the other numbers), and the host gives back entries of under 2^40 bytes each. -/
def Tabulates : Prop := ∀ [X : Ext] (grp : shape.Group), At X O grp g → ∀ rs : Strings,
  (∀ x (seed : A64), CoPlannedGood g x → (checkingOf x.counted.dealt).Began g O → coordinator.Planned.open x grp rs seed ⦃ r =>
    Gives stopOf tablingOf (TablingGood g) r ((coPlannedOf x).open O g (owned rs.val) (bytes seed.val)) ⦄) ∧
  (∀ x, TablingGood g x → let B := (checkingOf x.planned.counted.dealt).Began g O; x.nonces grp ⦃ r => r.val = (tablingOf x).nonces g ⦄ ∧
    x.named ⦃ r => nats r.val = (tablingOf x).planned.counted.dealt.named ⦄ ∧
    (∀ (v : Usize) (count : U16), B → v.val < (tablingOf x).nonces g → count.val ≤ 16 →
      x.entry grp v count ⦃ r => bytes r.val = (tablingOf x).entry O g v.val count.val ⦄) ∧
    (B → (∀ e ∈ rs.val, e.val.length < 2 ^ 40) → x.close grp rs ⦃ r => Gives faultOf (fun y => (tableOf y.1, bytes y.2.val))
      (fun y => TableGood y.1) r ((tablingOf x).close O g (owned rs.val)) ⦄)) ∧
  ∀ T count, TableGood T → coordinator.card grp T rs count ⦃ r => Replies faultOf r (card O g (tableOf T) (owned rs.val) count.val) ⦄

end Refine.Freshet.Prepare
