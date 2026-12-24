import Refine.Seed.Proof.Batch.Read
import Refine.Seed.Proof.Batch.Two
import Refine.Seed.Proof.Batch.Back
import Refine.Seed.Proof.Session.Decode

/-! # What a step of a batch assumes and gives -/

namespace Refine.Seed.Batch.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Batch Classical
open Finset Rust Result ControlFlow
open Refine.Seed.Proof hiding slice_val
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Member Step Ctx Got Body active nameOf runOf frameOf countedOf seedOf context)
open _root_.Refine.Seed.Session (Wide wide rising parties present following packF unpackF keyBytes keyIn digIn setOfPoints
  decode words octets numbers sourceOf)
open _root_.Refine.Seed.Session.Proof hiding World Outcome Inv FrameIs Fits Came
attribute [local irreducible] rising

variable {H : Calls} {st : setup.Setup} {γ : Ground} {π : Process} {c : session.Carry} {m : Member F (types st)} {t : Trail}
  {r : varve_keys.batch.Member}

/-- The premises of a step. -/
structure World [varve_keys.Ext] (H : Calls) (st : setup.Setup) (γ : Ground) (π : Process) (c : session.Carry)
    (m : Member F (types st)) (t : Trail) (r : varve_keys.batch.Member) : Prop where
  calls : CallsAre H
  ready : Ready H st
  fits : Fits st π c
  admits : Admits st γ π c
  inv : Inv H st γ π c m t
  holds : Holds H st γ π m c t r

variable (H st γ π m c) in
/-- The posts that the member reads in b, each step under its context. -/
noncomputable def heard (b : List ℕ) (s : Step) (j : F) : Option (Got F (types st)) :=
  (postOf H st π m c b (context (planOf H st γ m) m s) s j).map (bodyOf H st π m s j)
/-- The trail after a step to m' that notes nothing. -/
noncomputable def after (t : Trail) (m' : Member F (types st)) : Trail :=
  { t with posted := if m'.last = some .reveal then t.posted else m'.last }
variable (H st γ π c t r) in
/-- The code's result o follows the machine's step out, with the abort e where the machine posts nothing. -/
def Outcome (id : setup.Identity) (k : ext.SigningKey) (out : _root_.Seed.Phase.Out F (types st)) (e : Abort)
    (o : core.result.Result (alloc.vec.Vec U8) Abort × varve_keys.batch.Member) : Prop :=
  match out with
  | none => o = (.Err .TooFew, r)
  | some (m', y) => Holds H st γ π m' c (after t m') o.2 ∧ match y with
    | none => o.1 = .Err e
    | some y => Log.outcome octets o.1 = (reply H st γ π m' id.signing k y).elim (.inr .Signing) .inl

/-! The width of slices changes when T go signatures come, and the relation does not read it. -/

/-- The plan of m at the width 0. -/
noncomputable abbrev flat (H : Calls) (st : setup.Setup) (γ : Ground) (m : Member F (types st)) :
    _root_.Seed.Phase.Plan F (types st) := plan H st γ #(activeOf st m) 0
open _root_.Seed.Phase (sharing extract) in
variable (H st γ π m c t) in
/-- The relation under the plan q. -/
def HoldsAt (q : _root_.Seed.Phase.Plan F (types st)) (r : varve_keys.batch.Member) : Prop :=
  let e := env H st π
  let n := last st m
  let A := activeOf st m
  let base := nameOf q m
  let run := runOf q m
  r.me.val = π.me ∧ stepNumber r.last = n ∧
  dig r.context = (m.last.map fun s => contextOf st (context q m s)).getD base ∧
  dig r.base = base ∧ dig r.run = γ.run ∧ dig r.table_root = γ.root ∧ words r.active = numbers A ∧
  sourceOf r.seed = (if n < 25 then (seedOf q e m, π.me, base) else 0) ∧
  sourceOf r.hedge = (H.S.drawKey π.seed π.me base 3 0, π.me, base) ∧
  r.frame.map (fun x => (dig x.run, x.n, words x.members, x.keys.val.map octets,
      x.sharings.val.map fun s => (s.degree.val, s.len.val, s.zero))) =
    m.joins.map (fun J => (run.1, st.n, numbers A, (present (rising A) J).map (·.2),
      [(st.f.val, len st false A.card, false), (2 * st.f.val, len st true A.card, true)])) ∧
  r.own.val.map (words ·.val) = (if t.posted = some .deal then sharesList st A.card fun κ =>
    (sharing q (tables H st) (frameOf q m) e.me (seedOf q e m) κ e.me).1 else []) ∧
  r.held.val.map (fun x => (x.dealer.val, dig x.id, x.parts.val.map dig, x.sums.val.map words,
      x.shares.map (·.val.map (words ·.val)), x.passed.val, words x.complaints)) =
    (if t.posted = some .state then (present (rising A) m.held).map fun y =>
      (y.1.val, q.id run y.1 y.2, (parties st).map y.2.1, (responses A y.1 y.2).map residues,
        (m.shares y.1).map (sharesList st A.card), 0, []) else []) ∧
  dig r.counted = (if m.values.isSome then countedOf q m else base) ∧
  words r.values.val = (if m.values.isSome ∧ n < 25 then
    residues ((List.range (yield st A.card * len st false A.card)).map fun v =>
      extract A m.shares false (placeOf st false A v)) else []) ∧
  words r.squares = (m.squares.map fun y => residues (squaresList y)).getD [] ∧
  Rust.nats r.ranks.val = (if 25 ≤ n then ranks (m.squares.getD 0) else []) ∧
  r.seeds.val.map (Rust.nats ·.val) =
    (if 25 ≤ n then (ranks (m.squares.getD 0)).map (rhoBytes (m.digits.getD 0)) else []) ∧
  (r.carry.sid = c.sid ∧ r.carry.run = c.run) ∧ r.carry.batch = c.batch ∧ r.carry.faulty = c.faulty ∧ r.carry.keys = c.keys ∧
  sourceOf r.carry.seed = (if n < 25 then sourceOf c.seed else 0) ∧
  words r.carry.tails.val = (if n < 25 then words c.tails.val else []) ∧
  r.signer = (if n < 26 then signer H st π else none) ∧ Recorded st m t r.record ∧
  if n = 27 then ∃ k ∈ r.keys, KeysAre H st γ m k else r.keys = none

theorem holdsAt_width (a w w' : ℕ) : HoldsAt H st γ π c m t (plan H st γ a w) r ↔ HoldsAt H st γ π c m t (plan H st γ a w') r := by
  have e : ∀ s, context (plan H st γ a w) m s = context (plan H st γ a w') m s := fun s => by cases s <;> rfl
  simp only [HoldsAt, e]
  rfl
theorem holds_iff : Holds H st γ π m c t r ↔ HoldsAt H st γ π c m t (flat H st γ m) r :=
  Iff.trans Iff.rfl (holdsAt_width _ _ 0)
theorem context_width (a w w' : ℕ) (s) : context (plan H st γ a w) m s = context (plan H st γ a w') m s := by cases s <;> rfl
theorem context_flat (m' : Member F (types st)) (s) : context (planOf H st γ m') m s = context (flat H st γ m') m s :=
  context_width ..
theorem name_width (a w a' w' : ℕ) : nameOf (plan H st γ a w) m = nameOf (plan H st γ a' w') m := rfl

theorem view_heard (hl : m.last ≠ some .reveal) (b : List ℕ) :
    (_root_.Seed.Phase.view (planOf H st γ m) m (inboxOf H st γ π m c t b)).1 = heard H st γ π c m b := by
  funext s j
  simp only [_root_.Seed.Phase.view, _root_.Seed.Phase.under, inboxOf, inboxAt, heard, contexts, if_pos hl]
  cases postOf H st π m c b (context (planOf H st γ m) m s) s j <;> simp

section
variable [varve_keys.Ext] (w : World H st γ π c m t r)
include w
theorem World.ok : SetupOk st := w.ready.2.1
theorem World.big : 2 ^ 63 ≤ Usize.max := w.ready.1
theorem World.laws : Session.Laws H.S := w.ready.2.2.2.1
theorem World.S : Session.CallsAre H.S := w.calls.1
theorem World.own : r.carry.sid = st.sid := w.holds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.trans w.fits.2.2.2.2
theorem World.many : Many st (activeOf st m) := many_of w.ok w.admits w.inv.out
theorem World.mine : (π.me : F) ∈ activeOf st m := me_active w.ok w.admits w.inv.out
theorem World.me : r.me.val = π.me ∧ 1 ≤ π.me ∧ π.me ≤ st.n.val ∧ π.me ≤ 128 :=
  ⟨w.holds.1, w.admits.2.2.2.2.2.1, w.admits.2.2.2.2.2.2.1, w.admits.2.2.2.2.2.2.1.trans w.ok.2.1⟩
theorem World.pt_me : pt r.me = (π.me : F) := by rw [pt, fv, w.me.1]
theorem World.me_val : (π.me : F).val = π.me := val_cast (by have := w.me; omega)
theorem World.base : dig r.base = nameOf (planOf H st γ m) m := w.holds.2.2.2.1
theorem World.active : words r.active = numbers (activeOf st m) := w.holds.2.2.2.2.2.2.1
theorem World.active_length : r.active.val.length = #(activeOf st m) := by
  rw [← numbers_length, ← w.active, Session.words, Rust.nats_length]
theorem World.context_is {s} (hl : m.last = some s) : dig r.context = contextOf st (context (planOf H st γ m) m s) := by
  have := w.holds.2.2.1; rwa [hl] at this
theorem World.keys_pos : 1 ≤ keys st ∧ keys st ≤ 2 ^ 14 :=
  ⟨Nat.pos_of_ne_zero w.admits.2.2.2.2.2.2.2.2.2.2, w.ok.2.2.2.2.2.2.2.1⟩

/-- From the dealing on, a member holds its frame. -/
theorem World.frame : (m.joins = none → r.frame = none) ∧ (m.joins.isSome → ∃ fr, r.frame = some fr ∧ Framed H st γ m fr) := by
  have e := w.holds.2.2.2.2.2.2.2.2.2.1
  refine ⟨fun a => by rw [a] at e; simpa using e, fun a => ?_⟩
  obtain ⟨J, hJ⟩ := Option.isSome_iff_exists.1 a
  rw [hJ] at e
  obtain ⟨fr, e1, e2⟩ := Option.map_eq_some_iff.1 e
  simp only [Prod.mk.injEq] at e2
  exact ⟨fr, e1, w.many, ⟨J, hJ, w.inv.joins J hJ, e2.2.2.2.1⟩, e2.1, e2.2.1, e2.2.2.1, e2.2.2.2.2⟩

/-- Reading under a context, for a member that keeps its number, parties and ring. -/
theorem World.read (r' : varve_keys.batch.Member) (h1 : r'.me = r.me) (h2 : r'.active = r.active)
    (h3 : r'.carry.keys = r.carry.keys) (ctx : Std.Array U8 48#usize) {k : Ctx (types st)} (h6 : dig ctx = contextOf st k)
    (s : varve_keys.batch.Step) (b : Slice U8) :
    varve_keys.batch.Member.read r' st ctx s b ⦃ o => if Log.entriesFrom (nats b.val) 0 = none then o = .Err .Malformed else
      ∃ ps, o = .Ok ps ∧ Sees st (activeOf st m) b ps.val (postOf H st π m c (nats b.val) k (toStep s)) ∧
        Fit H st π.me k (nats b.val) (postOf H st π m c (nats b.val) k (toStep s)) ⦄ :=
  read_spec w.S w.ok r' (h1 ▸ w.me.1) ⟨w.me.2.1, w.me.2.2.1⟩ (h2 ▸ w.active)
    (h3.trans w.holds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) w.fits.2.2.2.1 ctx h6 s b

/-- A post of the machine's body and parts gives the machine's reply. -/
theorem World.post {k : ext.SigningKey} (hk : signer H st π = some k) (id : setup.Identity) (m' : Member F (types st))
    (y : _root_.Seed.Phase.Post F (types st)) (r' : varve_keys.batch.Member) (step : varve_keys.batch.Step)
    (ctx : Std.Array U8 48#usize) (body : Slice U8) (parts : Slice (alloc.vec.Vec U8)) (h0 : m'.batch = m.batch ∧ m'.out = m.out)
    (h1 : r'.me = r.me) (h2 : r'.hedge = r.hedge) (hs : r'.signer = r.signer) (hn : step = .Show ∨ last st m < 26)
    (h3 : m'.last = some (toStep step)) (h4 : dig ctx = contextOf st y.1) (h5 : nats body.val = bodyBytes st π m' y.2.1)
    (h6 : parts.val.map octets = partsBytes st m' y) (hb : body.val.length ≤ 2 ^ 50)
    (hq : ∀ p ∈ parts.val, p.val.length ≤ 2 ^ 50) (hid : step = .Show → Log.SigningOk id.signing := by nofun) :
    varve_keys.batch.Member.post r' id step ctx body parts ⦃ o => o.2 = { r' with last := some step, context := ctx } ∧
      Log.outcome octets o.1 = (reply H st γ π m' id.signing k y).elim (.inr .Signing) .inl ⦄ := by
  have e := w.holds.2.2.2.2.2.2.2.2.1
  have sg := w.holds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have en : nameOf (planOf H st γ m') m' = nameOf (planOf H st γ m) m := by simp only [nameOf, h0.1, h0.2]; rfl
  refine spec_mono (bpost_spec w.S w.laws w.big r' id step ctx body parts k (by
    have := congrArg (·.2.1) e
    have := w.me
    simp only [sourceOf, h2] at *; omega) (fun a => by rw [hs, sg, if_pos (hn.resolve_left a), hk]) (by
      obtain ⟨y, e1, rfl⟩ := Option.map_eq_some_iff.1 hk
      exact w.laws.2.2.2.2.1 _ y e1) hid hb (by
      have a := congrArg List.length h6
      have := w.ok.2.1
      rw [List.length_map] at a
      unfold partsBytes at a
      split at a <;> simp only [List.length_map, parties_length, List.length_nil] at a <;> omega) hq) fun o ho => ⟨ho.1, ?_⟩
  rw [ho.2, reply, h1, h2, e, last_some h3, h4, h5, h6, w.me.1, hedgeSeed, hedgeSeed, en]
end

theorem outcome_post {id k m' y e o} (h1 : Holds H st γ π m' c (after t m') o.2)
    (h2 : Log.outcome octets o.1 = (reply H st γ π m' id.signing k y).elim (.inr .Signing) .inl) :
    Outcome H st γ π c t r id k (some (m', some y)) e o := ⟨h1, h2⟩

end Refine.Seed.Batch.Proof
