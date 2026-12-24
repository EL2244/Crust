import Graupel.Moves.Proof.SoundOrder
/-! # What the state of an honest machine says of the stores -/
noncomputable section
namespace Graupel.Reshare.Moves.Sound
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.AfterKeygen (title)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT : Type} {C : Scene E L kem} {w w' w'' : World E L kem} {s : Seat L} {r : ℕ}

/-! ## Signing -/
section
variable (p : Secrets) (D : Digest → Prop) (O : Seed → Prop)
/-- The party signs in the task, and all signers are members. -/
def Task.Good (t : Task) : Prop := p.id ∈ t.signers ∧ ∀ j ∈ t.signers, j.val < p.N
/-- Each digest of a run or a batch meets D, and each string meets O. -/
def Run.Good : Run E → Prop
  | .idle | .bound _ => True
  | .coinCommitted t string tid .. | .coinOpened t string tid .. => Task.Good p t ∧ O string ∧ D tid
  | .opened t _ view _ _ kept => Task.Good p t ∧ D view ∧ ∀ a, ∀ k ∈ kept a, O k.string
  | .told t _ view live => Task.Good p t ∧ D view ∧ ∀ a, ∀ k ∈ live a, O k.1.string
def Batch.Good (rid : Digest) : Batch E → Prop
  | .committed t kept => Task.Good p t ∧ D rid ∧ ∀ a, ∀ k ∈ kept a, O k.1.string
  | .ready t view _ kept => Task.Good p t ∧ D view ∧ ∀ a, ∀ k ∈ kept a, O k.string
  | .dropped => True
def Good (st : State E) : Prop := D st.secrets.handle ∧ (∀ r, Run.Good st.secrets D O (st.run r)) ∧
  ∀ rid, ∀ b ∈ st.batch rid, Batch.Good st.secrets D O rid b
end
variable (C w s)
/-- The machine keeps a share, and its state of signing goes back to the name of this sharing. -/
def Signs (st : State E) : Prop := ∃ o, Keeps w.v s o ∧ Good (Root C w.tr.hashed · s.1 o) (Owns w s) st

/-! ## Resharing -/
/-- The entry of a run with the name rid. -/
def Named (r : ℕ) (o : Role L) (rid : Digest) (view : Option Digest) : Prop :=
  ∃ y, At w rid o.me s r y ∧ y.o = o ∧ y.view = view ∧ y.dealt = false ∧ Tied w s r o
/-- What the stage of a run says. -/
def Stands (r : ℕ) : Stage L → Prop
  | .idle => True
  | .greeted o tid n => (∃ y ∈ w.g s r, y.o = o ∧ y.tid = tid ∧ y.nonce = n ∧ y.rid = none ∧ y.view = none ∧ y.dealt = false) ∧
      ∀ k, w.v.link s r k = none ∧ (o.q.Keyed o.me k → ((w.v.ring s).sent r k).isSome ∧ (o.q.seat k ∉ w.v.fallen → (w.v.dest s r k).isSome))
  | .joined o rid => Named w s r o rid none
  | .added o rid .. => Named w s r o rid none ∧ 128 ≤ o.me.val ∧ .joined rid ∈ w.l
  | .weighed o rid view .. => Named w s r o rid (some view) ∧ 128 ≤ o.me.val ∧ .joined rid ∈ w.l
  | .listed o rid view .. => Named w s r o rid (some view) ∧ 128 ≤ o.me.val ∧ .joined rid ∈ w.l ∧
      ∀ k, o.q.New k → k ≠ o.me → o.q.seat k ∉ w.v.fallen → ∃ h, w.v.link s r k = some h ∧ Toward w h rid k o.me
/-- What the core of the machine s says. -/
structure Sits (c : Core E L) : Prop where
  bare : c.held = none → w.v.origin s = none ∧ s.1 ≠ 0
  held : ∀ st ∈ c.held, (∃ name x, st.secrets = ⟨s.2, L.t s.1, L.n s.1, C.table, name, x, 0⟩ ∧
    Titled C w.tr.hashed name s.1 ((w.v.origin s).map (·.1))) ∧ Signs C w s st
  stage : ∀ r, Stands w s r (c.runs r)
  tied : ∀ r, ∀ y ∈ w.g s r, y.rid.isSome → Tied w s r y.o
/-- The share that the stores kept for s is the share of its core. This holds in all states. -/
def Kept (c : Core E L) : Prop := ∀ o ∈ w.v.origin s, ∃ st ∈ c.held,
  .kept s (w.v.ring s).hk o.2.1 (record C.F s.2 st.secrets.share o.2.2 (w.v.ring s).held) ∈ w.l
variable {C w s}
theorem Good.mono {D D' : Digest → Prop} {O O' : Seed → Prop} {st : State E} (h : Good D O st) (d : ∀ x, D x → D' x) (o : ∀ x, O x → O' x) :
    Good D' O' st := by
  refine ⟨d _ h.1, fun r => ?_, fun rid b a => ?_⟩
  · have x := h.2.1 r
    generalize st.run r = z at x
    cases z with
    | idle | bound => trivial
    | coinCommitted | coinOpened => exact ⟨x.1, o _ x.2.1, d _ x.2.2⟩
    | opened | told => exact ⟨x.1, d _ x.2.1, fun a k m => o _ (x.2.2 a k m)⟩
  · have x := h.2.2 rid b a
    cases b with
    | committed | ready => exact ⟨x.1, d _ x.2.1, fun a k m => o _ (x.2.2 a k m)⟩
    | dropped => trivial
theorem Signs.mono {st : State E} (h : Signs C w s st) (m : Le w w') : Signs C w' s st :=
  let ⟨o, k, g⟩ := h; ⟨o, k.mono m, g.mono (fun _ x => x.mono m.hashed) fun _ x => x.mono m⟩
theorem Named.mono {o rid view} (h : Named w s r o rid view) (m : Le w w') (g : w'.g s r = w.g s r) : Named w' s r o rid view :=
  let ⟨y, a, b, c, d, t⟩ := h; ⟨y, ⟨g.trans a.1, a.2⟩, b, c, d, t.mono m⟩
/-- A stage stays true while the entry and the places of its run stay. -/
theorem Stands.mono {x : Stage L} (h : Stands w s r x) (m : Le w w') (g : w'.g s r = w.g s r)
    (sent : (w'.v.ring s).sent r = (w.v.ring s).sent r) (dest : w'.v.dest s r = w.v.dest s r) (link : w'.v.link s r = w.v.link s r) :
    Stands w' s r x := by
  cases x with
  | idle => trivial
  | greeted o tid n =>
    refine ⟨g ▸ h.1, fun k => ?_⟩
    rw [sent, dest, link]
    exact ⟨(h.2 k).1, fun p => ⟨((h.2 k).2 p).1, fun n => ((h.2 k).2 p).2 fun x => n (m.fallen x)⟩⟩
  | joined => exact Named.mono h m g
  | added | weighed => exact ⟨h.1.mono m g, h.2.1, m.l.subset h.2.2⟩
  | listed =>
    refine ⟨h.1.mono m g, h.2.1, m.l.subset h.2.2.1, fun k p n f => ?_⟩
    obtain ⟨x, l, t⟩ := h.2.2.2 k p n fun x => f (m.fallen x)
    exact ⟨x, link ▸ l, t.mono m⟩
/-- A core stays true while the share, the entries and the places of its machine stay. -/
theorem Sits.mono {c : Core E L} (h : Sits C w s c) (m : Le w w') (o : w'.v.origin s = w.v.origin s) (a : ∀ r, w'.g s r = w.g s r ∧
    (w'.v.ring s).sent r = (w.v.ring s).sent r ∧ w'.v.dest s r = w.v.dest s r ∧ w'.v.link s r = w.v.link s r) : Sits C w' s c where
  bare e := o ▸ h.bare e
  held st e := let ⟨⟨name, x, p, t⟩, g⟩ := h.held st e; ⟨⟨name, x, p, o ▸ t.mono m.hashed⟩, g.mono m⟩
  stage r := (h.stage r).mono m (a r).1 (a r).2.1 (a r).2.2.1 (a r).2.2.2
  tied r y e d := (h.tied r y ((a r).1 ▸ e) d).mono m
theorem Sits.quiet {c : Core E L} (h : Sits C w s c) (m : Quiet w w') : Sits C w' s c :=
  h.mono m.le (by rw [m.origin]) fun _ => by simp [m.g, m.ring, m.dest, m.link]
/-- The core of another machine. -/
theorem Sits.other {s' : Seat L} {c : Core E L} (h : Sits C w s' c) (m : Step C s r w w') (f : Fine C w') (n : s' ≠ s) : Sits C w' s' c :=
  h.mono (m.le f) (m.others s' n).1 fun r' => m.apart s' r' fun e => n (congrArg Prod.fst e)
theorem Kept.mono {c : Core E L} (h : Kept C w s c) (m : Grows w w') (o : w'.v.origin s = w.v.origin s)
    (k : (w'.v.ring s).held = (w.v.ring s).held) : Kept C w' s c := fun x a =>
  let ⟨st, e, p⟩ := h x (o ▸ a); ⟨st, e, by rw [m.hk, k]; exact m.l.subset p⟩
theorem Kept.other {s' : Seat L} {c : Core E L} (h : Kept C w s' c) (m : Step C s r w w') (n : s' ≠ s) : Kept C w' s' c :=
  h.mono m.toGrows (m.others s' n).1 (m.others s' n).2
theorem Kept.soft {c c' : Core E L} (h : Kept C w s c) (m : Soft C s r w w') (e : shareOf c' = shareOf c ∧ (c.held.isSome → c'.held.isSome)) :
    Kept C w' s c' := fun x a => by
  obtain ⟨st, p, k⟩ := h.mono m.toGrows m.origin m.held x a
  obtain ⟨st', p'⟩ := Option.isSome_iff_exists.1 (e.2 (by simp [Option.mem_def.1 p]))
  have z : st'.secrets.share = st.secrets.share := by simpa [shareOf, p', Option.mem_def.1 p] using e.1
  exact ⟨st', p', z ▸ k⟩
end Graupel.Reshare.Moves.Sound
