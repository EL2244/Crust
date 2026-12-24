import Graupel.Moves.Proof.MemoryGood
import Graupel.Moves.Proof.WidePlan
/-! # Across resharing: the rules' memory before the change, and its tie to the record of resharing -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
variable {Z σ : Type} {R : Z → Type} {E : Evaluator} {L : Line} {P : Setting E} {m m' : Memory E L}

/-! ## What a request leaves alone -/
theorem leaves_and {α : Type} {p q : α → Prop} {x : Prog Z R α} (l : Leaves p x) (l' : Leaves q x) : Leaves (fun a => p a ∧ q a) x := by
  induction x with
  | ret a => exact ⟨l, l'⟩
  | draw d k ih => exact fun b => ih b (l b) (l' b)
  | ask z k ih => exact fun b => ih b (l b) (l' b)
/-- A step that begins no corruption keeps the corrupted parties. -/
theorem Step.marked (s : Step P m m') (h : m'.falling = m.falling ∨ m'.falling = none) (k) : (m'.book k).marked = (m.book k).marked := by
  cases s with
  | edge c | give c | @sync c => exact books_eq (·.marked) (c := c) rfl (by rfl) k
  | @settle W => exact books_eq (·.marked) (c := W.t.c) rfl (Book.all_marked ..) k
  | «unseal» => dsimp only; split_ifs; exacts [rfl, m.reads_marked ..]
  | @tell _ B => exact books_eq (·.marked) (c := B.t.c) rfl (Book.send_marked ..) k
  | @close _ B => exact books_eq (·.marked) (c := B.t.c) rfl ((Book.send_marked ..).trans (Book.send_marked ..)) k
  | mark f => rw [f.1] at h; exact nomatch h.elim id id
  | _ => rfl
variable (P) (c : Code R E L σ)
theorem note_held (B a H μ l') : (c.note m B a H μ l').held = m.held := by unfold Code.note; split_ifs <;> rfl
theorem note_falling (B a H μ l') : (c.note m B a H μ l').falling = m.falling := by unfold Code.note; split_ifs <;> rfl
/-- No request changes the names of shares, and only mark begins a corruption. -/
theorem serve_keeps (x : Call E L) (m : Memory E L) (s : σ) : Leaves (fun r => r.2.1.held = m.held ∧
    ((∀ i, x ≠ .mark i) → r.2.1.falling = m.falling ∨ r.2.1.falling = none)) (c.serve P x (m, s)) := by
  have any {α β : Type} {p : Prog Z R α} {f : α → Prog Z R β} {q : β → Prop} (h : ∀ a, Leaves q (f a)) : Leaves q (p >>= f) :=
    leaves_bind (leaves_true _) fun a _ => h a
  cases x with
  | ora z => cases z <;> exact leaves_map _ fun _ => ⟨rfl, fun _ => .inl rfl⟩
  | read r x => cases x <;> exact leaves_map _ fun _ => ⟨rfl, fun _ => .inl rfl⟩
  | give r x v =>
    refine leaves_bind (P := fun r => r.1.held = m.held ∧ r.1.falling = m.falling) ?_ fun _ h => ⟨h.1, fun _ => .inl h.2⟩
    cases x
    exacts [leaves_map _ fun _ => ⟨rfl, rfl⟩, leaves_map _ fun _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩]
  | mark i =>
    simp only [Code.serve]; split_ifs
    exacts [leaves_map _ fun _ => ⟨rfl, fun h => absurd rfl (h i)⟩, ⟨rfl, fun _ => .inl rfl⟩]
  | bind j s =>
    show (Option.elim _ _ _ : Memory E L).held = _ ∧ (_ → (Option.elim _ _ _ : Memory E L).falling = _ ∨ _)
    cases (m.slot j s).bind (·.B) with
    | none => exact ⟨rfl, fun _ => .inl rfl⟩
    | some B => simp only [Option.elim]; split_ifs <;> exact ⟨rfl, fun _ => .inl rfl⟩
  | finish =>
    show (ite _ _ _ : Memory E L).held = _ ∧ (_ → _ ∨ (ite _ _ _ : Memory E L).falling = _)
    split_ifs; exacts [⟨rfl, fun _ => .inr rfl⟩, ⟨rfl, fun _ => .inl rfl⟩]
  | _ =>
    simp only [Code.serve]
    repeat' first
      | exact ⟨rfl, fun _ => .inl rfl⟩
      | exact ⟨note_held .., fun _ => .inl (note_falling ..)⟩
      | (refine leaves_map _ fun _ => ?_; dsimp only)
      | refine any fun _ => ?_
      | split
variable {P}

/-! ## Before the change -/
/-- The empty memory with the parties C c of each committee c corrupted, while the corruption of f is under way. -/
def Memory.early (C : L.Place → Finset Party) (f : Option (Seat L)) : Memory E L :=
  { Memory.start with book := fun c => { Book.start with marked := C c }, falling := f }
/-- The memory before the change. -/
def Early (m : Memory E L) : Prop :=
  ∃ C f, (∀ c : L.Place, #(C c) < L.t c) ∧ (∀ i, f = some i → i.2 ∈ C i.1) ∧ m = .early C f
theorem early_start (n : ∀ c : L.Place, 0 < L.t c) : Early (.start : Memory E L) := ⟨fun _ => ∅, none, n, nofun, rfl⟩
theorem Early.held (h : Early m) (i) : m.held i = none := by obtain ⟨_, _, -, -, rfl⟩ := h; rfl
theorem Early.slot (h : Early m) (j s) : m.slot j s = none := by obtain ⟨_, _, -, -, rfl⟩ := h; rfl
theorem Early.listed (h : Early m) : m.listed = [] := by obtain ⟨_, _, -, -, rfl⟩ := h; rfl
theorem Early.good (h : Early m) : Good P m := by
  obtain ⟨C, f, few, fall, rfl⟩ := h
  exact ⟨⟨nofun, nofun, nofun, zero_le, nofun, nofun, nofun, nofun, nofun, ⟨∅, nofun, nofun, le_rfl⟩, nofun, fun _ => nofun⟩,
    ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩, ⟨fun _ _ => empty_subset _, fun _ _ _ => ⟨rfl, rfl⟩, nofun, nofun, nofun, nofun, nofun,
      fall, few, nofun, nofun, fun _ _ => nofun, nofun, nofun⟩, nofun, nofun, nofun, nofun, fun _ _ _ => ⟨nofun, nofun⟩⟩
/-- The invariant holds after the change, at the new table. -/
theorem Early.dealt (h : Early m) (name) : Good P (m.dealt name) := h.good.step (.dealt P name h.held)
theorem early_mark (C f) (i : Seat L) : { (Memory.early C f : Memory E L) with
    book := (Memory.early C f : Memory E L).booked i.1 (·.mark i.2), falling := some i } =
    .early (update C i.1 (insert i.2 (C i.1))) (some i) := by
  simp only [Memory.early, Memory.booked]; congr 1; funext r
  by_cases e : r = i.1
  · subst e; simp [Book.mark]
  · simp [update_of_ne e]
variable (P) in
/-- The requests that are answered before the change keep this form. -/
theorem serve_early {x : Call E L} (e : Both.isEarly (.inl x)) (h : Early m) (s : σ) :
    Leaves (fun r => Early r.2.1) (c.serve P x (m, s)) := by
  cases x with
  | ora z => cases z <;> exact leaves_map _ fun _ => h
  | mark i =>
    obtain ⟨C, f, few, fall, rfl⟩ := h
    simp only [Code.serve]; split_ifs with g
    · refine leaves_map _ fun _ => ⟨_, _, fun r => ?_, fun _ q => by cases q; simp, early_mark C f i⟩
      by_cases q : r = i.1
      · rw [q, update_self]; exact (card_insert_le ..).trans_lt g.2
      · rw [update_of_ne q]; exact few r
    · exact ⟨C, f, few, fall, rfl⟩
  | finish =>
    obtain ⟨C, f, few, fall, rfl⟩ := h
    show Early (ite _ _ _)
    split_ifs; exacts [⟨C, none, few, nofun, rfl⟩, ⟨C, f, few, fall, rfl⟩]
  | _ => exact nomatch e

/-! ## Machines with no share -/
theorem Slots.at'_holds (g : Slots P m) {j B a u} (e : m.at' j B a = some u) : m.held (B.t.c, j) = some B.t.name :=
  g.holds (at'_data e).2.2.2.1
theorem Slots.live_holds (g : Slots P m) {j B a y} (e : m.live j B a = some y) : m.held (B.t.c, j) = some B.t.name :=
  let ⟨_, _, _, _, e, _⟩ := Memory.live_eq.1 e; g.at'_holds e
/-- A machine that holds no share is bound to no batch of its committee, and has no attempt in one. -/
theorem Slots.unbound (g : Slots P m) {j B} (n : m.held (B.t.c, j) = none) : m.bound j B = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ e => nomatch n.symm.trans (g.holds e)
theorem Slots.no_at' (g : Slots P m) {j B} (n : m.held (B.t.c, j) = none) (a) : m.at' j B a = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ e => nomatch n.symm.trans (g.at'_holds e)
theorem Slots.no_live (g : Slots P m) {j B} (n : m.held (B.t.c, j) = none) (a) : m.live j B a = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ e => nomatch n.symm.trans (g.live_holds e)
/-- A party that sent on an input holds a share. -/
theorem Good.sent_holds (G : Good P m) {x j} (h : m.Sent P x j) : m.held (x.batch.t.c, j) = some x.batch.t.name := by
  unfold Memory.Sent at h; split_ifs at h with q
  · cases e : m.settled x.batch x.attempt with
    | none => simp [e] at h
    | some H =>
      obtain ⟨-, -, -, -, W, -, -, all⟩ := G.pads.settled e
      obtain ⟨v, d, -⟩ := Option.map_eq_some_iff.1 (all j (by rwa [e] at h))
      obtain ⟨-, -, -, ⟨u, d, -⟩, -⟩ := G.chain.asked d
      exact G.slots.at'_holds d
  · cases e : m.live j x.batch x.attempt with
    | some y => exact G.slots.live_holds e
    | none => cases k : x.masked <;> simp [k, Memory.input, e] at h q

/-! ## The record of resharing -/
/-- What a request on a run changes in the record and in the shares. -/
theorem deal_frame (T : Table) (cell : (z : Deal.Cell L) → Prog Z R z.Ans) (flood) (y : Deal.Call L) (r : Deal.Record L) (s : Deal.Stock L) :
    Leaves (fun a => a.2.1.fallen = r.fallen ∧ a.2.1.held = (keeper y a.1).elim r.held (fun p => update r.held p.1 true) ∧
      (∀ p ∈ keeper y a.1, ¬ r.held p.1 ∧ p.1.2 ∉ r.fallen p.1.1) ∧ ∀ i, (∀ p ∈ keeper y a.1, p.1 ≠ i) → a.2.2.share i = s.share i)
      (Deal.serve T cell flood y (r, s)) := by
  have any {α β : Type} {p : Prog Z R α} {f : α → Prog Z R β} {q : β → Prop} (h : ∀ a, Leaves q (f a)) : Leaves q (p >>= f) :=
    leaves_bind (leaves_true _) fun a _ => h a
  cases y with
  | join =>
    show (ite _ _ _ : Deal.Record L).fallen = _ ∧ (ite _ _ _ : Deal.Record L).held = _ ∧ _
    split_ifs <;> exact ⟨rfl, rfl, nofun, fun _ _ => rfl⟩
  | keep rid i name =>
    simp only [Deal.serve]; split
    · split_ifs with g
      · refine ⟨rfl, rfl, fun _ e => by cases e; exact ⟨g.2, (mem_sdiff.1 g.1).2⟩, fun k h => update_of_ne (h _ rfl).symm ..⟩
      · exact ⟨rfl, rfl, nofun, fun _ _ => rfl⟩
    · exact ⟨rfl, rfl, nofun, fun _ _ => rfl⟩
  | _ =>
    simp only [Deal.serve]
    repeat' first
      | exact ⟨rfl, rfl, nofun, fun _ _ => rfl⟩
      | refine leaves_map _ fun _ => ?_
      | refine any fun _ => ?_
      | split
/-- The record and the memory agree on the corrupted parties and on the machines that hold a share. -/
structure Tied (r : Deal.Record L) (m : Memory E L) : Prop where
  (fallen : ∀ c, r.fallen c = (m.book c).marked) (held : ∀ i, r.held i = (m.held i).isSome)
variable {r r' : Deal.Record L}
theorem tied_start : Tied .start (.start : Memory E L) := ⟨fun _ => rfl, fun _ => rfl⟩
theorem Tied.dealt (t : Tied r m) (name) : Tied r.dealt (m.dealt name) :=
  ⟨t.fallen, fun i => by by_cases e : i.1 = 0 <;> simp [Deal.Record.dealt, Memory.dealt, e]⟩
theorem Tied.falls (t : Tied r m) {i : Seat L} : r.Falls i ↔ i.2 ∉ (m.book i.1).marked ∧ #(m.book i.1).marked + 1 < L.t i.1 := by
  rw [Deal.Record.Falls, t.fallen]
theorem Tied.none (t : Tied r m) {i} : ¬ r.held i ↔ m.held i = none := by rw [t.held]; cases m.held i <;> simp
theorem Tied.mark (t : Tied r m) (i : Seat L) : Tied (r.fall i) { m with book := m.booked i.1 (·.mark i.2), falling := some i } := by
  refine ⟨fun k => ?_, t.held⟩
  simp only [Deal.Record.fall, Memory.booked_apply, update_apply]
  split_ifs; exacts [congrArg _ (t.fallen _), t.fallen k]
/-- The tie passes to a record that changes as a request on a run changes it. -/
theorem Tied.stored (t : Tied r m) {y : Deal.Call L} {a : y.Reply} (e : r'.fallen = r.fallen)
    (e' : r'.held = (keeper y a).elim r.held fun p => update r.held p.1 true) : Tied r' (m.stored y a) := by
  rw [Memory.stored_eq]
  refine ⟨e ▸ t.fallen, fun i => ?_⟩
  rw [e']
  cases keeper y a with
  | none => exact t.held i
  | some p => simp only [Option.elim_some, update_apply]; split_ifs; exacts [rfl, t.held i]
variable (P) in
theorem Tied.serve (t : Tied r m) (x : Call E L) (s : σ) : Leaves (fun a => Tied (marking r x a.1) a.2.1) (c.serve P x (m, s)) := by
  by_cases e : ∃ i, x = .mark i
  · obtain ⟨i, rfl⟩ := e
    simp only [Code.serve]; split_ifs
    exacts [leaves_map _ fun _ => t.mark i, t]
  · refine leaves_weak (leaves_and (serve_step P c x m s) (serve_keeps P c x m s)) fun a h => ?_
    have : marking r x a.1 = r := by cases x <;> first | rfl | exact absurd ⟨_, rfl⟩ e
    rw [this]
    exact ⟨fun k => (t.fallen k).trans (h.1.marked (h.2.2 fun i q => e ⟨i, q⟩) k).symm, h.2.1 ▸ t.held⟩
/-- One answer keeps the keys, makes one step of the memory, keeps the tie, and keeps the share of each machine that holds
one or is corrupted. -/
theorem answering_step (F : Primitives E) (cell : (z : Deal.Cell L) → Prog Z R z.Ans) (code : Setting E → Dealt L → Code R E L σ)
    (x : Both E L) (κ) (ρ : Deal.Record L × Deal.Stock L) (s : σ) (t : Tied ρ.1 m) :
    Leaves (fun a => a.2.1 = κ ∧ Step ⟨F, .above κ.table⟩ m a.2.2.2.1 ∧ Tied a.2.2.1.1 a.2.2.2.1 ∧
      ∀ i, (m.held i).isSome ∨ i.2 ∈ (m.book i.1).marked → a.2.2.1.2.share i = ρ.2.share i) (answering F cell code x (κ, ρ, m, s)) := by
  rcases x with x | y
  · exact leaves_bind (leaves_and (serve_step _ _ x m s) (t.serve _ _ x s)) fun a h => ⟨rfl, h.1, h.2, fun _ _ => rfl⟩
  · refine leaves_bind (deal_frame _ cell none y ρ.1 ρ.2) fun a h => ⟨rfl, .stored _ y _ fun p e => t.none.1 (h.2.2.1 p e).1,
      t.stored h.1 h.2.1, fun i u => h.2.2.2 i fun p e q => ?_⟩
    subst q
    exact u.elim (fun u => (h.2.2.1 p e).1 (t.held _ ▸ u)) fun u => (h.2.2.1 p e).2 (t.fallen _ ▸ u)
/-- Before the change an answer keeps the form of the memory and all values of resharing but the corrupted parties. -/
theorem answering_early (F : Primitives E) (cell : (z : Deal.Cell L) → Prog Z R z.Ans) (code : Setting E → Dealt L → Code R E L σ)
    {x : Both E L} (e : x.isEarly) (κ) (ρ : Deal.Record L × Deal.Stock L) (s : σ) (h : Early m) (t : Tied ρ.1 m) :
    Leaves (fun a => a.2.1 = κ ∧ Early a.2.2.2.1 ∧ Tied a.2.2.1.1 a.2.2.2.1 ∧ a.2.2.1.2 = ρ.2) (answering F cell code x (κ, ρ, m, s)) := by
  rcases x with x | y
  · exact leaves_bind (leaves_and (serve_early _ _ e h s) (t.serve _ _ x s)) fun a h => ⟨rfl, h.1, h.2, rfl⟩
  · exact nomatch e
end Graupel.Reshare.Moves.Wide
