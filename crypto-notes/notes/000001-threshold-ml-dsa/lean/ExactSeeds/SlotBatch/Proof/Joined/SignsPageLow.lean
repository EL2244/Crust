import ExactSeeds.SlotBatch.Proof.Joined.SignsPageIdeal
import ExactSeeds.SlotBatch.Proof.Joined.Approved
/-! # The worth of a state below the simulator of the preparation, for given openings -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Page
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SeedEngine.Setting (User Hash user adversary put)
open Prep (preparing)
open Prep.Design (program)
open LowerBounds.Exact (law)
open Guess (leaves_pure leaves_any leaves_map leaves_mono leaves_all leaves_seq)
open scoped ENNReal

/-- All data of the argument. `ν` holds the input and the name of the batch once they are known, and `blank` says that the ideal game
has no batch yet. -/
structure Data where
  (Γ : Profile) (G : Engine Γ) (J : Mat → Setup Γ G) (h : ∀ A, (J A).D.Sound) (H : Bytes → Out) (E : Rho → Mat) (C : Finset G.H)
  (cap : ℕ) (a : Rho × Mat) (s : Pair) (hid : G.Streams) (x : (J a.2).Session) (k na k' : ℕ) (V : Held (rule J h) → ℝ≥0∞)
  (V₀ V₁ : ℝ≥0∞) (ν : Option ((J a.2).E.Name × (J a.2).E.Dg)) (blank : Prop)
  set : Set J C a k'
  fits : x.Lays ∅ k
  mean_go : ∀ z (named : ℕ → Vec 6 ℤ), (∀ g p, 0 ≤ named g p ∧ named g p ≤ Γ.f * 1023) →
    mean (law ((scene J h H C cap a s).vals.go 0 (batchOf x) z named (Held.empty _))) V ≤ V₁
  parse : ∀ p ∈ ν, ∃ z, (J a.2).X.parse p.1 = some z ∧ z.prog = program x.y
  asks : ∀ p ∈ ν, ∀ number, (J a.2).request p.1 0 number = some (batchOf x)

namespace Data
variable (D : Data)
abbrev S := D.J D.a.2
abbrev W : World := .plain D.H D.E
abbrev St := Protocol.State D.Γ.N (Held (rule D.J D.h))
abbrev Low := D.S.Desk (D.h _) × Under D.J D.h
abbrev Keeper := Clerk D.J D.h D.a.2
abbrev below := Proof.below D.J D.h D.H D.E D.C D.cap D.a D.s D.hid
/-- The parts and attempts that the openings let give output. -/
abbrev gives (o : Batch.Opened) := o.Gives D.S.D.batch 0 D.x.y.r
/-- The name is that of the batch. -/
def Is (rid : D.S.E.Dg) : Prop := ∃ p ∈ D.ν, p.2 = rid
/-- The facts on the ideal game. -/
def Fine (st : D.St) : Prop := Drawn D.J D.h D.H D.C D.cap D.s D.x st ∧ (¬ Going st → st.values = Held.empty _) ∧
  (D.blank → st.batches = [])
/-- The facts that last, for the openings `o`. -/
structure Kept (o : Batch.Opened) (u : D.Low) : Prop where
  table : ∀ p ∈ D.ν, u.1.table (.name p.1) = some p.2
  records : ∀ rid B, u.1.state.1.records rid = some B → D.Is rid ∧ B.req.prog = program D.x.y ∧
    (B.first ≠ none → u.1.state.2 rid ≠ none)
  held : ∀ rid y, u.1.state.2 rid = some y → ∃ B, u.1.state.1.records rid = some B ∧ (B.spoiled ∨ y.2 = D.gives o)
  fine : D.Fine u.2.1.2
  idle : (∀ rid, u.1.state.2 rid = none) → ¬ Going u.2.1.2
/-- The worth of a state: before the batch goes on, after it, and after a spoil. -/
def value (o : Batch.Opened) (u : D.Low) : ℝ≥0∞ :=
  if ∀ rid, u.1.state.2 rid = none then (if ∀ i < D.na, D.gives o .low i then D.V₁ else D.V₀)
  else if (∃ rid B, u.1.state.1.records rid = some B ∧ ¬ B.spoiled) ∧ Going u.2.1.2 then
    (if ∀ i < D.na, D.gives o .low i then D.V u.2.1.2.values else D.V₀) else 0
def Φ (o : Batch.Opened) (u : D.Low) : ℝ≥0∞ := if D.Kept o u then D.value o u else ⊤

variable {D} {o : Batch.Opened} {u u' : D.Low}
theorem Is.eq {r r' : D.S.E.Dg} (h : D.Is r) (h' : D.Is r') : r = r' := by
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨p', hp', rfl⟩ := h'
  rw [Option.mem_unique hp hp']
theorem kept_of (h : D.Φ o u ≠ ⊤) : D.Kept o u := by_contra fun c => h (if_neg c)
theorem Fine.same {st st' : D.St} (h : D.Fine st) (e : Same st st') : D.Fine st' := by
  obtain ⟨a, b, c, d, f, g⟩ := e.rest
  refine ⟨⟨?_, fun T hT go => ?_, by rw [c, d, f, g]; exact h.1.rest⟩, fun n => a ▸ h.2.1 (mt e.going.2 n),
    fun z => e.nil (h.2.2 z)⟩
  · rcases h.1.batches with n | ⟨go, sp, p, n⟩
    · exact .inl (e.nil n)
    · have := e.batches
      rw [n] at this
      obtain ⟨T, hT, eT⟩ : ∃ T, st'.batches = [T] ∧ (T.req, T.going) = (batchOf D.x, go) := by
        simpa [List.map_eq_singleton_iff] using this
      exact .inr ⟨T.going, T.spoiled, T.passed, by rw [hT, ← (Prod.mk.inj eT).1]⟩
  · obtain ⟨T', hT', go'⟩ := e.going.1 ⟨T, hT, go⟩
    rw [a, b]; exact h.1.values T' hT' go'

/-- How the records move at a call that lets no batch go on. -/
structure Moves (s s' : D.S.E.Func) (v : D.S.E.Dg → Prop) : Prop where
  stay : ∀ rid B, s.records rid = some B → ∃ B', s'.records rid = some B' ∧ B'.req = B.req ∧ (B.spoiled → B'.spoiled) ∧
    (B'.first ≠ none → B.first ≠ none ∨ v rid)
  new : ∀ rid B', s.records rid = none → s'.records rid = some B' → D.Is rid ∧ B'.req.prog = program D.x.y ∧ B'.first = none
theorem Moves.of_eq {s s' : D.S.E.Func} {v} (e : s'.records = s.records) : Moves s s' v :=
  ⟨fun _ B h => ⟨B, e ▸ h, rfl, id, .inl⟩, fun _ _ h h' => by rw [e, h] at h'; cases h'⟩
theorem Moves.note {s s' : D.S.E.Func} {v rid B B'} (h : s.records rid = some B) (e : s'.records = update s.records rid (some B'))
    (req : B'.req = B.req) (sp : B.spoiled → B'.spoiled) (first : B'.first ≠ none → B.first ≠ none ∨ v rid) : Moves s s' v := by
  refine ⟨fun r B₀ h₀ => ?_, fun r B₀ h₀ h₁ => ?_⟩ <;> by_cases c : r = rid
  · subst c; cases h.symm.trans h₀; exact ⟨B', by rw [e, update_self], req, sp, first⟩
  · exact ⟨B₀, by rwa [e, update_of_ne c], rfl, id, .inl⟩
  · subst c; rw [h] at h₀; cases h₀
  · rw [e, update_of_ne c, h₀] at h₁; cases h₁
theorem Moves.add {s s' : D.S.E.Func} {v rid B'} (h : s.records rid = none) (e : s'.records = update s.records rid (some B'))
    (new : D.Is rid ∧ B'.req.prog = program D.x.y ∧ B'.first = none) : Moves s s' v := by
  refine ⟨fun r B₀ h₀ => ⟨B₀, ?_, rfl, id, .inl⟩, fun r B₀ h₀ h₁ => ?_⟩ <;> by_cases c : r = rid
  · subst c; rw [h] at h₀; cases h₀
  · rwa [e, update_of_ne c]
  · subst c; rw [e, update_self] at h₁; cases h₁; exact new
  · rw [e, update_of_ne c, h₀] at h₁; cases h₁
/-- A step that draws no values does not raise the worth. -/
theorem calm (m : Moves u.1.state.1 u'.1.state.1 (u.1.state.2 · ≠ none))
    (v : ∀ rid, (u'.1.state.2 rid).map (·.2) = (u.1.state.2 rid).map (·.2))
    (t : ∀ z y, u.1.table z = some y → u'.1.table z = some y) (e : Same u.2.1.2 u'.2.1.2) : D.Φ o u' ≤ D.Φ o u := by
  by_cases c : D.Kept o u
  swap
  · rw [Φ, Φ, if_neg c]; exact le_top
  have vn (rid) : u'.1.state.2 rid = none ↔ u.1.state.2 rid = none := by
    rw [← Option.map_eq_none_iff (f := (·.2)), v, Option.map_eq_none_iff]
  have k : D.Kept o u' := by
    refine ⟨fun p hp => t _ _ (c.table p hp), fun rid B' h' => ?_, fun rid y hy => ?_, c.fine.same e,
      fun n => mt e.going.1 (c.idle fun rid => (vn rid).1 (n rid))⟩
    · cases h : u.1.state.1.records rid with
      | none => exact ⟨(m.new _ _ h h').1, (m.new _ _ h h').2.1, fun f => absurd (m.new _ _ h h').2.2 f⟩
      | some B =>
        obtain ⟨B₁, h₁, req, -, f⟩ := m.stay _ _ h
        cases h'.symm.trans h₁
        exact ⟨(c.records _ _ h).1, req ▸ (c.records _ _ h).2.1, fun n => mt (vn rid).1 ((f n).elim (c.records _ _ h).2.2 id)⟩
    · obtain ⟨y', hy', ey⟩ := Option.map_eq_some_iff.1 ((v rid).symm.trans (by rw [hy]; rfl))
      obtain ⟨B, hB, sp⟩ := c.held _ _ hy'
      obtain ⟨B', hB', -, sp', -⟩ := m.stay _ _ hB
      exact ⟨B', hB', sp.imp sp' fun g => ey.symm.trans g⟩
  rw [Φ, Φ, if_pos c, if_pos k, value, value, e.rest.1]
  simp only [vn, e.going]
  by_cases n : ∀ rid, u.1.state.2 rid = none
  · rw [if_pos n, if_pos n]
  rw [if_neg n, if_neg n]
  split
  · rename_i d
    obtain ⟨⟨rid, B', h', sp⟩, go⟩ := d
    obtain ⟨r, hr⟩ := not_forall.1 n
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hr
    obtain ⟨B, hB, -⟩ := c.held _ _ hy
    obtain ⟨B₁, h₁, -, sp₁, -⟩ := m.stay _ _ hB
    obtain rfl := (k.records _ _ h').1.eq (c.records _ _ hB).1
    cases h'.symm.trans h₁
    exact (if_pos ⟨⟨_, B, hB, mt sp₁ sp⟩, go⟩).ge
  · exact zero_le

section Base
variable (w : D.Keeper) (ends : D.S.Table → ℕ → D.S.E.Dg → D.S.E.Str → D.S.Offer (D.h _) → Prop) (want : Option D.S.E.Dg)
theorem offer_same (y) (u : Under D.J D.h) : ∀ r ∈ (lawWith D.below ((w.back D.W).offer y) u).support, Same u.1.2 r.2.1.2 := by
  intro r hr
  obtain ⟨z, hz, hr⟩ := mem_lawWith_seq.1 hr
  have := ask_same (by exact trivial) u z hz
  split at hr
  · rwa [mem_lawWith_pure.1 hr]
  · rwa [(mem_lawWith_sample.1 hr).2]
theorem spoil_same (rid B held) (u : Under D.J D.h) :
    ∀ r ∈ (lawWith D.below ((w.back D.W).spoil rid B held) u).support, Same u.1.2 r.2.1.2 := by
  intro r hr
  obtain ⟨z, hz, hr⟩ := mem_lawWith_seq.1 hr
  have := ask_same (by exact trivial) u z hz
  split at hr <;> rwa [mem_lawWith_pure.1 hr]
theorem answers_same (z) (d) (u : Under D.J D.h) : ∀ r ∈ (lawWith D.below (answers (w.back D.W) ends z d) u).support,
    (∀ z y, d.1 z = some y → r.1.2.1 z = some y) ∧ Same u.1.2 r.2.1.2 ∧ r.1.2.1 z = some r.1.1 := by
  intro r hr
  unfold answers at hr
  split at hr
  · rw [mem_lawWith_pure.1 hr]; exact ⟨fun _ _ => id, .refl _, ‹_›⟩
  · rename_i n
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    refine ⟨fun z' v e => (update_of_ne (by rintro rfl; rw [n] at e; cases e) ..).trans e, ?_,
      update_self z (some y.1.1) d.1⟩
    have one {α β : Type} {l : PMF α} {f : α → β} {y} (hy : y ∈ (lawWith D.below (f <$> sample l) u).support) : Same u.1.2 y.2.1.2 := by
      obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 hy
      rw [(mem_lawWith_sample.1 hb).2]; exact .refl _
    unfold fresh at hy
    split at hy
    · split at hy
      · obtain ⟨b, hb, hy⟩ := mem_lawWith_seq.1 hy
        obtain ⟨c, hc, hy⟩ := mem_lawWith_seq.1 hy
        rw [mem_lawWith_pure.1 hy, (mem_lawWith_sample.1 hc).2]
        exact offer_same w _ u b hb
      · exact one (y := y) hy
    · exact one (y := y) hy
theorem served_same {α : Type} (p : Prog D.S.E.Hash (Hash.Ans D.S.E) α) {P : α → Prop} (hp : Leaves P p) (d) (u : Under D.J D.h) :
    ∀ r ∈ (lawWith D.below (p.serve (answers (w.back D.W) ends) d) u).support,
      P r.1.1 ∧ (∀ z y, d.1 z = some y → r.1.2.1 z = some y) ∧ Same u.1.2 r.2.1.2 := fun r hr =>
  ⟨lawWith_leaves (leaves_under _ hp d) u r hr, lawWith_serve_inv
    (Inv := fun d' (u' : Under D.J D.h) => (∀ z y, d.1 z = some y → d'.1 z = some y) ∧ Same u.1.2 u'.1.2)
    (fun z d' u' i y hy => let ⟨a, b, _⟩ := answers_same w ends z d' u' y hy; ⟨fun z v e => a z v (i.1 z v e), i.2.trans b⟩)
    p ⟨fun _ _ => id, .refl _⟩ r hr⟩

/-- The preparation over the ideal game, as a host. -/
abbrev low := under D.below (base (w.back D.W) ends want)
/-- A step of the preparation on its own state. -/
theorem run_calm {α : Type} {d : D.S.Desk (D.h _)} {u₀ : D.Low} {u : Under D.J D.h}
    {p : Prog D.S.E.Hash (Hash.Ans D.S.E) (α × Prep.State D.S.E (D.S.ρ (D.h _)))}
    (hp : Leaves (fun y => Moves u₀.1.state.1 y.2.1 (u₀.1.state.2 · ≠ none) ∧
      ∀ rid, (y.2.2 rid).map (·.2) = (u₀.1.state.2 rid).map (·.2)) p) (t : d.table = u₀.1.table) (e : Same u₀.2.1.2 u.1.2) :
    ∀ r ∈ (lawWith D.below ((fun y => (y.1.1, { d with state := y.1.2, table := y.2.1, offers := y.2.2 })) <$>
      p.serve (answers (w.back D.W) ends) (d.table, d.offers)) u).support, D.Φ o (r.1.2, r.2) ≤ D.Φ o u₀ := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  obtain ⟨a, b, c⟩ := served_same w ends p hp _ u y hy
  exact calm a.1 a.2 (t ▸ b) (e.trans c)
end Base
end Data
end ExactSeeds.SlotBatch.Joined.Proof.Page
