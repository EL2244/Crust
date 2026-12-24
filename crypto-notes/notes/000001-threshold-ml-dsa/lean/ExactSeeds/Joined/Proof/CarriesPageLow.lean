import ExactSeeds.Joined.Proof.SignsPage
import ExactSeeds.Joined.Proof.CarriesDefs
/-! # The worth of a state below the simulator of the preparation, after an earlier batch -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Carry.Paging
open Classical Finset Function Common Setup
open Shares (Engine)
open SeedEngine.Setting (User Hash Adv Both Call user adversary put front)
open Prep (preparing mends draws opens mix about)
open Prep.Design (program)
open LowerBounds.Exact (law)
open Guess (leaves_pure leaves_any leaves_map leaves_mono leaves_all leaves_seq leaves_via middle)
open Page (Lasts Same Under Mild Soft Bounds ask_same ask_name ask_go went mem_under adversary_req note_gives handed mean_opens)
open scoped ENNReal

/-- The second batch has gone on. -/
def Next {N : ℕ} {τ : Type} (st : Protocol.State N τ) : Prop := ∃ T ∈ st.batches[1]?, T.going = true
theorem next_same {N : ℕ} {τ : Type} {st st' : Protocol.State N τ} (h : Same st st') : Next st' ↔ Next st := by
  have (s : Protocol.State N τ) : Next s ↔ ∃ y ∈ (s.batches.map fun T => (T.req, T.going))[1]?, y.2 = true := by
    unfold Next; rw [List.getElem?_map]; cases s.batches[1]? <;> simp
  rw [this, this, h.batches]

/-- All data of the argument. The first batch has the input `first`, the name `old` and the values `w`. `ν` holds the input and the name of
the second batch once they are known, and `blank` says that the ideal game has no second batch yet. -/
structure Data where
  (Γ : Profile) (G : Engine Γ) (J : Mat → Setup Γ G) (h : ∀ A, (J A).D.Sound) (H : Bytes → Out) (E : Rho → Mat) (C : Finset G.H)
  (a : Rho × Mat) (s : Pair) (hid : G.Streams) (x : (J a.2).Session) (z : (J a.2).Second) (k' l : ℕ) (e : ℝ≥0∞)
  (first : (J a.2).E.Name) (old g : (J a.2).E.Dg) (w : Held (rule J h)) (V : Held (rule J h) → ℝ≥0∞)
  (V₀ V₁ : ℝ≥0∞) (ν : Option ((J a.2).E.Name × (J a.2).E.Dg)) (blank : Prop)
  set : Set J C a k'
  fits : x.Fits C 1
  later : z.Fits x l e
  names : (J a.2).order first = some x.y
  mean_go : ∀ y (named : ℕ → Vec 6 ℤ), (∀ g p, 0 ≤ named g p ∧ named g p ≤ Γ.f * 1023) →
    mean (law ((scene J h H C 2 a s).vals.go 1 (secondOf x z) y named w)) V ≤ V₁
  parse : ∀ p ∈ ν, ∃ y, (J a.2).X.parse p.1 = some y ∧ y.prog = program (z.y old)
  apart : ∀ p ∈ ν, p.1 ≠ first
  asks : ∀ p ∈ ν, ∀ number, (∀ n ∈ number old, n = 0) → ∀ q ∈ (J a.2).request p.1 1 number, q = secondOf x z

namespace Data
variable (D : Data)
abbrev S := D.J D.a.2
abbrev W : World := .plain D.H D.E
abbrev St := Protocol.State D.Γ.N (Held (rule D.J D.h))
abbrev Low := D.S.Desk (D.h _) × Under D.J D.h
abbrev Keeper := Clerk D.J D.h D.a.2
abbrev below := Proof.below D.J D.h D.H D.E D.C 2 D.a D.s D.hid
/-- The program of the second batch. -/
abbrev P := program (D.z.y D.old)
/-- The parts and attempts that the openings let give output. -/
abbrev gives (o : Batch.Opened) := o.Gives D.S.D.batch 0 D.z.r
/-- The name is that of the second batch. -/
def Is (rid : D.S.E.Dg) : Prop := ∃ p ∈ D.ν, p.2 = rid
/-- The facts on the ideal game. -/
structure Fine (st : D.St) : Prop where
  batches : ∃ T l, st.batches = T :: l ∧ T.req = batchOf D.x ∧ T.going = true ∧ l.length ≤ 1 ∧ ∀ T' ∈ l, T'.req = secondOf D.x D.z
  values : Next st → st.owner (0, 0) = some (1, 0) ∧ ∃ named kp f m ω ζ, st.values =
    ExactSeeds.Proof.Runs.laid (scene D.J D.h D.H D.C 2 D.a D.s) (secondOf D.x D.z) 1 named D.w kp f m ω ζ
  rest : (st.errors = fun _ _ => none) ∧ st.given = [] ∧ (∀ m ∈ st.signed, m = D.x.msg) ∧ D.x.msg ∈ st.signed
  early : ¬ Next st → st.values = D.w
  blank : D.blank → st.batches.length = 1
/-- The facts that last, for the openings `o`. -/
structure Kept (o : Batch.Opened) (u : D.Low) : Prop where
  table : ∀ p ∈ D.ν, u.1.table (.name p.1) = some p.2
  past : u.1.state.1.records D.old ≠ none ∧ u.1.state.2 D.old ≠ none
  records : ∀ rid B, rid ≠ D.old → u.1.state.1.records rid = some B → D.Is rid ∧ B.req.prog = D.P ∧
    (B.first ≠ none → u.1.state.2 rid ≠ none)
  held : ∀ rid y, rid ≠ D.old → u.1.state.2 rid = some y →
    ∃ B, u.1.state.1.records rid = some B ∧ (B.spoiled ∨ y.2 = D.gives o)
  fine : D.Fine u.2.1.2
  idle : (∀ rid ≠ D.old, u.1.state.2 rid = none) → ¬ Next u.2.1.2
/-- The worth of a state: before the batch goes on, after it, and after a spoil. -/
def value (o : Batch.Opened) (u : D.Low) : ℝ≥0∞ :=
  if ∀ rid ≠ D.old, u.1.state.2 rid = none then (if D.gives o .low 0 then D.V₁ else D.V₀)
  else if (∃ rid ≠ D.old, ∃ B, u.1.state.1.records rid = some B ∧ ¬ B.spoiled) ∧ Next u.2.1.2 then
    (if D.gives o .low 0 then D.V u.2.1.2.values else D.V₀) else 0
def Φ (o : Batch.Opened) (u : D.Low) : ℝ≥0∞ := if D.Kept o u then D.value o u else ⊤

variable {D} {o : Batch.Opened} {u u' : D.Low}
theorem Is.eq {r r' : D.S.E.Dg} (h : D.Is r) (h' : D.Is r') : r = r' := by
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨p', hp', rfl⟩ := h'
  rw [Option.mem_unique hp hp']
theorem kept_of (h : D.Φ o u ≠ ⊤) : D.Kept o u := by_contra fun c => h (if_neg c)
theorem Fine.same {st st' : D.St} (h : D.Fine st) (e : Same st st') : D.Fine st' := by
  obtain ⟨a, b, c, -, f, g⟩ := e.rest
  have len := congrArg List.length e.batches
  simp only [List.length_map] at len
  refine ⟨?_, fun n => by rw [a, b]; exact h.values ((next_same e).1 n), by rw [c, f, g]; exact h.rest,
    fun n => a ▸ h.early (mt (next_same e).2 n), fun z => len.trans (h.blank z)⟩
  obtain ⟨T, l, n, req, go, short, all⟩ := h.batches
  have := e.batches
  rw [n, List.map_cons] at this
  obtain ⟨T', l', n', e₁, e₂⟩ := List.map_eq_cons_iff.1 this
  refine ⟨T', l', n', (Prod.mk.inj e₁).1.trans req, (Prod.mk.inj e₁).2.trans go, ?_, fun T₁ h₁ => ?_⟩
  · have := congrArg List.length e₂
    simp only [List.length_map] at this
    omega
  · obtain ⟨T₂, h₂, e₃⟩ := List.mem_map.1 (e₂ ▸ List.mem_map_of_mem (f := fun T : Protocol.Batch D.Γ.N => (T.req, T.going)) h₁)
    exact (Prod.mk.inj e₃).1.symm.trans (all T₂ h₂)

/-- How the records move at a call that lets no batch go on. -/
structure Moves (s s' : D.S.E.Func) (v : D.S.E.Dg → Prop) : Prop where
  stay : ∀ rid B, s.records rid = some B → ∃ B', s'.records rid = some B' ∧ B'.req = B.req ∧ (B.spoiled → B'.spoiled) ∧
    (B'.first ≠ none → B.first ≠ none ∨ v rid)
  new : ∀ rid B', s.records rid = none → s'.records rid = some B' → D.Is rid ∧ B'.req.prog = D.P ∧ B'.first = none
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
    (new : D.Is rid ∧ B'.req.prog = D.P ∧ B'.first = none) : Moves s s' v := by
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
    refine ⟨fun p hp => t _ _ (c.table p hp), ⟨?_, mt (vn _).1 c.past.2⟩, fun rid B' ne h' => ?_, fun rid y ne hy => ?_,
      c.fine.same e, fun n => mt (next_same e).1 (c.idle fun rid ne => (vn rid).1 (n rid ne))⟩
    · obtain ⟨B, hB⟩ := Option.ne_none_iff_exists'.1 c.past.1
      obtain ⟨B', hB', -⟩ := m.stay _ _ hB
      simp [hB']
    · cases h : u.1.state.1.records rid with
      | none => exact ⟨(m.new _ _ h h').1, (m.new _ _ h h').2.1, fun f => absurd (m.new _ _ h h').2.2 f⟩
      | some B =>
        obtain ⟨B₁, h₁, req, -, f⟩ := m.stay _ _ h
        cases h'.symm.trans h₁
        exact ⟨(c.records _ _ ne h).1, req ▸ (c.records _ _ ne h).2.1,
          fun n => mt (vn rid).1 ((f n).elim (c.records _ _ ne h).2.2 id)⟩
    · obtain ⟨y', hy', ey⟩ := Option.map_eq_some_iff.1 ((v rid).symm.trans (by rw [hy]; rfl))
      obtain ⟨B, hB, sp⟩ := c.held _ _ ne hy'
      obtain ⟨B', hB', -, sp', -⟩ := m.stay _ _ hB
      exact ⟨B', hB', sp.imp sp' fun g => ey.symm.trans g⟩
  rw [Φ, Φ, if_pos c, if_pos k, value, value, e.rest.1]
  simp only [vn, next_same e]
  by_cases n : ∀ rid ≠ D.old, u.1.state.2 rid = none
  · rw [if_pos n, if_pos n]
  rw [if_neg n, if_neg n]
  split
  · rename_i d
    obtain ⟨⟨rid, ne, B', h', sp⟩, go⟩ := d
    obtain ⟨r, nr, hr⟩ : ∃ r, r ≠ D.old ∧ u.1.state.2 r ≠ none := by simpa using n
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hr
    obtain ⟨B, hB, -⟩ := c.held _ _ nr hy
    obtain ⟨B₁, h₁, -, sp₁, -⟩ := m.stay _ _ hB
    obtain rfl := (k.records _ _ ne h').1.eq (c.records _ _ nr hB).1
    cases h'.symm.trans h₁
    exact (if_pos ⟨⟨_, ne, B, hB, mt sp₁ sp⟩, go⟩).ge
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
end ExactSeeds.Joined.Proof.Carry.Paging
