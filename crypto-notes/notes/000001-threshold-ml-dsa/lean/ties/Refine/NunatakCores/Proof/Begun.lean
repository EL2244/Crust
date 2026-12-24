import Refine.SeedEngine.Proof.Program.Kinds
import Refine.SeedEngine.Proof.Program.Guards
import Refine.SeedEngine.Proof.Program
import Refine.SeedEngine.Statement.HonestSealed
/-! # The empty program, with guards or none -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Result Rust seed_engine Classical Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Build
open seed_engine.program hiding Ring Unit
variable {on : Bool} {t : keys.Terms} {p : Parties} {U : U32}

def begun (on : Bool) (t : keys.Terms) (p : Parties) (U : U32) : Program :=
  { new t p with plan.seals := if on then some ⟨U, false, vec [], false⟩ else none
                 refused := (if on then guard U false (new t p) else new t p).refused }
theorem begun_eq : (if on then guard U false (new t p) else new t p) = begun on t p U := by cases on <;> rfl
theorem begun_built (v : Valid t) (one : t.slots.val = 1 ∨ p.folds = false) : Built (begun on t p U) 1 := by
  rw [← begun_eq]; split
  exacts [.call (.guard U false) (.new _ _ 0 v one (by norm_num)) trivial le_rfl (by norm_num), .new _ _ 1 v one (by norm_num)]
theorem begun_ok (h : (new t p).refused = false) (g : on → Within U p.preparers ∧ t.f.val < card U) : (begun on t p U).refused = false := by
  rw [← begun_eq]; split
  · exact (need_refused ..).2 ⟨h, by simp [new], rfl, (g ‹_›).1, (g ‹_›).2, by simp [new], by simp, rfl⟩
  · exact h
theorem begun_runs : (if on then sealed.Program.guard (new t p) U false else pure (new t p)) = ok (begun on t p U) := by
  rw [← begun_eq, (guards_holds _).1]; split <;> rfl
theorem kind_next (c : Program) (x : Call) (g : ∀ U b, x ≠ .guard U b) : kindOf (x.next c).plan = kindOf c.plan := by
  by_cases s : ∃ b, x = .seal b
  · obtain ⟨b, rfl⟩ := s; exact kindOf_seal ..
  · exact ((OfKind.refl c).call x g fun b e => s ⟨b, e⟩).2
/-- A plan of this kind has these guards, or none. -/
theorem begun_kind {P : Plan} (e : kindOf P = kindOf (begun on t p U).plan) : (on = false → P.seals = none) ∧ guards P = if on then U.val else 0 :=
  ⟨fun z => plain_of_kind e (by simp [begun, z]), by rw [guards_of_kind e]; cases on <;> rfl⟩
/-- finish keeps the guards, and its plan takes the keys of its form. -/
theorem begun_kept {c : Program} {P : Plan} (e : kindOf c.plan = kindOf (begun on t p U).plan) (k : Keeps c P) (R : Plain P) :
    guards P = (if on then U.val else 0) ∧ ∀ k : keys.Keys, on = k.«seal».isSome → GuardedAs P k := by
  have := k.seals.trans (seals_of_kind e)
  unfold guards GuardedAs
  cases on <;> cases a : P.seals <;> simp [a, begun] at this ⊢
  · exact fun _ => .inl
  exact ⟨by rw [this.1], fun k h => ⟨h, R.whole.1, R.whole.2.1, by simp [this.2]⟩⟩
theorem bare_fields {c n} (h : Built c n) {P} (e : P ∈ Build.finish c) (hp : ∀ x ∈ c.plan.nodes.val, PlainRing x.ring) : OnFields (barePlan P) := by
  obtain ⟨-, tn, ok, rfl⟩ := finish_some e
  have s := staged h
  have pl := h.plainClosed
  unfold closed at ok ⊢
  generalize checked (weigh (linked (opening c))) = d at *
  have hs := s.inv.1
  obtain ⟨a, b⟩ := pl hp
  have h := (s.runOk ok tn).plain
  have sm := hs.simple h.toRegular
  refine ⟨⟨⟨⟨h.terms, h.parties, h.lengths, h.nodes, h.steps, h.publics, h.rounds⟩, h.batch, h.rings, h.kind.1, by simp [guards, barePlan]⟩, h.whole⟩,
    ⟨a.1, a.2, a.3, a.4, fun G hG => ?_, b⟩, ⟨sm.batch, sm.steps, sm.lines, sm.picks⟩, rfl⟩
  obtain ⟨r, hr, rfl⟩ := mem_get hG
  rw [show (barePlan (Build.settle d).plan).regions = (Build.settle d).plan.regions from rfl, settle_length hs] at hr
  rw [show (barePlan (Build.settle d).plan).regions.val[r]! = _ from settle_region hs hr]
  exact (a.5 _ (get_mem hr) :)
/-- A program on fields gives a plan on fields, with its guards if it has some. -/
theorem begun_fields (W : Words64) {c n P} (b : Built c n) (f : P ∈ Build.finish c) (hp : ∀ x ∈ c.plan.nodes.val, PlainRing x.ring)
    (e : kindOf c.plan = kindOf (begun on t p U).plan) (u : U.val ≠ 0) : if on then GuardedFields P else OnFields P := by
  obtain ⟨R, -, -, k, o⟩ := (closes_holds W c n b).2 P f
  split
  · exact ⟨bare_fields b f hp, by rwa [(begun_kept e k R.plain).1, if_pos ‹_›], R.plain.kind.2⟩
  · exact o hp ((begun_kind e).1 (Bool.eq_false_iff.2 ‹_›))

end Refine.NunatakCores.Proof
