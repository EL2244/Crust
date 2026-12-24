import Refine.Frazil.Proof.Joined.Plan.Calls
/-! # The program before its first slot -/
noncomputable section
namespace Refine.Frazil.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program (Plan Program Parties)
open Refine.SeedEngine.Batch.Build (word vec Built Call)
variable {t : seed_engine.keys.Terms} {a : Parties} {g : Prop} [Decidable g] {U : U32} {B : ℕ}

/-- An empty program, with the guards U if g holds. -/
def guarded (t : seed_engine.keys.Terms) (a : Parties) (g : Prop) [Decidable g] (U : U32) : Program :=
  if g then Build.guard U false (Build.new t a) else Build.new t a
/-- The same with a check ring of B bits. -/
def begun (t : seed_engine.keys.Terms) (a : Parties) (g : Prop) [Decidable g] (U : U32) (B : ℕ) : Program := Build.checkRing (word B) (guarded t a g U)
theorem begun_plan {c} (e : begun t a g U B = c) : c.plan = { (Build.new t a).plan with seals := if g then some ⟨U, false, vec [], false⟩ else none } ∧
    c.wide = some (word B) ∧ c.slot = 0#usize := by
  subst e
  unfold begun guarded
  split <;> exact ⟨rfl, rfl, rfl⟩
theorem begun_packs {c} (e : begun t a g U B = c) : c.packs = true := by
  subst e
  unfold begun guarded
  split <;> rfl
theorem guarded_st (v : Valid t) (f : t.slots.val = 1 ∨ a.folds = false) : St (guarded t a g U) 1 := by
  have e {α : Type} : (vec ([] : List α)).val = [] := vec_val (by simp)
  have b : Built (Build.new t a) 0 := .new _ _ 0 v f (by norm_num)
  unfold guarded
  split
  · exact ⟨⟨1, le_rfl, .call (.guard U false) b trivial le_rfl (by norm_num)⟩, by simp [Build.guard, Build.need, Build.new, e],
      by simp [Build.guard, Build.need, Build.new, e], by simp [Build.guard, Build.need, Build.new, e], by simp [Build.guard, Build.need, Build.new, e]⟩
  · exact ⟨⟨0, by omega, b⟩, by simp [Build.new, e], by simp [Build.new, e], by simp [Build.new, e], by simp [Build.new, e]⟩
/-- No rule is broken if the parties fit and f + 1 preparers or more guard. -/
theorem begun_ok {c} (e : begun t a g U B = c) (hB : 1 ≤ B ∧ B ≤ 41) (h : (Build.new t a).refused = false)
    (hU : g → Build.Within U a.preparers ∧ t.f.val < Build.card U) : c.refused = false := by
  have v {α : Type} : (vec ([] : List α)).val = [] := vec_val (by simp)
  subst e
  refine (Build.need_refused ..).2 ⟨?_, by rwa [wval (by omega)]⟩
  unfold guarded
  split
  · exact (Build.need_refused ..).2 ⟨h, v, rfl, (hU ‹_›).1, (hU ‹_›).2, by simp [Build.new], nofun, rfl⟩
  · exact h
theorem begun_spec (E : Engine) (W : Words64) (v : Valid t) (f : t.slots.val = 1 ∨ a.folds = false) (hB : 1 ≤ B ∧ B ≤ 41) {β : Type}
    {k : Program → Result β} {Q : β → Prop} (h : ∀ c, begun t a g U B = c → St c 2 → k c ⦃ Q ⦄) :
    (Program.new t a >>= fun c => (if g then seed_engine.program.sealed.Program.guard c U false else pure c) >>= fun c =>
      Program.check_ring c (word B) >>= k) ⦃ Q ⦄ := by
  have s := guarded_st (g := g) (U := U) v f
  have ok : (Call.checkRing (word B)).Ok (guarded t a g U) := by show 1 ≤ (word B).val ∧ (word B).val ≤ 41; rwa [wval (by omega)]
  have e := (made E W _).checkRing _ (s.may (K := 1) ok le_rfl (by norm_num))
  have s' := checkRing_ok E W s hB (by norm_num)
  rw [e] at s'
  have e' : (if g then seed_engine.program.sealed.Program.guard (Build.new t a) U false else pure (Build.new t a)) = Result.ok (guarded t a g U) := by
    unfold guarded
    split
    exacts [(E.guards _).1 .., rfl]
  rw [(E.calls W).1 _ _ v, bind_tc_ok, e', bind_tc_ok, e, bind_tc_ok]
  exact h _ rfl ((spec_ok _).1 s').1
/-- An empty program, with the guards U and no packing if g holds. -/
def unpacked (t : seed_engine.keys.Terms) (a : Parties) (g : Prop) [Decidable g] (U : U32) : Program :=
  if g then Build.packing false (guarded t a g U) else guarded t a g U
theorem unpacked_facts {c} (e : unpacked t a g U = c) (v : Valid t) (f : t.slots.val = 1 ∨ a.folds = false) : St c 1 ∧
    c.plan = { (Build.new t a).plan with seals := if g then some ⟨U, false, vec [], false⟩ else none } ∧ c.wide = none ∧ c.slot = 0#usize ∧
    ((Build.new t a).refused = false → (g → Build.Within U a.preparers ∧ t.f.val < Build.card U) → c.refused = false) := by
  have s := guarded_st (g := g) (U := U) v f
  have z {α : Type} : (vec ([] : List α)).val = [] := vec_val (by simp)
  subst e
  unfold unpacked
  split
  · refine ⟨⟨let ⟨k, x, y⟩ := s.built; ⟨k, x, .pack false y⟩, s.lengths, s.rounds, s.masks, s.bare⟩, ?_⟩
    rw [guarded, if_pos ‹_›]
    exact ⟨rfl, rfl, rfl, fun h hU => (Build.need_refused ..).2 ⟨h, z, rfl, (hU ‹_›).1, (hU ‹_›).2, by simp [Build.new], nofun, rfl⟩⟩
  · refine ⟨s, ?_⟩
    rw [guarded, if_neg ‹_›]
    exact ⟨rfl, rfl, rfl, fun h _ => h⟩
theorem unpacked_eq (E : Engine) (W : Words64) (v : Valid t) {β : Type} (k : Program → Result β) : (Program.new t a >>= fun c =>
    (if g then seed_engine.program.sealed.Program.guard c U false >>= (Program.pack · false) else pure c) >>= k) = k (unpacked t a g U) := by
  rw [(E.calls W).1 _ _ v, bind_tc_ok, unpacked, guarded]
  split
  · rw [(E.guards _).1, bind_tc_ok, E.packs, bind_tc_ok]
  · exact bind_tc_ok ..

end Refine.Frazil.Joined
