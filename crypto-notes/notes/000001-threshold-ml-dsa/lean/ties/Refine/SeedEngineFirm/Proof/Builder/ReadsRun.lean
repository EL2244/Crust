import Refine.SeedEngineFirm.Statement.Program
import Refine.SeedEngineFirm.Proof.Plans.Reads
import Refine.SeedEngine.Proof.Plan.Seals
import Refine.SeedEngine.Proof.Program.Drawn
/-! # The rule on places of a firm run -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder.Local
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Build (word set vec snoc most card need told bare one addShown word_val word_eq vec_eq vec_val snoc_val most_append most_le le_most)
open Build.Code (eq_ok of_eq unc idx sidx push_eq last_eq need_eq need_true need_congr ext' ext'')
open Plans (each_loop last_mem ite_spec word_max vec_max)
variable {c : Program}

theorem decide_ok {m : Result Bool} {p : Prop} {i : Decidable p} (h : m ⦃ b => (b = true ↔ p) ⦄) : m = ok (decide p) :=
  eq_ok (spec_mono h fun _ e => Bool.eq_iff_iff.2 (e.trans decide_eq_true_iff.symm))
theorem whole_eq {ring : Ring} (h : ring ≠ .Six ∧ ring ≠ .Large6) : program.Ring.whole ring = ok (decide (WholeRing ring)) := by
  cases ring <;> simp_all [program.Ring.whole, WholeRing, Full.Whole]
theorem _root_.Refine.SeedEngineFirm.FirmRing.no_six {bits : ℕ} {ring : Ring} (h : FirmRing bits ring) : ring ≠ .Six ∧ ring ≠ .Large6 := by
  rcases h with (e | e | e | e) | (e | e) | ⟨n, -, ⟨e, -⟩ | ⟨e, -⟩⟩ <;> simp [e]
theorem empty_eq {T : Type} (v : alloc.vec.Vec T) : alloc.vec.Vec.is_empty Global v = ok (decide (v.val = [])) :=
  eq_ok (spec_mono (alloc.vec.Vec.is_empty_spec _ v) fun _ h => by rw [h, Bool.eq_iff_iff]; simp)
/-- A loop from 0 that clears a flag where the test p fails. -/
theorem all_eq (body : Span × Bool → Result (ControlFlow (Span × Bool) Bool)) (p : ℕ → Prop) (n : Usize) (s : Bool)
    (hs : ∀ (i : Usize) it it' x, i.val < n.val → nextOf it = ok (some i, it') → body (it, x) = ok (.cont (it', x && decide (p i.val))))
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) = ok (.done x)) :
    loop body (⟨0#usize, n⟩, s) = ok (s && decide (∀ j < n.val, p j)) :=
  eq_ok (spec_mono (all_loop body p _ n s (by simp) (fun i it it' x _ hi e => of_eq (hs i it it' x hi e) ⟨_, rfl, by simp⟩)
    fun it it' x e => of_eq (hd it it' x e) rfl) fun r h => by rw [Bool.eq_iff_iff, h]; simp)
theorem forall_at {α : Type} [Inhabited α] {l : List α} {p : α → Prop} : (∀ j < l.length, p l[j]!) ↔ ∀ x ∈ l, p x :=
  ⟨fun h x hx => by obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx; exact getElem!_pos l j hj ▸ h j hj,
    fun h j hj => h _ (by rw [getElem!_pos l j hj]; exact List.getElem_mem hj)⟩
theorem kept_before_eq (l : Slice Step) (r : Usize) (h : ∀ s ∈ l.val, s.round.val + 2 < 2 ^ 32) : firm.kept_before l r =
    ok (!decide (∀ t ∈ l.val, t.kind = .Kept → r.val ≤ t.round.val ∨ t.round.val + 2 < r.val)) := by
  unfold firm.kept_before firm.kept_before_loop
  refine eq_ok (each_loop l.val _ (fun k (x : Bool) => x = !decide (∀ t ∈ k, t.kind = .Kept → r.val ≤ t.round.val ∨ t.round.val + 2 < r.val)) _ _ _
    (by simp) (by simp) (fun i it it' s k x hi hx _ sub e hs => ?_) fun it it' s e hs => ?_)
  · have := h x (last_mem sub)
    simp only [firm.kept_before_loop.body, e, bind_tc_ok, unc, sidx _ _ hi, hx, isKept_eq, Build.Code.add_eq x.round 2#usize this]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hs, Bool.eq_iff_iff]
    simp only [List.forall_mem_append, List.forall_mem_singleton, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, UScalar.lt_equiv, UScalar.le_equiv, word_val (show x.round.val + (2#usize).val < _ from this), not_and_or]
    refine or_congr_right ?_
    show _ ∧ r.val ≤ x.round.val + 2 ↔ _
    by_cases x.kind = .Kept <;> simp [*]
  · simp only [firm.kept_before_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
theorem admits_firm_eq (p : Usize) (hp : p.val < c.plan.steps.val.length)
    (h : ∀ s ∈ c.plan.steps.val, (s.ring ≠ .Six ∧ s.ring ≠ .Large6) ∧ s.round.val + 2 < 2 ^ 32) :
    firm.Program.admits_firm c p = ok (decide (Admitted c.plan p.val)) := by
  have w := whole_eq (h _ (step_eq hp ▸ List.getElem_mem hp)).1
  refine decide_ok ?_
  unfold firm.Program.admits_firm firm.linear_or_small Admitted
  simp only [idx _ _ hp, bind_tc_ok, ← step.eq_1, kept_before_eq c.plan.steps.deref _ fun s hs => (h s (by simpa using hs)).2, isKept_eq, isOpen_eq,
    empty_eq, Plans.is_bare_eq, Plans.after_reveal_eq, w, deref_val, unc, decide_eq_true_eq]
  generalize step c.plan p.val = s
  cases s.form <;> cases s.packed <;> by_cases b : IsBare c.plan p.val <;> simp only [b, bind_tc_ok, if_true, if_false, spec_ok, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_not] <;> simp [UScalar.eq_equiv (x := s.round)] <;> tauto
theorem admits_firm_run_eq (h : ∀ s ∈ c.plan.steps.val, (s.ring ≠ .Six ∧ s.ring ≠ .Large6) ∧ s.round.val + 2 < 2 ^ 32) :
    firm.Program.admits_firm_run c = ok (decide (c.plan.checks.val = [] ∧ ∀ p < c.plan.steps.val.length, Admitted c.plan p)) := by
  unfold firm.Program.admits_firm_run firm.Program.admits_upto firm.Program.admits_upto_loop
  simp only [empty_eq, bind_tc_ok]
  rw [all_eq _ (Admitted c.plan) _ _ (fun i it it' x hi e => by
    simp only [firm.Program.admits_upto_loop.body, e, bind_tc_ok, unc, admits_firm_eq i (by simpa using hi) h])
    fun it it' x e => by simp only [firm.Program.admits_upto_loop.body, e, bind_tc_ok, unc]]
  simp

end Refine.SeedEngineFirm.Builder.Local
