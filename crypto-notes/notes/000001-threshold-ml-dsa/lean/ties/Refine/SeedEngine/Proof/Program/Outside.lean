import Refine.SeedEngine.Proof.Program.Slots
import Refine.SeedEngine.Proof.Program.Even
/-! # A program of sources alone -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
variable {c : Program} {n : ℕ}

theorem drawnOnly_eq (c : Program) : Program.outside_loop0 ⟨0#usize, c.plan.nodes.len⟩ c =
    ok (need c (∀ x ∈ c.plan.nodes.val, ∃ r a, x.op = .Drawn r a ∨ x.op = .Second r a)) := by
  unfold Program.outside_loop0
  have := Forms.take_loop c.plan.nodes.val (fun (iter1, self1) => Program.outside_loop0.body iter1 self1)
    (fun t => need c (∀ x ∈ t, ∃ r a, x.op = .Drawn r a ∨ x.op = .Second r a)) id c.plan.nodes.len (by simp)
    (fun i it it' hi e => ?_) fun it it' s e => ?_
  · rwa [need_true _ (by simp)] at this
  · simp only [Program.outside_loop0.body, e, bind_tc_ok, unc, need_plan, idx _ _ hi, List.forall_mem_append, List.forall_mem_singleton]
    generalize (c.plan.nodes.val[i.val]!).op = op
    cases op <;> simp only [need_eq, bind_tc_ok, need_need] <;> congr 3 <;> exact need_congr _ (by simp)
  · simp only [Program.outside_loop0.body, e, bind_tc_ok]; rfl
/-- All regions read the stream release. -/
def released (l : List Region) : List Region := l.map fun G => { G with stream := .Release }
theorem release_eq (v : alloc.vec.Vec Region) (hv : v.val.length < 2 ^ 32) :
    Program.outside_loop1 ⟨0#usize, v.len⟩ v = ok (vec (released v.val)) := by
  unfold Program.outside_loop1
  have := Forms.take_loop v.val (fun (iter1, v1) => Program.outside_loop1.body iter1 v1)
    (fun t => vec (released t ++ v.val.drop t.length)) id v.len (by simp) (fun i it it' hi e => ?_) fun it it' s e => ?_
  · simpa [released] using this
  · have lt : (v.val.take i.val).length = i.val := by rw [List.length_take]; omega
    have lr : (released (v.val.take i.val)).length = i.val := by rw [released, List.length_map, lt]
    have e0 : (vec (released (v.val.take i.val) ++ v.val.drop i.val)).val = _ := vec_val (by simp [lr]; omega)
    simp only [Program.outside_loop1.body, e, bind_tc_ok, unc, lt]
    rw [idxMut _ _ (by rw [e0]; simp [lr]; omega), bind_tc_ok, e0]
    simp only [unc, List.length_append, lt, List.length_singleton]
    rw [List.drop_eq_getElem_cons hi, getElem!_pos v.val _ hi]
    have (x : Region) (l : List Region) : (released (v.val.take i.val) ++ x :: l)[i.val]! = x := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right lr.le]; simp [lr]
    rw [this, List.set_append_right _ _ lr.le, lr, Nat.sub_self, List.set_cons_zero]
    simp only [released, List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]
  · simp only [Program.outside_loop1.body, e, bind_tc_ok]; rfl
theorem Sound.released (h : Sound c n) : Sound { c with plan.regions := vec (released c.plan.regions.val) } n := by
  have e : (vec (Code.released c.plan.regions.val)).val = _ := vec_val (by have := (Sound.lens h).2.2.2.2.1; simp [Code.released]; omega)
  refine h.withRegions _ (by rw [e]; simp [Code.released])
    (by rw [e, Code.released, List.map_map]; exact h.sums.2.1) fun r hr => ?_
  have hr' : r < c.plan.regions.val.length := by rw [e] at hr; simpa [Code.released] using hr
  have := h.regions r hr'
  rw [← region_eq hr'] at this
  rw [e, getElem!_pos _ r (e ▸ hr)]
  simpa [Code.released] using this
/-- The steps after the first rule. -/
theorem outside_tail (W : Words64) (h : Sound c n) (p : Prop) (hp : p → c.plan.ties.val = []) :
    (do let b3 ← alloc.vec.Vec.is_empty Global (need c p).plan.numbers
        let b4 ← alloc.vec.Vec.is_empty Global (need c p).plan.factors
        let b5 ← alloc.vec.Vec.is_empty Global (need c p).plan.publics
        let self1 ← Program.need (need c p) ((b3 && b4) && b5)
        let self2 ← Program.need self1 (¬ self1.plan.run)
        let self3 ← Program.unmixed self2
        let self3 ← covering.Program.fit_covering self3
        let self4 ← Program.outside_loop0 ⟨0#usize, self3.plan.nodes.len⟩ self3
        let v ← Program.outside_loop1 ⟨0#usize, self4.plan.regions.len⟩ self4.plan.regions
        let self5 ← Program.place_regions { self4 with plan := { self4.plan with regions := v } }
        if self5.refused then ok (core.result.Result.Err Abort.Order) else ok (core.result.Result.Ok self5.plan)) =
      ok (if (Spread.fitCovering c).refused = false ∧ p ∧ (c.plan.numbers.val = [] ∧ c.plan.factors.val = [] ∧ c.plan.publics.val = []) ∧
          ∀ x ∈ c.plan.nodes.val, ∃ r a, x.op = .Drawn r a ∨ x.op = .Second r a
        then .Ok { c.plan with regions := vec (placed (released c.plan.regions.val)) } else .Err .Order) := by
  have l5 := (Sound.lens h).2.2.2.2.1
  have e : (vec (released c.plan.regions.val)).val = _ := vec_val (by simp [released]; omega)
  simp only [Forms.empty_eq, need_eq, bind_tc_ok, need_need, unmixed_eq (h.need _), fitCovering_eq, Spread.fitCovering, drawnOnly_eq, need_plan,
    release_eq _ (show c.plan.regions.val.length < 2 ^ 32 by omega)]
  refine (Forms.bind_eq (placeRegions_eq W (Sound.released (h.need _))) rfl).trans ?_
  simp only [need_plan, e]
  have q (t : p) : (∀ x ∈ c.plan.nodes.val, ∃ r a, x.op = .Drawn r a ∨ x.op = .Second r a) →
      (∀ x ∈ c.plan.nodes.val, PlainRing x.ring) ∨ Early c.plan := fun a => .inr ⟨fun x hx o => (by
    obtain ⟨_, _, b | b⟩ := a x hx <;> rw [o] at b <;> cases b), by simp [hp t]⟩
  have hr := h.modes.2.2.1
  split <;> rename_i a
  · refine congrArg ok (if_neg fun b => ?_).symm
    have b1 := (Build.need_refused ..).1 b.1
    rw [(Build.need_refused ..).2 ⟨b1.1, ⟨⟨⟨b.2.1, by simp [b.2.2.1]⟩, by simp [hr]⟩, q b.2.1 b.2.2.2⟩, b1.2, b.2.2.2⟩] at a
    cases a
  · obtain ⟨x, ⟨⟨⟨y1, y2⟩, -⟩, -⟩, y3, y4⟩ := (Build.need_refused ..).1 (Bool.eq_false_iff.2 a)
    refine congrArg ok (Eq.symm (if_pos ?_))
    exact ⟨(Build.need_refused ..).2 ⟨x, y3⟩, y1, by simpa [and_assoc] using y2, y4⟩
theorem outside_of (W : Words64) (h : Sound c n) : Program.outside c = ok ((Spread.outside c).elim (.Err .Order) .Ok) := by
  have e : ∀ p : Prop, (p ↔ c.plan.steps.val = [] ∧ c.plan.lines.val = [] ∧ c.plan.ties.val = []) →
      (if (Spread.fitCovering c).refused = false ∧ p ∧ (c.plan.numbers.val = [] ∧ c.plan.factors.val = [] ∧ c.plan.publics.val = []) ∧
          ∀ x ∈ c.plan.nodes.val, ∃ r a, x.op = .Drawn r a ∨ x.op = .Second r a
        then .Ok { c.plan with regions := vec (placed (released c.plan.regions.val)) } else .Err .Order) =
      (Spread.outside c).elim (core.result.Result.Err Abort.Order) .Ok := fun p hp => by
    unfold Spread.outside outside
    simp only [hp, and_assoc, show (Spread.fitCovering c).plan = c.plan from rfl]
    split <;> rfl
  unfold Program.outside
  rw [Forms.empty_eq, bind_tc_ok, Forms.empty_eq c.plan.lines, Forms.empty_eq c.plan.ties]
  simp only [bind_tc_ok, decide_eq_true_eq]
  split_ifs <;> rw [need_eq, bind_tc_ok] <;> exact (outside_tail W h _ (by simp)).trans (congrArg ok (e _ (by simp [*])))
theorem outside_eq (W : Words64) (h : Built c n) : Program.outside c = ok ((outside c).elim (.Err .Order) .Ok) := by
  rw [outside_of W h.sound, Spread.outside, Spread.fitCovering, need_true _ fun x => nomatch (even_of h).covered.symm.trans x]

end Refine.SeedEngine.Batch.Build.Code
