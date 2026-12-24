import Refine.SeedEngine.Proof.Program.Shape.Send
/-! # keep -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
variable {c : Program} {n : ℕ}
theorem masked_covered (s y k) : (masked s y k c).2.plan.covered = c.plan.covered := by rw [Build.masked_eq]; rfl
theorem masked_hides (s y k) : (masked s y k c).2.hides = c.hides := by rw [Build.masked_eq]; rfl
theorem masked_wide' (s y k) : (masked s y k c).2.wide = c.wide := by rw [Build.masked_eq]; rfl
theorem keep_eq (W : Words64) {f U t} (h : Can c (.keep f U t)) : Program.keep c f U t = ok (keep f U t c) := by
  obtain ⟨n, hb, hx, hc⟩ := h
  simp only [Call.cost, Nat.add_assoc] at hc
  obtain ⟨hf, hc⟩ := cost_lies hx hc
  have h := hb
  have l1 : c.plan.steps.val.length + 1 < 2 ^ 32 := by have := h.steps_le; omega
  have l3 : c.plan.lines.val.length + 1 < 2 ^ 32 := by have := h.lines_le; omega
  have hr := (hf.headFacts h).1
  have s1 : c.plan.terms.slots.val < 32 := by have := h.terms; unfold Valid at this; omega
  have s2 := (h.slotOf_lt (head c f).ring).trans s1
  unfold Program.keep Program.keep_in
  simp only [shape_eq W h hf, bind_tc_ok, unc, Forms.multiplies_eq, fun p => panel_eq (c := need c p) h.terms, need_need, larger_eq,
    Forms.round_eq h hf t (by omega), fun p => step_eq' (c := need c p) l1 h.kind.2, need_plan, Forms.shr_zero _ s1, fun p => slotOf_eq (c := need c p) h.modes.1 hr,
    need_slotOf, Forms.shr_zero _ s2, lift, Forms.whole_eq hr, need_eq, decide_true, Bool.true_or, and_true, bind_assoc, addStep_fst]
  refine Forms.bind_eq (maskedIn_any W (h.need _) _ _ hr _ _ _ _ (by omega)) ?_
  refine Forms.bind_eq (send_masked (h.need _) (f := f) hf _ hr rfl rfl) ?_
  have e1 (x : Wire) : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Wire) (vec [x]) 0#usize = ok x := by
    rw [idx _ _ (by rw [vec_val (by simp)]; simp), vec_val (by simp)]; rfl
  have e3 (p : Prop) : head (need c p) f = head c f := rfl
  have e4 (p q : Prop) : Panel (need c p) U q = Panel c U q := rfl
  have e2 (p : Prop) (s : Step) : outOf (need c p) s .All = word (c.plan.nodes.val.length + 1) :=
    word_eq (outOf_val (need c p) s .All (by have := h.lengths.1; have := h.small; simp only [need_plan]; omega))
  simp only [unc, e1, plain_eq, bind_tc_ok, need_plan, masked_lines, push_eq _ _ l3, Forms.kept_rule, e2]
  refine congrArg ok (Prod.ext ?_ (ext'' (Forms.plan_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?cv ?fm ?sl) ?_ ?_ ?_ ?_ ?_ ?_ ?wd ?hd))
  case cv => simp only [keep, addLine, need, masked_covered]
  case fm => simp only [keep, addLine, need, masked_firm]
  case sl => simp only [keep, addLine, need, masked_seals]
  case hd => simp only [keep, addLine, need, masked_hides]
  case wd => simp only [keep, addLine, need, masked_wide']
  iterate 24 focus
    simp only [keep, masked_fst, e2, sends, bare, sent', lineOf, e3, Forms.drawnNode_need, Forms.grown_need, need_plan, need_slotOf, need_slot, need_follows, need_packs, need_name,
      need_growth, addLine_terms, masked_terms, addLine_parties, masked_parties, addLine_nodes, masked_nodes, addLine_steps, masked_steps,
      addLine_publics, masked_publics, addLine_lines, masked_lines, addLine_regions, masked_regions, addLine_ties, masked_ties,
      addLine_numbers, masked_numbers, addLine_factors, masked_factors, addLine_factors_ready, masked_factors_ready, addLine_own_wires,
      masked_own_wires, addLine_link, masked_link, addLine_weighed, masked_weighed, addLine_folds, masked_folds, addLine_run, masked_run,
      addLine_checks, masked_checks, addLine_rounds, masked_rounds, addLine_slot, masked_slot, addLine_follows, masked_follows,
      addLine_packs, masked_packs, addLine_name, masked_name, addLine_growth, masked_growth]
  simp only [keep, addLine_refused, Build.need_refused, masked_refused, Sendable, sends, bare, sent', e3, e4, need_plan, need_slotOf,
    decide_eq_true_eq, Admits]
  tauto

end Refine.SeedEngine.Batch.Build.Code
