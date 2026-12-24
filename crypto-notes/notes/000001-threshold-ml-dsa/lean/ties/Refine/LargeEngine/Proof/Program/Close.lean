import Refine.LargeEngine.Proof.Program.Finish
/-! # finish gives a plan with all rules -/
noncomputable section
namespace Refine.LargeEngine.Build
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program
variable {c d : Program} {ρ : Ring}

/-- The state after the tests of the rings l. -/
structure Closing (P : Plan) (d : Program) (l : List Ring) : Prop where
  shaped : Shaped d.plan
  grows : Grows P d.plan
  same : d.plan.steps = P.steps ∧ d.plan.last = P.last ∧ d.plan.groups = P.groups ∧ d.plan.values = P.values
  mass : mass d.plan ≤ mass P + 2 ^ 15 * l.length
  new : ∀ n ∈ d.plan.nodes.val, n ∈ P.nodes.val ∨ n.ring ∈ l ∧ ∃ x ∈ P.nodes.val, x.ring = n.ring
  tests : ∀ T ∈ d.plan.tests.val, TestOk d.plan T
  rings : d.plan.tests.val.map (·.ring) = l.filter fun ρ => ∃ n ∈ P.nodes.val, n.ring = ρ
  supply : supplyOf d.plan = P.nodes.val.length
theorem Closing.start (s : Shaped c.plan) (h : c.plan.tests.val = []) : Closing c.plan c [] :=
  ⟨s, .refl _, ⟨rfl, rfl, rfl, rfl⟩, by simp, fun _ h => Or.inl h, by simp [h], by simp [h], supply_none h⟩
/-- The check draws no root, so what stood open stays open. -/
theorem Closing.opens {P l} (h : Closing P d l) (s : Shaped P) {w} : Open P w → Open d.plan w :=
  h.grows.opens (fun ⟨x, e⟩ => by
    by_cases c : P.nodes.val.length < d.plan.nodes.val.length
    · have k := (h.shaped.nodes _ c).2.2.2
      rw [e] at k
      have := out_lt s (s := stepAt d.plan x.val) (by rw [stepAt_lt k.1, ← h.same.1]; exact List.getElem_mem _)
      rw [k.2.1] at this; omega
    · rw [nodeAt_ge (not_lt.1 c)] at e; cases e) h.supply.ge
theorem Closing.used {P l} (h : Closing P d l) (ρ : Ring) : (∃ x ∈ d.plan.nodes.val, x.ring = ρ) ↔ ∃ x ∈ P.nodes.val, x.ring = ρ :=
  ⟨fun ⟨x, a, b⟩ => (h.new x a).elim (fun k => ⟨x, k, b⟩) fun k => b ▸ k.2, fun ⟨x, a, b⟩ => ⟨x, h.grows.nodes.subset a, b⟩⟩
theorem Closing.few {P l} (h : Closing P d l) : d.plan.tests.val.length ≤ l.length := by
  rw [← List.length_map (·.ring), h.rings]; exact List.length_filter_le ..
theorem same_tests (P : Plan) (v) : Grows P { P with tests := v } := ⟨rfl, List.prefix_rfl, List.prefix_rfl, le_rfl, (Grows.refl P).pools⟩
theorem tested_skip (h : ¬ ∃ x ∈ d.plan.nodes.val, x.ring = ρ) : (tested ρ d).2 = d := by
  simp only [tested, bind_run, plan_run]; erw [if_pos h]; rfl

variable [W : Fact Words64]
theorem Closing.step {P l e} (h : Closing P d l) (hl : l.length < 8) (hρ : ρ ∉ l) (hu : ∃ x ∈ d.plan.nodes.val, x.ring = ρ) (t : Tested ρ d e) :
    Closing P e (l ++ [ρ]) := by
  obtain ⟨T, f, a, e1, rfl, ok, st⟩ := t.test
  have := h.few
  have v := snoc_val (v := f.plan.tests) T (by rw [a.same.2.2.2.2]; omega)
  have g := same_tests f.plan (snoc f.plan.tests T)
  have u := (h.used _).1 hu
  have mem {S : Test} (hS : S ∈ d.plan.tests.val) : S.ring ∈ l := (List.mem_filter.1 (h.rings ▸ List.mem_map_of_mem hS)).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [e1]
  · exact shaped_of a.shaped g rfl ⟨(pooled_of a.shaped).apart, (pooled_of a.shaped).each, (pooled_of a.shaped).beyond⟩
      (fun i a b => absurd b (not_lt.2 a)) fun i a b => absurd b (not_lt.2 a)
  · exact h.grows.trans (a.grows.trans g)
  · exact ⟨a.same.1.trans h.same.1, a.same.2.1.trans h.same.2.1, a.same.2.2.1.trans h.same.2.2.1, a.same.2.2.2.1.trans h.same.2.2.2⟩
  · have := a.mass; have := h.mass
    rw [List.length_append, List.length_singleton]
    have z : Refine.LargeEngine.mass { f.plan with tests := snoc f.plan.tests T } = Refine.LargeEngine.mass f.plan := rfl
    omega
  · intro n hn
    rcases a.new n hn with k | k
    · exact (h.new n k).imp id fun k => ⟨by simp [k.1], k.2⟩
    · exact Or.inr ⟨by simp [k], k ▸ u⟩
  · intro S hS
    rw [v, List.mem_append, List.mem_singleton, a.same.2.2.2.2] at hS
    refine testOk_more a.shaped g rfl (fun _ n hn => Or.inl hn) ?_
    rcases hS with hS | rfl
    · exact testOk_more h.shaped a.grows a.same.1 (fun w n hn => (a.new n hn).imp id fun k e => hρ (by rw [← k, e, ← w]; exact mem hS)) (h.tests S hS)
    · exact ok
  · rw [v, List.map_append, a.same.2.2.2.2, h.rings, List.filter_append]
    simp [u]
  · rw [← h.supply, supplyOf, supplyOf, v, a.same.2.2.2.2]
    cases d.plan.tests.val <;> simp [st]
omit W in
theorem Closing.skip {P l} (h : Closing P d l) (hu : ¬ ∃ x ∈ d.plan.nodes.val, x.ring = ρ) : Closing P d (l ++ [ρ]) :=
  ⟨h.shaped, h.grows, h.same, h.mass.trans (by simp), fun n hn => (h.new n hn).imp id fun k => ⟨by simp [k.1], k.2⟩, h.tests, by
    rw [h.rings, List.filter_append, List.filter_cons_of_neg (by simpa using fun x a b => hu ((h.used _).2 ⟨x, a, b⟩))]; simp, h.supply⟩
theorem huge_closing {P l} (h : Closing P d l) (hm : mass P < 2 ^ 34) (hl : l.length < 5) (hρ : .Huge ∉ l) : Closing P (tested .Huge d).2 (l ++ [.Huge]) := by
  have := h.mass; have := h.few
  by_cases hu : ∃ x ∈ d.plan.nodes.val, x.ring = .Huge
  · exact h.step (by omega) hρ hu (masks_eq (by omega) h.shaped (by omega) hu (Or.inl rfl)).2
  · rw [tested_skip hu]; exact h.skip hu
/-- One ring of the four. -/
theorem test_eq {P l} (h : Closing P d l) (hm : mass P < 2 ^ 34) (hl : l.length < 5) (hρ : ρ ∉ l) (hH : ρ ≠ .Huge) :
    (do let b ← Program.uses d ρ; if b then Program.test d ρ else ok d) = ok (tested ρ d).2 ∧ Closing P (tested ρ d).2 (l ++ [ρ]) := by
  have := h.mass; have := h.few
  rw [uses_eq, bind_tc_ok]
  by_cases hu : ∃ x ∈ d.plan.nodes.val, x.ring = ρ
  · rw [if_pos (decide_eq_true hu)]
    unfold Program.test
    rw [ringEq, bind_tc_ok, masks_only_eq h.shaped, bind_tc_ok]
    by_cases w : ρ = .Wide ∧ MasksOnly d.plan
    · obtain ⟨⟨x, v, e1, e2, e3⟩, t⟩ := masks_eq (by omega) h.shaped (by omega) hu (Or.inr w)
      refine ⟨?_, h.step (by omega) hρ hu t⟩
      rw [if_pos (decide_eq_true w.1), if_pos (decide_eq_true w.2), e1, bind_tc_ok, unc, e2, bind_tc_ok, e3]
    · obtain ⟨e, t⟩ := rows_eq (by omega) h.shaped (by omega) hu hH w
      refine ⟨?_, h.step (by omega) hρ hu t⟩
      split_ifs <;> simp_all
  · rw [if_neg (by simpa using hu), tested_skip hu]
    exact ⟨rfl, h.skip hu⟩
omit W in
theorem forM_snoc (l : List Ring) (ρ : Ring) (c : Program) : ((l ++ [ρ]).forM tested c).2 = (tested ρ (l.forM tested c).2).2 := by
  induction l generalizing c with
  | nil => rfl
  | cons x l ih => exact ih _
theorem finish_loop_eq {P} (h : Closing P c []) (hm : mass P < 2 ^ 34) :
    Program.finish_loop ⟨0#usize, (Array.to_slice base.RINGS).len⟩ c ⦃ d => d = ([Ring.Bit, .Small, .Wide, .Q].forM tested c).2 ∧
      Closing P d [.Bit, .Small, .Wide, .Q] ⦄ := by
  have hl : (Array.to_slice base.RINGS).len.val = 4 := by simp
  refine index_loop _ (fun i d => d = (([Ring.Bit, .Small, .Wide, .Q].take i).forM tested c).2 ∧ Closing P d ([.Bit, .Small, .Wide, .Q].take i))
    _ _ _ _ (by simp) ⟨rfl, h⟩ ?_ ?_
  · rintro i it it' d hi e ⟨hd, k⟩
    rw [hl] at hi
    have hi' : i.val < [Ring.Bit, .Small, .Wide, .Q].length := hi
    have ix : Array.index_usize base.RINGS i = ok [Ring.Bit, .Small, .Wide, .Q][i.val] := by
      refine eq_ok ?_
      step as ⟨x, hx⟩
      simp only [hx, Calls.RINGS_val]
    obtain ⟨a, b⟩ := test_eq (ρ := [Ring.Bit, .Small, .Wide, .Q][i.val]) k hm (by simp)
      (by generalize i.val = j at *; interval_cases j <;> simp) (by generalize i.val = j at *; interval_cases j <;> simp)
    simp only [Program.finish_loop.body, step_next e, bind_tc_ok, unc, ix]
    rw [take_snoc _ hi', forM_snoc, ← hd]
    rw [uses_eq, bind_tc_ok] at a ⊢
    split at a <;> rename_i u
    · rw [if_pos u, a, bind_tc_ok, spec_ok]; exact ⟨_, rfl, rfl, b⟩
    · rw [if_neg u, spec_ok]; rw [Result.ok.injEq] at a; exact ⟨_, rfl, a, a ▸ b⟩
  · rintro it it' d e ⟨hd, k⟩
    rw [hl] at hd k
    simp only [Program.finish_loop.body, step_next e, bind_tc_ok, unc, spec_ok]
    exact ⟨_, rfl, hd, k⟩

omit W in
theorem closes : Closes := fun W => by
  haveI : Fact Words64 := ⟨W⟩
  refine ⟨fun c h => by unfold Program.finish; rw [if_pos h], fun c n hb => ?_⟩
  obtain ⟨m1, m2, hs, sh⟩ := built_facts hb
  unfold Program.finish finish
  by_cases r : c.refused = true
  · simp [r]
  rw [if_neg r, empty_eq, bind_tc_ok]
  by_cases e : c.plan.steps.val = []
  · simp [e]
  have r' : c.refused = false := by simpa using r
  rw [if_neg (by simpa using e), if_pos ⟨r', e⟩]
  obtain ⟨d, e1, hd, k⟩ := spec_imp_exists (finish_loop_eq (.start (sh r') hs.tests) (by omega))
  have e5 : ([Ring.Bit, .Small, .Wide, .Q, .Huge].forM tested c).2 = (tested .Huge d).2 := by rw [hd, ← forM_snoc]; rfl
  have km := k.mass; have kf := k.few
  simp only [List.length_cons, List.length_nil] at km kf
  simp only [Std.lift, bind_tc_ok, e1, uses_eq, e5, Option.elim_some, Option.mem_def, Option.some.injEq, forall_eq']
  have z : Closing c.plan (tested .Huge d).2 [.Bit, .Small, .Wide, .Q, .Huge] := huge_closing k (by omega) (by simp) (by simp)
  refine ⟨?_, ⟨z.shaped, by have := z.mass; simp only [List.length_cons, List.length_nil] at this; omega, z.same.1 ▸ e, z.tests, by
    rw [z.rings]; exact List.filter_congr fun ρ _ => by simp only [z.used]⟩,
    ⟨z.grows.terms, z.grows.nodes, z.grows.steps, fun _ => z.opens (sh r')⟩, z.same⟩
  by_cases hu : ∃ x ∈ d.plan.nodes.val, x.ring = .Huge
  · obtain ⟨⟨x, v, a1, a2, a3⟩, -⟩ := masks_eq (by omega) k.shaped (by omega) hu (Or.inl rfl)
    rw [if_pos (decide_eq_true hu), a1, bind_tc_ok, unc, a2, bind_tc_ok, a3]
  · rw [if_neg (by simpa using hu), tested_skip hu]

end Refine.LargeEngine.Build
