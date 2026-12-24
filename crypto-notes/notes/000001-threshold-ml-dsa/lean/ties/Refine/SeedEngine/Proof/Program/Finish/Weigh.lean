import Refine.SeedEngine.Proof.Program.Finish.Small
/-! # The tests at the start of finish, and the round of the weights -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
variable {c : Program} {n : ℕ}

theorem first_eq (h : Sound c n) :
    Program.finish_loop0 ⟨0#usize, 2#usize⟩ c = ok (need c (c.plan.ties.val = [] ↔ c.plan.numbers.val = [])) := by
  have all (k : ℕ) : core.num.U32.MAX.val.testBit (k % 32) := by
    rw [show core.num.U32.MAX.val = 2 ^ 32 - 1 by simp [U32.rMax], Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (Nat.mod_lt _ (by norm_num))
  unfold Program.finish_loop0
  refine range_eq _ (fun k => need c (0 < k → (c.plan.ties.val = [] ↔ c.plan.numbers.val = []))) _ _ _ _ (by simp)
    (need_true _ (by simp)).symm ?_ ?_
  · intro i it it' _ hi e
    have hi : i.val < 2 := hi
    simp only [Program.finish_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    rcases (show i = 0#usize ∨ i = 1#usize by simp only [UScalar.eq_equiv]; simp; omega) with rfl | rfl
    · simp only [moduli0, bind_tc_ok, linked_eq h, deals_eq h, uncurry_apply_pair, need_eq, need_need, check0, need_plan, all]
      refine congrArg (fun x => ok (ControlFlow.cont (it', x))) (need_congr _ ?_)
      simp [List.eq_nil_iff_forall_not_mem]; grind
    · simp only [moduli1, bind_tc_ok, linked_eq h, deals_eq h, uncurry_apply_pair, need_eq, need_need, check1, need_plan]
      refine congrArg (fun x => ok (ControlFlow.cont (it', x))) (need_congr _ ?_)
      simp
  · intro it it' e
    simp only [Program.finish_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact congrArg (fun x => ok (ControlFlow.done x)) (need_congr _ (by simp))
theorem steps_eq (h : Sound c n) : Program.finish_loop1 ⟨0#usize, c.plan.steps.len⟩ c.plan.steps 1#usize =
    ok (word (max 1 (most ((c.plan.steps.val.filter fun s => ∀ v, s.kind ≠ .Loose v).map (·.round.val))))) := by
  have hn := h.small
  unfold Program.finish_loop1
  refine range_eq _ (fun k => word (max 1 (most (((c.plan.steps.val.take k).filter fun s => ∀ v, s.kind ≠ .Loose v).map (·.round.val)))))
    _ _ _ _ (by simp) (word_eq (by simp)) ?_ ?_
  · intro i it it' _ hi e
    have hi : i.val < c.plan.steps.val.length := by simpa using hi
    have hb : most (((c.plan.steps.val.take i.val).filter fun s => ∀ v, s.kind ≠ .Loose v).map (·.round.val)) ≤ n := most_le fun y hy => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hy
      exact (h.steps s (List.mem_of_mem_take (List.mem_filter.1 hs).1)).1
    have wv := word_val ((max_le (show 1 ≤ n + 1 by omega) (hb.trans (Nat.le_succ n))).trans_lt (show n + 1 < 2 ^ 32 by omega))
    simp only [Program.finish_loop1.body, e, bind_tc_ok, uncurry_apply_pair, idx _ _ hi, larger_eq, wv,
      List.take_succ_eq_append_getElem hi, List.filter_append, List.map_append, most_append, getElem!_pos c.plan.steps.val i.val hi,
      List.filter_singleton]
    have lo (a : Usize) : decide (∀ v, Kind.Loose a ≠ .Loose v) = false := decide_eq_false fun x => x a rfl
    cases c.plan.steps.val[i.val].kind <;> (try simp only [lo]) <;> simp [most, max_assoc]
  · intro it it' e
    simp [Program.finish_loop1.body, e]
/-- The rules on the form of a line, in its slot. -/
def InShape (c : Program) (L : Line) : Prop :=
  Shaped { c with slot := L.slot.getD 0#usize } L.form ∧ Starred { c with slot := L.slot.getD 0#usize } L.form
theorem lines_eq (W : Words64) (h : Sound c n) (hs : Short c) (w : ℕ) (hw : w < 2 ^ 32) : ∃ s, Program.finish_loop2 ⟨0#usize, c.plan.lines.len⟩ c (word w) =
    ok (need { c with slot := s } (∀ L ∈ c.plan.lines.val, InShape c L),
      word (max w (most (c.plan.lines.val.map fun L => readyOf c L.form)))) := by
  have hn := h.small
  let slot (k : ℕ) : Usize := if k = 0 then c.slot else (c.plan.lines.val[k - 1]!).slot.getD 0#usize
  refine ⟨slot c.plan.lines.val.length, ?_⟩
  unfold Program.finish_loop2
  refine range_eq _ (fun k => (need { c with slot := slot k } (∀ L ∈ c.plan.lines.val.take k, InShape c L),
    word (max w (most ((c.plan.lines.val.take k).map fun L => readyOf c L.form))))) _ _ _ _ (by simp)
    (Prod.ext (need_true _ (by simp)).symm (by simp)) ?_ ?_
  · intro i it it' _ hi e
    have hi : i.val < c.plan.lines.val.length := by simpa using hi
    have hm := List.getElem_mem hi
    obtain ⟨-, hd, -, h2, h3, h4⟩ := h.lines _ hm
    set L := c.plan.lines.val[i.val] with hL
    have lt : (L.slot.getD 0#usize).val < c.plan.terms.slots.val := by
      cases e : L.slot with
      | none => have := h.slot; simp; omega
      | some s => exact h4 s e
    have hb : most ((c.plan.lines.val.take i.val).map fun L => readyOf c L.form) ≤ n := most_le fun y hy => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hy
      exact h.readyOf_le (h.lines s (List.mem_of_mem_take hs)).2.2.2.2.1
    have hr := h.readyOf_le h3
    have sh := shape_eq W ((h.turnTo lt).need (∀ L ∈ c.plan.lines.val.take i.val, InShape c L))
      (f := L.form) ⟨h2, h3, hs _ hm⟩
    have un : core.option.Option.unwrap_or L.slot 0#usize = L.slot.getD 0#usize := by cases L.slot <;> rfl
    simp only [Program.finish_loop2.body, e, bind_tc_ok, uncurry_apply_pair, need_plan, idx _ _ hi, getElem!_pos c.plan.lines.val i.val hi, ← hL, formClone_eq, lift,
      un, hd, core.option.Option.is_none, Option.isNone_none, if_true]
    erw [sh]
    simp only [bind_tc_ok, uncurry_apply_pair, larger_eq, need_need]
    refine congrArg (fun x => ok (ControlFlow.cont (it', x))) (Prod.ext ?_ ?_)
    · have : slot (i.val + 1) = L.slot.getD 0#usize := by simp [slot, hL, hi]
      dsimp only
      rw [this, List.take_succ_eq_append_getElem hi]
      refine need_congr _ ?_
      simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]; rfl
    · dsimp only
      rw [word_val (by omega), List.take_succ_eq_append_getElem hi, List.map_append, most_append]
      erw [word_val (show readyOf c L.form < 2 ^ 32 by omega)]
      simp [most, max_assoc, hL]
  · intro it it' e
    simp [Program.finish_loop2.body, e]
theorem wide_eq (c : Program) : Program.finish_loop3 ⟨0#usize, c.plan.lines.len⟩ c.plan.lines 17#usize =
    ok (if ∃ L ∈ c.plan.lines.val, ∃ n, L.ring = .Z n ∧ 17 < n.val then 41#usize else 17#usize) := by
  unfold Program.finish_loop3
  refine range_eq _ (fun k => if ∃ L ∈ c.plan.lines.val.take k, ∃ n, L.ring = .Z n ∧ 17 < n.val then 41#usize else 17#usize) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro i it it' _ hi e
    have hi : i.val < c.plan.lines.val.length := by simpa using hi
    simp only [Program.finish_loop3.body, e, bind_tc_ok, uncurry_apply_pair, idx _ _ hi, exists_take hi]
    cases (c.plan.lines.val[i.val]!).ring
    case Z k =>
      by_cases q : 17 < k.val
      · simp only [if_pos (show k > 17#usize by scalar_tac)]; simp [q]
      · simp only [if_neg (show ¬ k > 17#usize by scalar_tac)]; simp [q]
    all_goals simp
  · intro it it' e
    simp [Program.finish_loop3.body, e]
theorem fitRing_eq (c : Program) (b : Usize) :
    Program.fit_ring c b = ok (need c (∀ L ∈ c.plan.lines.val, ∀ n, L.ring = .Z n → n.val ≤ b.val)) := by
  unfold Program.fit_ring Program.fit_ring_loop
  refine range_eq _ (fun k => need c (∀ L ∈ c.plan.lines.val.take k, ∀ n, L.ring = .Z n → n.val ≤ b.val)) _ _ _ _ (by simp)
    (need_true _ (by simp)).symm ?_ ?_
  · intro i it it' _ hi e
    have hi : i.val < c.plan.lines.val.length := by simpa using hi
    simp only [Program.fit_ring_loop.body, e, bind_tc_ok, uncurry_apply_pair, need_plan, idx _ _ hi, List.take_succ_eq_append_getElem hi,
      List.forall_mem_append, List.forall_mem_singleton, ← getElem!_pos c.plan.lines.val i.val hi]
    cases (c.plan.lines.val[i.val]!).ring <;> simp only [bind_tc_ok, need_eq, need_need] <;>
      exact congrArg (fun x => ok (ControlFlow.cont (it', x))) (need_congr _ (by simp))
  · intro it it' e
    simp [Program.fit_ring_loop.body, e]
theorem fitRounds_eq (c : Program) : Program.fit_rounds c = ok (need c (∀ s ∈ c.plan.steps.val, s.round.val < 65535)) := by
  unfold Program.fit_rounds Program.fit_rounds_loop
  refine range_eq _ (fun k => need c (∀ s ∈ c.plan.steps.val.take k, s.round.val < 65535)) _ _ _ _ (by simp)
    (need_true _ (by simp)).symm ?_ ?_
  · intro i it it' _ hi e
    have hi : i.val < c.plan.steps.val.length := by simpa using hi
    simp only [Program.fit_rounds_loop.body, e, bind_tc_ok, uncurry_apply_pair, need_plan, idx _ _ hi, List.take_succ_eq_append_getElem hi,
      List.forall_mem_append, List.forall_mem_singleton, need_eq, need_need]
    exact congrArg (fun x => ok (ControlFlow.cont (it', x))) (need_congr _ (by simp [UScalar.lt_equiv, hi]))
  · intro it it' e
    simp [Program.fit_rounds_loop.body, e]
/-- The lines of the ten rings add up to all lines, if none lies in the three rings that serve checks alone. -/
theorem lines_count (h : Sound c n) (hi : ∀ L ∈ c.plan.lines.val, ¬ Inner L.ring) (b : Usize) :
    (linesIn c.plan .Bit).length + (linesIn c.plan .K).length + ((linesIn c.plan .Residue).length + (linesIn c.plan .F).length) +
      ((linesIn c.plan (.Z b)).length + (linesIn c.plan (.L b)).length) + ((linesIn c.plan .P).length + (linesIn c.plan .Six).length) +
      ((linesIn c.plan .Large).length + (linesIn c.plan .Large6).length) =
      c.plan.lines.val.length := by
  unfold linesIn
  generalize hk : c.plan.lines.val.length = k
  replace hk := hk.ge
  induction k with
  | zero => rfl
  | succ k ih =>
    have := ih (by omega)
    have m := mem_at (show k < _ from hk)
    have pr : RingOk (line c.plan k).ring := (h.lines _ m).1
    have ni : ¬ Inner (line c.plan k).ring := hi _ m
    simp only [List.range_succ, List.filter_append, List.length_append, List.filter_singleton]
    rcases pr with (r | r | r | r) | ⟨_, r | r, -⟩ | r | r | r | r <;> simp [r, Binary, Inner] at ni this ⊢ <;> omega

end Refine.SeedEngine.Batch.Build.Code
