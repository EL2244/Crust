import Refine.SeedEngine.Proof.Full.First
/-! # The shape of a dot -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Build (word set ruled vec snoc Makes card Within most need wire IsBits one addNode addShown bare addStep addLine knows Admits told head
  readyOf Panel countOf upto)
open Build.Code (eq_ok of_eq unc idx sidx idxMut push_eq len_eq slen_eq new_eq add_eq add_wide mul_wide sub_eq larger_eq last_eq ext' ext''
  need_need need_congr need_true need_eq nodeAt count_at ready_at readyPublic_at shown_eq' bits_eq knows_eq panel_eq plain_eq
  idxMut_last idx_last ceil_eq)
variable {c : Program} {n : ℕ}
open Build (word_val vec_val snoc_val vec_eq word_eq word_of_val most_le getElem!_snoc getElem!_prefix)
open Build.Code (wiresOf pairs Forms.bind_eq Forms.take_loop Forms.take_mem Forms.empty_eq Forms.toVec_eq Forms.most_snoc Forms.ruled_eq
  Forms.wires_map Forms.wires_length Forms.all_none Forms.all_some Forms.ringNe_eq Forms.isOpen_eq Forms.formClone_eq Forms.multiplies_eq
  Forms.set_last Forms.kept_rule Forms.plan_ext shape_loop0_eq head_linear head_product mod32 mod32_val shl_eq shr_eq bitAt bit_one_iff
  bit_zero_iff bitAt_zero word_wide)
open Build.Code (count_need ready_need multiple_eq)

theorem mostDot_eq : program.MOST_DOT = ok 1048576#usize := by
  unfold program.MOST_DOT
  refine eq_ok ?_
  step as ⟨x, hx⟩
  · rcases System.Platform.numBits_eq with e | e <;> simp [e]
  refine UScalar.eq_of_val_eq ?_
  rw [hx]
  rcases System.Platform.numBits_eq with e | e <;> simp [Usize.size, Usize.numBits, UScalarTy.numBits, e]
theorem sized_eq (c : Program) (d : Dot) : Dot.sized d (wire c d.left.wire).ring = ok (decide (Sized c d)) := by
  unfold Dot.sized Sized
  simp only [ringEq_eq, mostDot_eq, bind_tc_ok, decide_eq_true_eq]
  split <;> rw [bind_tc_ok] <;> refine congrArg ok (Bool.eq_iff_iff.2 ?_) <;> simp [UScalar.lt_equiv, UScalar.le_equiv] <;> omega
theorem near_eq (v : View) : View.near v = ok (decide (∀ x ∈ [v.start, v.row, v.step], |x.val| ≤ 2 ^ 20)) := by
  unfold View.near
  simp only [mostDot_eq, bind_tc_ok, lift]
  have e : (UScalar.hcast .Isize 1048576#usize).val = 1048576 := by
    obtain ⟨x, e, h⟩ := spec_imp_exists (UScalar.hcast_inBounds_spec .Isize 1048576#usize (by scalar_tac))
    simp only [lift, ok.injEq] at e
    rw [e, h]; rfl
  generalize UScalar.hcast .Isize 1048576#usize = m at e
  obtain ⟨k, e2, hk⟩ : ∃ k : Isize, (-. m : Result Isize) = ok k ∧ k.val = -1048576 := by
    refine spec_imp_exists ?_
    step as ⟨k, hk⟩
    omega
  simp only [e2, bind_tc_ok]
  refine congrArg ok (Bool.eq_iff_iff.2 ?_)
  simp only [Bool.and_eq_true, decide_eq_true_eq, IScalar.le_equiv, e, hk, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    abs_le, and_true]
  constructor <;> intro <;> omega
section
variable [M : Mode]
theorem read_eq (h : Firm c n) (p : Prop) {w : Usize} (hw : w.val < c.plan.nodes.val.length) (ring : Ring) (slot : Usize) (b : Bool) :
    Program.read (need c p) w ring slot b = ok ((wire c w).ready,
      need c (p ∧ (wire c w).ring = ring ∧ (wire c w).slot = slot ∧ (wire c w).sealed = false ∧ b = true ∧ Here c w)) := by
  unfold Program.read
  simp only [Build.need_plan, nodeAt c w hw, bind_tc_ok, ringEq_eq, need_eq, need_need, here_need h _ hw, ready_need _ hw]
  exact congrArg (fun x => ok (_, x)) (need_congr _ (by simp [and_assoc]))
theorem readIf_eq (h : Firm c n) (p : Prop) (a : Option Wire) (hw : ∀ w ∈ a, w.val < c.plan.nodes.val.length) (ring : Ring) (slot count : Usize) :
    Program.read_if (need c p) a ring slot count = ok (word (most (a.toList.map fun w => (wire c w).ready.val)),
      need c (p ∧ ∀ w ∈ a, (wire c w).ring = ring ∧ (wire c w).slot = slot ∧ (wire c w).sealed = false ∧ (wire c w).count = count ∧ Here c w)) := by
  unfold Program.read_if
  cases a with
  | none => exact congrArg ok (Prod.ext (word_eq rfl) (need_congr _ (by simp)))
  | some w =>
    simp only [count_need _ (hw w rfl), bind_tc_ok, read_eq h _ (hw w rfl)]
    exact congrArg ok (Prod.ext (word_eq (by simp [Build.most_cons])) (need_congr _ (by simp)))
theorem dotted_eq (W : Words64) (h : Firm c n) (d : Dot) (a : Option Wire)
    (hw : ∀ w ∈ d.left.wire :: d.right.wire :: a.toList, w.val < c.plan.nodes.val.length) :
    Program.dotted c d a = ok (((wire c d.left.wire).ring, lanes c d, word (dotReady c d a)), need c (Dotted c d a)) := by
  have hl := hw d.left.wire (by simp)
  have hr := hw d.right.wire (by simp)
  have ha : ∀ w ∈ a, w.val < c.plan.nodes.val.length := fun w e => hw w (by simp [show a = some w from e])
  have hs := h.small
  unfold Program.dotted
  simp only [nodeAt c _ hl, bind_tc_ok, sized_eq, ringEq_eq, need_eq, decide_eq_true_eq]
  by_cases s : Sized c d
  · have s' := s.1
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true] at s'
    have m1 : d.rows.val * d.cols.val ≤ 2 ^ 20 * 2 ^ 20 := Nat.mul_le_mul s'.2.1.2 s'.2.2.1.2
    have m2 : d.rows.val * d.cols.val * d.outer.val ≤ 2 ^ 20 * 2 ^ 20 * 2 ^ 20 := Nat.mul_le_mul m1 s'.1.2
    have w1 := word_wide W (show d.rows.val * d.cols.val < 2 ^ 64 by omega)
    have r1 := (h.wire hl).2.2.1
    have r2 := (h.wire hr).2.2.1
    have r3 := ready_le h (l := a.toList) fun w e => ha w (by simpa using e)
    have e : lanes c d = word (d.rows.val * d.cols.val * d.outer.val) := by rw [lanes, if_pos s]
    refine (if_pos s).trans ?_
    simp only [mul_wide W d.rows d.cols (by omega), mul_wide W (word _) d.outer (by rw [w1]; omega), w1, bind_tc_ok, count_need _ hl,
      count_need _ hr, multiple_eq, read_eq h _ hl, read_eq h _ hr, unc, readIf_eq h _ a ha, near_eq, need_need, larger_eq, ← e]
    rw [word_val (show max (wire c d.left.wire).ready.val (wire c d.right.wire).ready.val < 2 ^ 32 from max_lt (r1.trans_lt (by omega))
      (r2.trans_lt (by omega))), word_val (r3.trans_lt (by omega))]
    refine congrArg ok (Prod.ext ?_ (need_congr _ ?_))
    · simp only [dotReady, if_pos s, List.map_cons, Build.most_cons, max_assoc]
    · simp only [Dotted, s, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, Option.mem_toList, Bool.and_eq_true,
        Bool.or_eq_true, decide_eq_true_eq, true_and, and_true, Here]
      constructor
      · rintro ⟨⟨⟨⟨r, x1, x2, x3⟩, y1, y2, y3, y4, -⟩, z⟩, u, v⟩
        have q : (wire c d.left.wire).slot = c.slot := by rcases r with r | r <;> simpa [r] using x3
        exact ⟨r, ⟨⟨q, x1⟩, ⟨y1, y2.trans q, y3⟩, fun w e => ⟨(z w e).1, (z w e).2.1.trans q, (z w e).2.2.1⟩⟩, ⟨⟨x2, u⟩, y4, v⟩,
          fun w e => (z w e).2.2.2.1⟩
      · rintro ⟨r, ⟨⟨q, x1⟩, ⟨y1, y2, y3⟩, z⟩, ⟨⟨x2, u⟩, y4, v⟩, t⟩
        exact ⟨⟨⟨⟨r, x1, x2, .inr q⟩, y1, y2.trans q.symm, y3, y4, .inr y2⟩, fun w e => ⟨(z w e).1, (z w e).2.1.trans q.symm, (z w e).2.2,
          t w e, .inr (z w e).2.1⟩⟩, u, v⟩
  · refine (if_neg s).trans (congrArg ok (Prod.ext ?_ (need_congr _ (by simp [Dotted, s]))))
    simp only [lanes, dotReady, if_neg s, Build.Code.one_word, Build.Code.zero_word]
theorem dotReady_le (h : Firm c n) (d : Dot) (a : Option Wire)
    (hw : ∀ w ∈ d.left.wire :: d.right.wire :: a.toList, w.val < c.plan.nodes.val.length) : dotReady c d a ≤ n := by
  unfold dotReady
  split
  · exact ready_le h hw
  · omega
end
theorem room_mono (ring : Ring) {a b : ℕ} (h : a ≤ b) : room ring a ≤ room ring b := by
  unfold room
  split
  · omega
  · cases ring <;> simp only [Build.room] <;> omega
theorem lanes_le (c : Program) (d : Dot) (h : d.rows.val * d.cols.val * d.outer.val + 1 < 2 ^ 32) :
    (lanes c d).val ≤ d.rows.val * d.cols.val * d.outer.val + 1 := by
  unfold lanes
  split <;> rw [word_val (by omega)] <;> omega
/-- dot_line on the place that was added last, once send is known. -/
theorem dotLine_eq (S : alloc.vec.Vec Step) (s : Step) (es : c.plan.steps = snoc S s) (hS : S.val.length + 1 < 2 ^ 32) (d : Dot) (a : Option Wire)
    (rule : U64) {c' : Program} {p : Prop} {s' : Step} {slot : Usize}
    (e : Program.send { c with plan.steps := snoc S { s with dot := some d } } (word S.val.length) (lone a) = ok (some slot, need c' p))
    (e' : c'.plan.steps = snoc S s') (hl : c'.plan.lines.val.length + 1 < 2 ^ 32) :
    Program.dot_line c (word S.val.length) d a rule = ok (addRow ⟨s'.ring, s'.count, lone a, s'.out,
      if s'.out.isSome then none else s'.public, some slot, rule, some d, vec [], c'.«name».1⟩ (need c' p)) := by
  unfold Program.dot_line
  simp only [es, idxMut_last _ _ hS, bind_tc_ok, unc, new_eq]
  refine Forms.bind_eq e ?_
  simp only [unc, Build.need_plan, e', idx_last _ _ hS, bind_tc_ok, Step.less, core.option.Option.is_some]
  cases o : s'.out <;> simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, if_false, if_true, bind_tc_ok, plain_eq,
    push_eq _ _ hl, ← e'] <;> rfl

end Refine.SeedEngine.Batch.Full.Code
