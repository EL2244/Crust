import Refine.MoulinUnaided.Proof.Program.KeyInv
/-! # src/keygen/program.rs: the shape of a stage -/
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)
open keygen.program
variable [Ext] {y : KeygenProgram} {p : program.Program}

abbrev Staging := Result (core.result.Result Bool error.Abort × KeygenProgram × program.Program)
/-- The rounds on the comparisons with the ends of the intervals, or the end of the program. -/
def late (y : KeygenProgram) (p : program.Program) : Staging :=
  if 9#usize <= y.round then
    if y.round <= 13#usize then do
      let (q, kt, p3) ← if y.round = 9#usize then do
          let (kt1, p4) ← KeyTest.compare_with_ends y.test p y.params.caps
          ok (y.params, kt1, p4)
        else ok (y.params, y.test, p)
      let (c, p4, m) ← gadgets.Comparisons.round kt.tests p3 y.masks
      ok (core.result.Result.Ok true, { y with params := q, masks := m, test := { kt with tests := c } }, p4)
    else ok (core.result.Result.Ok false, y, p)
  else ok (core.result.Result.Ok false, y, p)
/-- The rounds on the comparisons with P. -/
def early (y : KeygenProgram) (p : program.Program) : Staging := do
  let (kt, p3) ← if y.round = 2#usize then KeyTest.compare_with_p y.test p else ok (y.test, p)
  let (c, p4, m) ← gadgets.Comparisons.round kt.ranges p3 y.masks
  ok (core.result.Result.Ok true, { y with masks := m, test := { kt with ranges := c } }, p4)
def eighth (y : KeygenProgram) (p : program.Program) : Staging := do
  let (tested, p3) ← KeygenProgram.tested y p
  let (r1, kt, p4) ← KeyTest.open_masked y.test p3 tested
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue _ => ok (core.result.Result.Ok true, { y with test := kt }, p4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Bool (core.convert.FromSame error.Abort) residual
    ok (r2, { y with test := kt }, p4)
/-- What a stage does after the steps on the key. -/
def afterKey (y : KeygenProgram) (p : program.Program) : Staging :=
  match y.round.val with
  | 1 => do
    let (kt, p3, m) ← KeyTest.impl.pairs y.test p y.masks
    ok (core.result.Result.Ok true, { y with masks := m, test := kt }, p3)
  | 7 => do
    let (kt, p3) ← KeyTest.open_ranges y.test p
    ok (core.result.Result.Ok true, { y with test := kt }, p3)
  | 8 => eighth y p
  | 14 => do
    let (y2, p3) ← KeygenProgram.open_shift y p
    ok (core.result.Result.Ok true, y2, p3)
  | _ => if 2#usize <= y.round then if y.round <= 6#usize then early y p else late y p else late y p
/-- The steps on the key, and the rest. -/
def fromKey (y : KeygenProgram) (p : program.Program) : Staging := do
  let (r, y1, p2) ← KeygenProgram.key_steps y p
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ => afterKey y1 p2
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Bool (core.convert.FromSame error.Abort) residual
    ok (r1, y1, p2)
theorem stage_eq (toss) : KeygenProgram.stage y p toss = (do
    let i ← y.round + 1#usize
    if i = 1#usize then do
      let (r, p2) ← open_dealing_sums p toss y.dealt y.sum_masks
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (s, back) ← lift (alloc.vec.Vec.deref_mut y.sets)
        let (p3, s1) ← mac.link_keys p2 s
        fromKey { y with round := i, sets := back s1 } p3
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Bool (core.convert.FromSame error.Abort) residual
        ok (r1, { y with round := i }, p2)
    else fromKey { y with round := i } p) := rfl
theorem stage_later {toss Q} (h : 0 < y.round.val) (h' : y.round.val < 100)
    (k : ∀ i : Usize, i.val = y.round.val + 1 → fromKey { y with round := i } p ⦃ Q ⦄) : KeygenProgram.stage y p toss ⦃ Q ⦄ := by
  rw [stage_eq]
  refine spec_bind (Usize.add_spec (by scalar_tac)) fun i hi => ?_
  rw [if_neg (by scalar_tac)]
  exact k i (by simpa using hi)
theorem from_ok {Q} (k : y.key_steps p ⦃ z => z.1 = .Ok () ∧ afterKey z.2.1 z.2.2 ⦃ Q ⦄ ⦄) : fromKey y p ⦃ Q ⦄ := by
  refine spec_bind k ?_
  rintro ⟨_, y1, p1⟩ ⟨rfl, h⟩
  refine spec_bind (branch_ok ()) ?_
  rintro _ rfl
  exact h
section Steps
variable (key : y.params.key = .Fips204)
include key
theorem steps_1 (h : y.round.val = 1) : y.key_steps p = (do
    let w ← y.trit_sources.index_usize 0#usize
    let w1 ← y.trit_sources.index_usize 1#usize
    let (t, p2) ← gadgets.Trits.new p w w1
    ok (core.result.Result.Ok (), { y with trits := t }, p2)) := by
  have e : y.round = 1#usize := by scalar_tac
  have four : (3#usize + 1#usize : Result Usize) = ok 4#usize := Second.eq_ok (by step as ⟨a, ha⟩; scalar_tac)
  simp [KeygenProgram.key_steps, moulin_core.params.KeyDist.Insts.CoreCmpPartialEqKeyDist.eq, key, e, four]
theorem steps_2 (h : y.round.val = 2) : y.key_steps p = (do
    let (t, p2) ← gadgets.Trits.open y.trits p
    ok (core.result.Result.Ok (), { y with trits := t }, p2)) := by
  have e : y.round = 2#usize := by scalar_tac
  have four : (3#usize + 1#usize : Result Usize) = ok 4#usize := Second.eq_ok (by step as ⟨a, ha⟩; scalar_tac)
  simp [KeygenProgram.key_steps, moulin_core.params.KeyDist.Insts.CoreCmpPartialEqKeyDist.eq, key, e, four]
theorem steps_3 (h : y.round.val = 3) : y.key_steps p = (do
    let (r, p2) ← gadgets.Trits.trits y.trits p
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (w, p3) ← gadgets.fips_key p2 val
      let (y1, p4) ← KeygenProgram.carry_key { y with s := w } p3
      ok (core.result.Result.Ok (), y1, p4)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame error.Abort) residual
      ok (r1, y, p2)) := by
  have n1 : y.round ≠ 1#usize := by scalar_tac
  have n2 : y.round ≠ 2#usize := by scalar_tac
  have e : y.round = 3#usize := by scalar_tac
  unfold KeygenProgram.key_steps
  simp only [moulin_core.params.KeyDist.Insts.CoreCmpPartialEqKeyDist.eq, key, decide_true, bind_tc_ok, if_true, if_neg n1, if_neg n2,
    if_pos e]
  rfl
theorem steps_4 (h : y.round.val = 4) : y.key_steps p = (do
    let (y1, p2) ← KeygenProgram.carry_key_vector y p
    ok (core.result.Result.Ok (), y1, p2)) := by
  have e : y.round = 4#usize := by scalar_tac
  have four : (3#usize + 1#usize : Result Usize) = ok 4#usize := Second.eq_ok (by step as ⟨a, ha⟩; scalar_tac)
  simp [KeygenProgram.key_steps, moulin_core.params.KeyDist.Insts.CoreCmpPartialEqKeyDist.eq, key, e, four]
theorem steps_none (h : 5 ≤ y.round.val) : y.key_steps p = ok (core.result.Result.Ok (), y, p) := by
  have n1 : y.round ≠ 1#usize := by scalar_tac
  have n2 : y.round ≠ 2#usize := by scalar_tac
  have n3 : y.round ≠ 3#usize := by scalar_tac
  have n4 : y.round ≠ 4#usize := by scalar_tac
  have four : (3#usize + 1#usize : Result Usize) = ok 4#usize := Second.eq_ok (by step as ⟨a, ha⟩; scalar_tac)
  unfold KeygenProgram.key_steps
  simp only [moulin_core.params.KeyDist.Insts.CoreCmpPartialEqKeyDist.eq, key, decide_true, bind_tc_ok, if_true, if_neg n1, if_neg n2,
    if_neg n3, four, if_neg n4]
theorem from_none (h : 5 ≤ y.round.val) {Q} (k : afterKey y p ⦃ Q ⦄) : fromKey y p ⦃ Q ⦄ :=
  from_ok (by rw [steps_none key h]; exact spec.ret ⟨rfl, k⟩)
end Steps
theorem after_early (h : 2 ≤ y.round.val) (h' : y.round.val ≤ 6) : afterKey y p = early y p := by
  unfold afterKey; split <;> first | omega | rw [if_pos (by scalar_tac), if_pos (by scalar_tac)]
theorem after_late (h : 9 ≤ y.round.val) (h' : y.round.val ≠ 14) : afterKey y p = late y p := by
  unfold afterKey; split <;> first | omega | rw [if_pos (by scalar_tac), if_neg (by scalar_tac)]
end Refine.MoulinUnaided.Prog
