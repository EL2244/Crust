import Refine.SeedEngine.Statement.Growth
import Refine.SeedEngine.Proof.Plan
/-! # The derived tests of equality on the parts of a plan decide equality -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.After
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
open seed_engine.program hiding Ring Unit

/-- Whether p holds. -/
def is (p : Prop) : Bool := @decide p (Classical.propDecidable p)
@[simp] theorem is_true {p : Prop} : is p = true ↔ p := by simp [is]
theorem decide_is (p : Prop) [Decidable p] : decide p = is p := by simp [is]
theorem is_and (p q : Prop) : (is p && is q) = is (p ∧ q) := by
  by_cases a : p <;> by_cases b : q <;> simp [is, a, b]
theorem ite_is (p q : Prop) [Decidable p] : (if p then ok (is q) else ok false : Result Bool) = ok (is (p ∧ q)) := by
  by_cases h : p <;> simp [is, h]
theorem is_iff {p q : Prop} (h : p ↔ q) : (ok (is p) : Result Bool) = ok (is q) := by rw [propext h]

/-- The test decides equality. -/
def Tests {T : Type} (i : core.cmp.PartialEq T T) : Prop := ∀ a b, i.eq a b = ok (is (a = b))

theorem allM_is {α : Type} (f : α → Result Bool) (p : α → Prop) (h : ∀ a, f a = ok (is (p a))) :
    ∀ l : List α, l.allM f = ok (is (∀ a ∈ l, p a))
  | [] => by simp [is, List.allM, pure]
  | a :: l => by
    rw [List.allM, h, bind_tc_ok]
    by_cases c : p a
    · have : is (p a) = true := is_true.2 c
      simp only [this, allM_is f p h l]
      exact is_iff (by simp [c])
    · have : is (p a) = false := by simpa [is] using c
      simp only [this]
      simp [is, c, pure]

theorem zip_eq {T : Type} {a b : List T} (h : a.length = b.length) : (∀ x ∈ a.zip b, x.1 = x.2) ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih => cases b with
    | nil => simp at h
    | cons y b => simp only [List.zip_cons_cons, List.forall_mem_cons, List.cons.injEq, ih (by simpa using h)]

theorem vec_is {T : Type} {i : core.cmp.PartialEq T T} (h : Tests i) (a b : alloc.vec.Vec T) :
    alloc.vec.partial_eq.PartialEqVec.eq i a b = ok (is (a = b)) := by
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  rw [allM_is _ (fun x => x.1 = x.2) (fun x => h x.1 x.2), ite_is]
  refine is_iff ⟨fun c => alloc.vec.Vec.ext _ _ ((zip_eq c.1).1 c.2), fun c => ?_⟩
  subst c; exact ⟨rfl, (zip_eq rfl).2 rfl⟩

theorem slice_is {T : Type} {i : core.cmp.PartialEq T T} (h : ∀ a b, i.ne a b = ok (!is (a = b))) (a b : Slice T) :
    core.slice.cmp.PartialEqSlice.eq i a b = ok (is (a.val = b.val)) := by
  unfold core.slice.cmp.PartialEqSlice.eq
  rw [allM_is _ (fun x => x.1 = x.2) (fun x => by simp [h, is]), ite_is]
  refine is_iff ⟨fun c => (zip_eq c.1).1 c.2, fun c => ⟨congrArg List.length c, (zip_eq (congrArg List.length c)).2 c⟩⟩

theorem option_is {T : Type} {i : core.cmp.PartialEq T T} (h : Tests i) (a b : Option T) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq i a b = ok (is (a = b)) := by
  cases a <;> cases b <;> simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, h _ _, is]

theorem pair_is {U T : Type} {i : core.cmp.PartialEq U U} {j : core.cmp.PartialEq T T} (h : Tests i) (g : Tests j) (a b : U × T) :
    Pair.Insts.CoreCmpPartialEqPair.eq i j a b = ok (is (a = b)) := by
  simp only [Pair.Insts.CoreCmpPartialEqPair.eq, h _ _, g _ _, bind_tc_ok, is_true, ite_is, Prod.ext_iff]

theorem usize_is : Tests core.cmp.PartialEqUsize := fun a b => by simp [liftFun2, is]
theorem wire_is : Tests Wire.Insts.CoreCmpPartialEqWire := fun a b => by simp [is]
theorem place_is : Tests Place.Insts.CoreCmpPartialEqPlace := fun a b => by simp [Place.Insts.CoreCmpPartialEqPlace.eq, is]
theorem public_is : Tests Public.Insts.CoreCmpPartialEqPublic := fun a b => by simp [Public.Insts.CoreCmpPartialEqPublic.eq, is]
theorem wires_is : Tests (Pair.Insts.CoreCmpPartialEqPair Wire.Insts.CoreCmpPartialEqWire Wire.Insts.CoreCmpPartialEqWire) :=
  pair_is wire_is wire_is
theorem last_is : Tests (Pair.Insts.CoreCmpPartialEqPair Wire.Insts.CoreCmpPartialEqWire Place.Insts.CoreCmpPartialEqPlace) :=
  pair_is wire_is place_is
theorem run_is : Tests (TupleVUT.Insts.CoreCmpPartialEqTupleVUT Wire.Insts.CoreCmpPartialEqWire core.cmp.PartialEqUsize
    core.cmp.PartialEqUsize) := fun a b => by
  show TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq _ _ _ a b = _
  unfold TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq
  rw [wire_is, usize_is, usize_is]
  simp only [bind_tc_ok, is_true, ite_is, Prod.ext_iff]
theorem wire_eq (a b : Wire) : Wire.Insts.CoreCmpPartialEqWire.eq a b = ok (is (a = b)) := wire_is a b
theorem public_eq (a b : Public) : Public.Insts.CoreCmpPartialEqPublic.eq a b = ok (is (a = b)) := public_is a b
theorem ring_eq (a b : Ring) : program.Ring.Insts.CoreCmpPartialEqRing.eq a b = ok (is (a = b)) := by
  rw [Refine.SeedEngine.Batch.Proof.ringEq_eq, decide_is]
theorem picks_eq (a b : Picks) : Picks.Insts.CoreCmpPartialEqPicks.eq a b = ok (is (a = b)) := by
  simp only [Picks.Insts.CoreCmpPartialEqPicks.eq, public_eq, decide_is]
theorem use_eq (a b : Use) : Use.Insts.CoreCmpPartialEqUse.eq a b = ok (is (a = b)) := by
  cases a <;> cases b <;> simp [Use.Insts.CoreCmpPartialEqUse.eq, read_discriminant, Use.read_discriminant, is]
theorem unit_eq (a b : program.Unit) : program.Unit.Insts.CoreCmpPartialEqUnit.eq a b = ok (is (a = b)) := by
  cases a <;> cases b <;> simp [program.Unit.Insts.CoreCmpPartialEqUnit.eq, read_discriminant, program.Unit.read_discriminant, is, lift]
theorem family_eq (a b : Family) : Family.Insts.CoreCmpPartialEqFamily.eq a b = ok (is (a = b)) := by
  cases a <;> cases b <;> simp [Family.Insts.CoreCmpPartialEqFamily.eq, read_discriminant, Family.read_discriminant, is, lift] <;>
    split <;> simp_all
theorem cut_eq (a b : Cut) : Cut.Insts.CoreCmpPartialEqCut.eq a b = ok (is (a = b)) := by
  cases a; cases b
  simp only [Cut.Insts.CoreCmpPartialEqCut.eq, decide_is, ite_is, Cut.mk.injEq]
  exact is_iff (by tauto)
theorem kind_eq (a b : Kind) : Kind.Insts.CoreCmpPartialEqKind.eq a b = ok (is (a = b)) := by
  cases a <;> cases b <;> simp [Kind.Insts.CoreCmpPartialEqKind.eq, read_discriminant, Kind.read_discriminant, cut_eq, is, lift]
theorem view_eq (a b : View) : View.Insts.CoreCmpPartialEqView.eq a b = ok (is (a = b)) := by
  cases a; cases b
  simp only [View.Insts.CoreCmpPartialEqView.eq, wire_eq, bind_tc_ok, is_true, decide_is, ite_is, View.mk.injEq]
theorem dot_is : Tests Dot.Insts.CoreCmpPartialEqDot := fun a b => by
  cases a; cases b
  simp only [Dot.Insts.CoreCmpPartialEqDot.eq, view_eq, bind_tc_ok, is_true, decide_is, ite_is, Dot.mk.injEq]
theorem form_eq (a b : Form) : Form.Insts.CoreCmpPartialEqForm.eq a b = ok (is (a = b)) := by
  cases a; cases b
  simp only [Form.Insts.CoreCmpPartialEqForm.eq, vec_is wires_is, option_is wire_is, option_is wires_is, bind_tc_ok, is_true, ite_is,
    Form.mk.injEq]
theorem form_is : Tests Form.Insts.CoreCmpPartialEqForm := form_eq
theorem op_eq (a b : Op) : Op.Insts.CoreCmpPartialEqOp.eq a b = ok (is (a = b)) := by
  cases a <;> cases b <;> simp [Op.Insts.CoreCmpPartialEqOp.eq, read_discriminant, Op.read_discriminant, wire_eq, public_eq, picks_eq,
    vec_is wire_is, vec_is run_is, lift, decide_is, ite_is, core.cmp.impls.PartialEqBool.eq, and_comm] <;> simp [is]
theorem node_eq (a b : Node) : Node.Insts.CoreCmpPartialEqNode.eq a b = ok (is (a = b)) := by
  cases a; cases b
  simp only [Node.Insts.CoreCmpPartialEqNode.eq, ring_eq, op_eq, bind_tc_ok, is_true, ite_is, Node.mk.injEq]
  exact is_iff (by tauto)
theorem step_eq (a b : Step) : Step.Insts.CoreCmpPartialEqStep.eq a b = ok (is (a = b)) := by
  cases a; cases b
  simp only [Step.Insts.CoreCmpPartialEqStep.eq, ring_eq, kind_eq, option_is form_is, option_is wire_is, option_is public_is,
    option_is usize_is, option_is dot_is, vec_is wire_is, vec_is wires_is, bind_tc_ok, is_true, decide_is, ite_is, Step.mk.injEq]
  exact is_iff (by tauto)
theorem shown_eq (a b : Shown) : Shown.Insts.CoreCmpPartialEqShown.eq a b = ok (is (a = b)) := by
  cases a; cases b
  simp only [Shown.Insts.CoreCmpPartialEqShown.eq, ring_eq, bind_tc_ok, is_true, decide_is, ite_is, Shown.mk.injEq]
  exact is_iff (by tauto)
theorem region_eq (a b : Region) : Region.Insts.CoreCmpPartialEqRegion.eq a b = ok (is (a = b)) := by
  cases a; cases b
  simp only [Region.Insts.CoreCmpPartialEqRegion.eq, use_eq, family_eq, unit_eq, pair_is usize_is usize_is, option_is usize_is,
    bind_tc_ok, is_true, decide_is, ite_is, Region.mk.injEq]
  exact is_iff (by tauto)
theorem alone_is : Tests Alone.Insts.CoreCmpPartialEqAlone := fun a b => by
  cases a; cases b
  have place (a b : Place) : Place.Insts.CoreCmpPartialEqPlace.eq a b = ok (is (a = b)) := place_is a b
  simp only [Alone.Insts.CoreCmpPartialEqAlone.eq, vec_is usize_is, wire_eq, place, bind_tc_ok, is_true, ite_is, Alone.mk.injEq]
theorem folds_is : Tests Folds.Insts.CoreCmpPartialEqFolds := fun a b => by
  cases a; cases b
  simp only [Folds.Insts.CoreCmpPartialEqFolds.eq, ring_eq, vec_is usize_is, vec_is place_is, vec_is wire_is, option_is last_is, wire_eq,
    vec_is alone_is, bind_tc_ok, is_true, ite_is, Folds.mk.injEq]
  exact is_iff (by tauto)
theorem parties_eq (a b : Parties) : Parties.Insts.CoreCmpPartialEqParties.eq a b = ok (is (a = b)) := by
  cases a; cases b
  simp only [Parties.Insts.CoreCmpPartialEqParties.eq, decide_is, ite_is, Parties.mk.injEq]
  exact is_iff (by tauto)
theorem terms_eq (a b : keys.Terms) : keys.Terms.Insts.CoreCmpPartialEqTerms.eq a b = ok (is (a = b)) := by
  obtain ⟨n, f, h, l, s⟩ := a
  obtain ⟨n', f', h', l', s'⟩ := b
  have e : keys.Long.Insts.CoreCmpPartialEqLong.eq l l' = ok (is (l = l')) := by
    cases l <;> cases l' <;> simp [keys.Long.Insts.CoreCmpPartialEqLong.eq, read_discriminant, keys.Long.read_discriminant, is]
  simp only [keys.Terms.Insts.CoreCmpPartialEqTerms.eq, array_eq, e, bind_tc_ok, is_true, decide_is, ite_is, keys.Terms.mk.injEq]

theorem same_line_eq (a b : Line) :
    runs.same_line a b = ok (is ({ a with rule := 0#u64 } = { b with rule := 0#u64 })) := by
  simp only [runs.same_line, ring_eq, form_eq, option_is wire_is, option_is public_is, option_is usize_is, option_is dot_is, vec_is wire_is,
    bind_tc_ok, decide_is, is_and, Line.mk.injEq]
  exact is_iff (by tauto)
theorem same_check_eq (a b : runs.Checked) :
    runs.same_check a b = ok (is ({ a with rule := 0#u64 } = { b with rule := 0#u64 })) := by
  simp only [runs.same_check, vec_is folds_is, pair_is usize_is usize_is, bind_tc_ok, decide_is, is_and, runs.Checked.mk.injEq]
  exact is_iff (by tauto)

end Refine.SeedEngine.Batch.Proof.After
