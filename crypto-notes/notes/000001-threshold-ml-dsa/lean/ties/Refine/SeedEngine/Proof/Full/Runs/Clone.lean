import Refine.SeedEngine.Proof.Full.Base
/-! # Each clone gives its argument -/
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

theorem cloneVec {T : Type} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = ok x) (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone inst v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := inst.clone) (s := v.slice) fun x _ => h x)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem cloneOpt {T : Type} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = ok x) (o : Option T) :
    core.option.Option.Insts.CoreCloneClone.clone inst o = ok o := by
  cases o <;> simp [core.option.Option.Insts.CoreCloneClone.clone, h]
theorem cloneArr {T : Type} {N : Usize} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = ok x) (a : Array T N) :
    core.array.CloneArray.clone inst a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec inst a fun x _ => h x)
  exact e
theorem copied : (∀ x, program.Ring.Insts.CoreCloneClone.clone x = ok x) ∧ (∀ x, Wire.Insts.CoreCloneClone.clone x = ok x) ∧
    (∀ x, Place.Insts.CoreCloneClone.clone x = ok x) ∧ (∀ x, Public.Insts.CoreCloneClone.clone x = ok x) ∧
    (∀ x, Picks.Insts.CoreCloneClone.clone x = ok x) ∧ (∀ x, Kind.Insts.CoreCloneClone.clone x = ok x) ∧
    (∀ x, Factors.Insts.CoreCloneClone.clone x = ok x) ∧ (∀ x, Parties.Insts.CoreCloneClone.clone x = ok x) ∧
    (∀ x, keys.Terms.Insts.CoreCloneClone.clone x = ok x) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
theorem cloneWords (v : alloc.vec.Vec Usize) : alloc.vec.CloneVec.clone core.clone.CloneUsize v = ok v := cloneVec _ (fun _ => rfl) v
theorem cloneWires (v : alloc.vec.Vec Wire) : alloc.vec.CloneVec.clone Wire.Insts.CoreCloneClone v = ok v := cloneVec _ (fun _ => rfl) v
theorem cloneForm (f : Form) : Form.Insts.CoreCloneClone.clone f = ok f := by
  unfold Form.Insts.CoreCloneClone.clone
  rw [cloneVec _ (fun _ => rfl), bind_tc_ok, cloneOpt _ (fun _ => rfl), bind_tc_ok, cloneOpt _ (fun _ => rfl), bind_tc_ok]
theorem cloneAlone (x : Alone) : Alone.Insts.CoreCloneClone.clone x = ok x := by
  unfold Alone.Insts.CoreCloneClone.clone
  simp only [cloneWords, copied, bind_tc_ok]
theorem cloneFolds (x : Folds) : Folds.Insts.CoreCloneClone.clone x = ok x := by
  unfold Folds.Insts.CoreCloneClone.clone
  simp only [cloneWords, cloneWires, cloneVec Place.Insts.CoreCloneClone fun _ => rfl, cloneOpt (BuiltinClone (Wire × Place)) fun _ => rfl,
    cloneVec Alone.Insts.CoreCloneClone cloneAlone, copied, bind_tc_ok, lift]
theorem cloneChecked (x : runs.Checked) : runs.Checked.Insts.CoreCloneClone.clone x = ok x := by
  unfold runs.Checked.Insts.CoreCloneClone.clone
  rw [cloneVec Folds.Insts.CoreCloneClone cloneFolds, bind_tc_ok]
theorem cloneDealer (x : Dealer) : Dealer.Insts.CoreCloneClone.clone x = ok x := by
  unfold Dealer.Insts.CoreCloneClone.clone
  simp only [cloneWords, cloneVec Sums.Insts.CoreCloneClone fun _ => rfl, copied, bind_tc_ok, lift]
theorem cloneLink (x : Link) : Link.Insts.CoreCloneClone.clone x = ok x := by
  unfold Link.Insts.CoreCloneClone.clone
  simp only [cloneArr Place.Insts.CoreCloneClone fun _ => rfl, cloneVec Dealer.Insts.CoreCloneClone cloneDealer, bind_tc_ok, lift]
theorem cloneNumbers (x : Numbers) : Numbers.Insts.CoreCloneClone.clone x = ok x := by
  unfold Numbers.Insts.CoreCloneClone.clone
  simp only [cloneVec (BuiltinClone (Wire × U32)) fun _ => rfl, copied, bind_tc_ok, lift]
theorem cloneLine (x : Line) : Line.Insts.CoreCloneClone.clone x = ok x := by
  unfold Line.Insts.CoreCloneClone.clone
  simp only [cloneForm, cloneWires, cloneOpt Wire.Insts.CoreCloneClone fun _ => rfl, cloneOpt Public.Insts.CoreCloneClone fun _ => rfl,
    cloneOpt core.clone.CloneUsize fun _ => rfl, cloneOpt Dot.Insts.CoreCloneClone fun _ => rfl, copied, bind_tc_ok, lift]
theorem cloneShown (x : Shown) : Shown.Insts.CoreCloneClone.clone x = ok x := by
  unfold Shown.Insts.CoreCloneClone.clone
  simp only [copied, bind_tc_ok, lift]
theorem cloneStep (x : Step) : Step.Insts.CoreCloneClone.clone x = ok x := by
  unfold Step.Insts.CoreCloneClone.clone
  simp only [cloneOpt Form.Insts.CoreCloneClone cloneForm, cloneWires, cloneOpt Wire.Insts.CoreCloneClone fun _ => rfl,
    cloneOpt Public.Insts.CoreCloneClone fun _ => rfl, cloneOpt core.clone.CloneUsize fun _ => rfl,
    cloneOpt Dot.Insts.CoreCloneClone fun _ => rfl, cloneVec (BuiltinClone (Wire × Wire)) fun _ => rfl, copied, bind_tc_ok, lift]
theorem cloneOp (x : Op) : Op.Insts.CoreCloneClone.clone x = ok x := by
  unfold Op.Insts.CoreCloneClone.clone
  cases x <;> simp only [cloneWires, cloneVec (BuiltinClone (Wire × Usize × Usize)) fun _ => rfl, copied, bind_tc_ok, lift]
theorem cloneNode (x : Node) : Node.Insts.CoreCloneClone.clone x = ok x := by
  unfold Node.Insts.CoreCloneClone.clone
  simp only [cloneOp, copied, bind_tc_ok, lift]
theorem cloneLast (x : firm.Last) : firm.Last.Insts.CoreCloneClone.clone x = ok x := by
  unfold firm.Last.Insts.CoreCloneClone.clone
  simp only [copied, bind_tc_ok, lift]
theorem cloneTest (x : firm.Test) : firm.Test.Insts.CoreCloneClone.clone x = ok x := by
  unfold firm.Test.Insts.CoreCloneClone.clone
  simp only [cloneWords, cloneVec Place.Insts.CoreCloneClone fun _ => rfl, cloneVec firm.Last.Insts.CoreCloneClone cloneLast,
    cloneVec (core.option.Option.Insts.CoreCloneClone Wire.Insts.CoreCloneClone) (cloneOpt _ fun _ => rfl), copied, bind_tc_ok, lift]
theorem cloneTallied (x : firm.Tallied) : firm.Tallied.Insts.CoreCloneClone.clone x = ok x := by
  unfold firm.Tallied.Insts.CoreCloneClone.clone
  rw [cloneVec firm.Test.Insts.CoreCloneClone cloneTest, bind_tc_ok]
theorem cloneFirm (x : firm.Firm) : firm.Firm.Insts.CoreCloneClone.clone x = ok x := by
  unfold firm.Firm.Insts.CoreCloneClone.clone
  simp only [cloneVec firm.Tallied.Insts.CoreCloneClone cloneTallied, cloneVec Place.Insts.CoreCloneClone fun _ => rfl,
    cloneVec firm.Summed.Insts.CoreCloneClone fun _ => rfl, cloneVec (BuiltinClone (Usize × Usize)) fun _ => rfl, bind_tc_ok]
theorem cloneSeals (x : sealed.Seals) : sealed.Seals.Insts.CoreCloneClone.clone x = ok x := by
  unfold sealed.Seals.Insts.CoreCloneClone.clone
  simp only [cloneWords, bind_tc_ok, lift]
theorem clonePlan (x : Plan) : Plan.Insts.CoreCloneClone.clone x = ok x := by
  unfold Plan.Insts.CoreCloneClone.clone
  simp only [cloneVec Node.Insts.CoreCloneClone cloneNode, cloneVec Step.Insts.CoreCloneClone cloneStep,
    cloneVec Shown.Insts.CoreCloneClone cloneShown, cloneVec Line.Insts.CoreCloneClone cloneLine,
    cloneVec Region.Insts.CoreCloneClone fun _ => rfl, cloneVec (core.clone.CloneallocvecVec Wire.Insts.CoreCloneClone) cloneWires,
    cloneVec Numbers.Insts.CoreCloneClone cloneNumbers, cloneWords, cloneOpt Link.Insts.CoreCloneClone cloneLink,
    cloneVec Folds.Insts.CoreCloneClone cloneFolds, cloneVec runs.Checked.Insts.CoreCloneClone cloneChecked,
    cloneVec (core.clone.CloneallocvecVec core.clone.CloneUsize) cloneWords, cloneOpt firm.Firm.Insts.CoreCloneClone cloneFirm,
    cloneOpt sealed.Seals.Insts.CoreCloneClone cloneSeals, copied, bind_tc_ok, lift]

end Refine.SeedEngine.Batch.Full.Code
