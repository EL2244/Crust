import Refine.SeedEngine.Proof.Plan.Calls
import Rust.SeedEngineProgram.Funs
/-! # The clone of a plan is the plan -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
namespace Clone

theorem list {T : Type} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = ok x) (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone inst v = ok v := vecClone_eq inst h v
theorem opt {T : Type} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = ok x) (o : Option T) :
    core.option.Option.Insts.CoreCloneClone.clone inst o = ok o := by
  cases o <;> simp [core.option.Option.Insts.CoreCloneClone.clone, h]
theorem arr {T : Type} {N : Usize} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = ok x) (a : Array T N) :
    core.array.CloneArray.clone inst a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec inst a fun x _ => h x)
  exact e
theorem copied : (∀ x, program.Ring.Insts.CoreCloneClone.clone x = ok x) ∧ (∀ x, Wire.Insts.CoreCloneClone.clone x = ok x) ∧
    (∀ x, Place.Insts.CoreCloneClone.clone x = ok x) ∧ (∀ x, Public.Insts.CoreCloneClone.clone x = ok x) ∧
    (∀ x, Picks.Insts.CoreCloneClone.clone x = ok x) ∧ (∀ x, Kind.Insts.CoreCloneClone.clone x = ok x) ∧
    (∀ x, Factors.Insts.CoreCloneClone.clone x = ok x) ∧ (∀ x, Parties.Insts.CoreCloneClone.clone x = ok x) ∧
    (∀ x, keys.Terms.Insts.CoreCloneClone.clone x = ok x) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
theorem words (v : alloc.vec.Vec Usize) : alloc.vec.CloneVec.clone core.clone.CloneUsize v = ok v := list _ (fun _ => rfl) v
theorem wires (v : alloc.vec.Vec Wire) : alloc.vec.CloneVec.clone Wire.Insts.CoreCloneClone v = ok v := list _ (fun _ => rfl) v
theorem places (v : alloc.vec.Vec Place) : alloc.vec.CloneVec.clone Place.Insts.CoreCloneClone v = ok v := list _ (fun _ => rfl) v
theorem form (f : Form) : Form.Insts.CoreCloneClone.clone f = ok f := by
  unfold Form.Insts.CoreCloneClone.clone
  rw [list _ (fun _ => rfl), bind_tc_ok, opt _ (fun _ => rfl), bind_tc_ok, opt _ (fun _ => rfl), bind_tc_ok]
theorem alone (x : Alone) : Alone.Insts.CoreCloneClone.clone x = ok x := by
  simp only [Alone.Insts.CoreCloneClone.clone, words, copied, bind_tc_ok]
theorem folds (x : Folds) : Folds.Insts.CoreCloneClone.clone x = ok x := by
  simp only [Folds.Insts.CoreCloneClone.clone, words, wires, places, opt (BuiltinClone (Wire × Place)) fun _ => rfl,
    list Alone.Insts.CoreCloneClone alone, copied, bind_tc_ok, lift]
theorem checked (x : runs.Checked) : runs.Checked.Insts.CoreCloneClone.clone x = ok x := by
  unfold runs.Checked.Insts.CoreCloneClone.clone
  rw [list Folds.Insts.CoreCloneClone folds, bind_tc_ok]
theorem dealer (x : Dealer) : Dealer.Insts.CoreCloneClone.clone x = ok x := by
  simp only [Dealer.Insts.CoreCloneClone.clone, words, list Sums.Insts.CoreCloneClone fun _ => rfl, copied, bind_tc_ok, lift]
theorem link (x : Link) : Link.Insts.CoreCloneClone.clone x = ok x := by
  simp only [Link.Insts.CoreCloneClone.clone, arr Place.Insts.CoreCloneClone fun _ => rfl, list Dealer.Insts.CoreCloneClone dealer, bind_tc_ok, lift]
theorem numbers (x : Numbers) : Numbers.Insts.CoreCloneClone.clone x = ok x := by
  simp only [Numbers.Insts.CoreCloneClone.clone, list (BuiltinClone (Wire × U32)) fun _ => rfl, copied, bind_tc_ok, lift]
theorem line (x : Line) : Line.Insts.CoreCloneClone.clone x = ok x := by
  simp only [Line.Insts.CoreCloneClone.clone, form, wires, opt Wire.Insts.CoreCloneClone fun _ => rfl, opt Public.Insts.CoreCloneClone fun _ => rfl,
    opt core.clone.CloneUsize fun _ => rfl, opt Dot.Insts.CoreCloneClone fun _ => rfl, copied, bind_tc_ok, lift]
theorem shown (x : Shown) : Shown.Insts.CoreCloneClone.clone x = ok x := by
  simp only [Shown.Insts.CoreCloneClone.clone, copied, bind_tc_ok, lift]
theorem step (x : Step) : Step.Insts.CoreCloneClone.clone x = ok x := by
  simp only [Step.Insts.CoreCloneClone.clone, opt Form.Insts.CoreCloneClone form, wires, opt Wire.Insts.CoreCloneClone fun _ => rfl,
    opt Public.Insts.CoreCloneClone fun _ => rfl, opt core.clone.CloneUsize fun _ => rfl,
    opt Dot.Insts.CoreCloneClone fun _ => rfl, list (BuiltinClone (Wire × Wire)) fun _ => rfl, copied, bind_tc_ok, lift]
theorem op (x : Op) : Op.Insts.CoreCloneClone.clone x = ok x := by
  unfold Op.Insts.CoreCloneClone.clone
  cases x <;> simp only [wires, list (BuiltinClone (Wire × Usize × Usize)) fun _ => rfl, copied, bind_tc_ok, lift]
theorem node (x : Node) : Node.Insts.CoreCloneClone.clone x = ok x := by
  simp only [Node.Insts.CoreCloneClone.clone, op, copied, bind_tc_ok, lift]
theorem last (x : program.firm.Last) : program.firm.Last.Insts.CoreCloneClone.clone x = ok x := by
  simp only [program.firm.Last.Insts.CoreCloneClone.clone, copied, bind_tc_ok, lift]
theorem test (x : program.firm.Test) : program.firm.Test.Insts.CoreCloneClone.clone x = ok x := by
  simp only [program.firm.Test.Insts.CoreCloneClone.clone, words, places, list program.firm.Last.Insts.CoreCloneClone last,
    list (core.option.Option.Insts.CoreCloneClone Wire.Insts.CoreCloneClone) (opt _ fun _ => rfl), copied, bind_tc_ok, lift]
theorem tallied (x : program.firm.Tallied) : program.firm.Tallied.Insts.CoreCloneClone.clone x = ok x := by
  simp only [program.firm.Tallied.Insts.CoreCloneClone.clone, list program.firm.Test.Insts.CoreCloneClone test, bind_tc_ok]
theorem firm (x : program.firm.Firm) : program.firm.Firm.Insts.CoreCloneClone.clone x = ok x := by
  simp only [program.firm.Firm.Insts.CoreCloneClone.clone, places, list program.firm.Tallied.Insts.CoreCloneClone tallied,
    list program.firm.Summed.Insts.CoreCloneClone fun _ => rfl, list (BuiltinClone (Usize × Usize)) fun _ => rfl, bind_tc_ok]
theorem seals (x : sealed.Seals) : sealed.Seals.Insts.CoreCloneClone.clone x = ok x := by
  simp only [sealed.Seals.Insts.CoreCloneClone.clone, words, bind_tc_ok, lift]
theorem plan (x : Plan) : Plan.Insts.CoreCloneClone.clone x = ok x := by
  simp only [Plan.Insts.CoreCloneClone.clone, list Node.Insts.CoreCloneClone node, list Step.Insts.CoreCloneClone step,
    list Shown.Insts.CoreCloneClone shown, list Line.Insts.CoreCloneClone line, list Region.Insts.CoreCloneClone fun _ => rfl,
    list (core.clone.CloneallocvecVec Wire.Insts.CoreCloneClone) wires, list Numbers.Insts.CoreCloneClone numbers, words,
    opt Link.Insts.CoreCloneClone link, list Folds.Insts.CoreCloneClone folds, list runs.Checked.Insts.CoreCloneClone checked,
    list (core.clone.CloneallocvecVec core.clone.CloneUsize) words, opt program.firm.Firm.Insts.CoreCloneClone firm,
    opt sealed.Seals.Insts.CoreCloneClone seals, copied, bind_tc_ok, lift]

end Clone

end Refine.SeedEngineFirm.Proof
