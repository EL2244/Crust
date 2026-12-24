import Aggregate.Kernel.Proof.Fast.RingRecorder
import Aggregate.Kernel.Proof.Follows.Fold
import Aggregate.Kernel.Proof.Follows.Whole
open Aggregate.Iop.Fidelity.Fast

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Fidelity.Kernel

variable {R : Type} [Add R] [Mul R] [Ck R] {O : Ops R} {lb : R → Nat → R} {x : All.Circuit}

theorem sim_Ring_whole : Sim (RingForm.Rec.whole O lb x) (Ring.whole O lb x) := by
  unfold RingForm.Rec.whole All.wholeRing Ring.whole
  refine sim_outerRows (fun _ _ _ _ => ?_) fun _ _ _ => sim_Fold_fold
  unfold All.verify77 Ring.verify; simp only [eq_salt]; exact sim_Top_verify sim_parts

theorem lookUp_eq {α : Type} (c : List α) (k : Nat) (d : α) : Near.lookUp (blocks 64 46 c) c k d = c.getD k d := by
  show cond (Nat.blt k 2944) (((blocks 64 46 c).getD (k / 64) []).getD (k % 64) d) _ = _
  cases h : Nat.blt k 2944
  · rfl
  · have : k / 64 < 46 := by rw [Nat.blt_eq] at h; omega
    simp only [cond_true, blocks_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range this,
      Option.map_some, Option.getD_some, List.getElem?_take_of_lt (Nat.mod_lt k (by decide : 64 > 0)),
      List.getElem?_drop, Nat.div_add_mod]

theorem sim_Near_root {α β : Type} {D : Dims} {v v' : List (Lc R) → List (Lc R) → List (Lc R) → M R (Left R β)}
    {clear : Left R β → List (Lc R)} {f f' : Lc R → List (Lc R) → List (Claim R) → M R α}
    (hv : ∀ a b c, Sim (v a b c) (v' a b c)) (hf : ∀ a b c, Sim (f a b c) (f' a b c)) :
    Sim (High.Rec.root O D v clear f) (Near.root O D v' clear f') := by
  unfold High.Rec.root Near.root
  simp only [eq_salt, eq_stmt, eq_var, lookUp_eq]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply Sim.seq
     | with_reducible apply sim_flush | with_reducible apply sim_eqK | with_reducible apply sim_each
     | with_reducible apply sim_hintK | with_reducible apply sim_hashIn | with_reducible apply hv
     | with_reducible apply hf

theorem sim_Near_whole : Sim (High.Rec.whole O lb x) (Near.whole O lb x) := by
  unfold High.Rec.whole Near.whole
  refine sim_Near_root (fun _ _ _ => ?_) fun _ _ _ => sim_Fold_fold
  unfold All.verifyRing Near.verify; simp only [eq_salt]; exact sim_Top_verify sim_parts

end Aggregate.Iop.Fidelity.Kernel
