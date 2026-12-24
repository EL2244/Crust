import Aggregate.Inner.Proof.RingCheck.A
import Aggregate.Inner.Proof.RingCheck.Link
open Aggregate.Iop.Mod.FrontA


open Aggregate.Iop.Inner hiding Count Middle Filled IsClear linkAt link1 FrontAStmt LinkOneStmt LinkWeightStmt FrontLiveStmt LinesStmt

namespace Aggregate.Iop.Mod

namespace FrontA

instance (s : Shape) (p : FrontPins) : Decidable (PinsOk s p) := by unfold PinsOk; infer_instance

instance (s : Shape) (p : FrontPins) (κ : ℚ) : Decidable (Lines s p κ) := by
  unfold Lines; infer_instance

theorem numbers : [pins8, pins10, pins12].all (fun P => decide (PinsOk pinned (pinsOf P 18) ∧
    Lines pinned (pinsOf P 18) (1 / 2 ^ 218) ∧ ¬ Lines pinned (pinsOf P 17) (1 / 2 ^ 218))) = true := by
  decide +kernel

theorem lines : LinesStmt :=
  ⟨⟨by decide, by decide⟩, by
    rw [chargeW, show pinned.E = 107 from rfl]; norm_num, rfl, by decide +kernel,
    fun P hP => of_decide_eq_true (List.all_eq_true.1 numbers P hP)⟩

theorem front_live : FrontLiveStmt := by
  intro K E _ _ _ _ _ _ _ β s p l lr0 m c δ a h0
  exact ⟨front_a_live β h0, link_one_live β s h0⟩

end FrontA

theorem front_all : PartsStmt ∧ RoundStmt ∧ FrontAStmt ∧ LinesStmt ∧ LinkOneStmt ∧
    LinkWeightStmt ∧ FrontLiveStmt :=
  ⟨parts, FrontA.round, front_a, lines, link_one, link_weight, front_live⟩

end Aggregate.Iop.Mod
