import HelpedWhiteout.Witness.ThresholdClaims
import HelpedWhiteout.Proof.Base
import Common.Tools.Law
/-! # With no signer at a place a correction shows the helper's value -/
noncomputable section
namespace HelpedWhiteout.Wit
open Common Common.Hop Classical Finset Function

theorem needsSigner : NeedsSigner := by
  intro n V Pl Θ _ _
  refine ⟨fun b => ?_, fun π j y => ?_⟩
  · have e : Loose (n := n) (V := V) (Pl := Pl) (Θ := Θ) True = Sums.Ok := by
      funext s x; cases x <;> simp only [Loose, Sums.Ok, true_imp_iff]
    rw [loose, e, Sums.game]
  have ok : Loose (Θ := Θ) False ⟨fun _ => none, [], [], 0⟩ (.lend π ∅ {j} j y) := ⟨nofun, nofun, mem_singleton_self j, List.not_mem_nil⟩
  have empty : row (M := Prog (Sums.Cell n Pl Θ) fun _ => V) ∅ (fun i => call (Sums.Cell.hand π j i)) = pure 0 := by
    simp only [row, notMem_empty, if_false]; exact each_pure 0
  constructor <;> simp only [loose, Hop.box, chance_on, play, peeker, pure_bind, serve_map, serve_call, if_pos ok, bind_map_left,
    Functor.map_map, if_true, Sums.real, Sums.ideal, empty, sum_empty, sub_zero, map_pure, Bool.false_eq_true, if_false]
  · simp [lazy_pure]
  · refine (congrArg ENNReal.toReal ((bind_true (unif V) _).trans ((mean_congr (g' := fun z => ind (z = y)) _ fun z _ => ?_).trans
      ((mean_ind_eq ..).trans (unif_apply y))))).trans (by simp)
    by_cases c : z = y <;> simp [ind, c, Prog.bind, lazy_pure]
end HelpedWhiteout.Wit
