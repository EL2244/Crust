-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.SumTop`.
import MoulinHelped.Adaptive.Static.Proof.Packed.SumAll
import MoulinHelped.Adaptive.Static.Proof.Packed.SumHop
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Round
open MoulinHelped.Round
open Classical Function Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup}

theorem cls_eq {t : Task G} (hG : G.Ok) (ht : t.Ok) : G.params t.committee = .c32 := by
  obtain ⟨j, hj⟩ := ht.2.1
  exact ((hG.2 t.committee).2.2.resolve_left (Finset.ne_empty_of_mem (ht.1 hj))).2.2
theorem ideal_le (hG : G.Ok) (w : World G) (a : PrepRun G) (κ : PrepResult G) (ok : a.transcript.task.Ok) (F : OutputShares → ℝ≥0∞) :
    avg (w.ideal a κ) F ≤ (if a.transcript.task.cap.1 = 1 then .ofReal (Real.exp (2 ^ (-76.4 : ℝ))) else 1) * avg (w.idealOn Task.blurred a κ) F := by
  have batch : ∀ F, avg _ F ≤ _ * avg _ F := batch_le (cls_eq hG ok) (f_range hG ok)
  obtain ⟨j, ⟨t, past⟩, own, log, wait, kept⟩ := a
  cases t with
  | keygen ρ => exact (one_mul _).ge
  | reshare S key ρ => exact (one_mul _).ge
  | batch S key K =>
    rw [if_pos (by rfl)]
    rcases hh : ((Task.batch S key K : Task G).holders \ G.corrupt).min with _ | h
    · simp only [World.idealOn, hh]
      exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (Real.one_le_exp (by positivity)))
    · simp only [World.idealOn, hh, Up.mean_bind', Up.mean_map', Up.mean_pure']
      rw [← Up.mean_mul]
      refine Up.mean_mono _ fun m _ => ?_
      rw [← Up.mean_mul]
      refine Up.mean_mono _ fun z _ => ?_
      generalize (each 32 fun _ => Task.summed _) = p, (each 32 fun _ => Task.blurred _) = p' at batch ⊢
      exact batch _
theorem bare_le (hG : G.Ok) (w : World G) (a : PrepRun G) (κ : PrepResult G) (ok : a.transcript.task.Ok) (F : OutputShares → ℝ≥0∞) :
    avg (Aim.bare World.ideal w a κ) F ≤ (if a.transcript.task.cap.1 = 1 then .ofReal (Real.exp (2 ^ (-76.4 : ℝ))) else 1) * avg (midAim w a κ) F := by
  simp only [midAim, Aim.bare, Aim.untagged, Aim.unguarded, Up.mean_map]
  exact ideal_le hG w a κ ok _
theorem sums_of (keeps : Keeps) (planned : Planned) (passed : AllCommitted) : Sums := by
  intro G α g pay A s hG
  have c1 : 1 ≤ ENNReal.ofReal (Real.exp (2 ^ (-76.4 : ℝ))) := ENNReal.one_le_ofReal.2 (Real.one_le_exp (by positivity))
  refine (hop keeps planned passed hG (μ := midOn g (Aim.bare World.ideal)) (μ' := midMode g) ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
    ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩ (fun w a κ s F ok => ?_) c1 pay A s).trans_eq ?_
  · have form (aim : Aim G) : avg ((midOn g aim).firstCommit w a κ s) F =
        avg ((mode' Task.plan (laterOn G g midHooks) true aim G.maxRuns).firstCommit w a κ s) fun r => avg (each 1301 fun _ => gauss sW) fun u =>
          F (r.1 + fun j => Pi.single .wideMask (if a.transcript.task matches .keygen _ ∧ a.transcript.task.IsLeader j then wideVals u else 0), r.2) :=
      (Up.mean_bind ..).trans (congrArg _ (funext fun r => (Up.mean_bind ..).trans ((Up.mean_map ..).trans
        (congrArg _ (funext fun u => Up.mean_pure ..)))))
    have one : 1 ≤ (if a.transcript.task.cap.1 = 1 then ENNReal.ofReal (Real.exp (2 ^ (-76.4 : ℝ))) else 1) := by split_ifs; exacts [c1, le_rfl]
    rw [midMode, form, form]
    generalize hc : (if a.transcript.task.cap.1 = 1 then ENNReal.ofReal (Real.exp (2 ^ (-76.4 : ℝ))) else 1) = c at one ⊢
    simp only [mode']
    split_ifs
    · exact le_mul_of_one_le_left' one
    · refine (Up.mean_map ..).trans_le (le_of_le_of_eq ?_ (congrArg _ (Up.mean_map ..).symm))
      refine (Up.mean_bind ..).trans_le (le_of_le_of_eq ?_ (congrArg _ (Up.mean_bind ..).symm))
      exact hc ▸ bare_le hG w a κ ok _
    · exact le_mul_of_one_le_left' one
  · rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
end MoulinHelped.Adaptive.Round
