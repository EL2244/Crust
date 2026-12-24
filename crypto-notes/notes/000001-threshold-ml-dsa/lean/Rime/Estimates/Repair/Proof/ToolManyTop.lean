import Rime.Estimates.Repair.Proof.ToolManyHide
import Rime.Estimates.Repair.Proof.ToolManyMid
import Rime.Estimates.Repair.Proof.ToolManyRelay
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair
namespace ManyPf
open Classical Function Shared.Games Shared.GamesRime Common
open Common.Hop.Key (lv lv_le_one avg_mono avg_const avg_add ind_le clash)
open scoped ENNReal
variable {N P H X : Type} {Y : X → Type} (places : X → List P) (pos : H → P) [Fintype N] [Nonempty N] [Fintype H]
  (ν : (x : X) → PMF (Y x))

theorem early_le (B : Caller (Many.Call.Reply (N := N) Y places pos)) : (Many.early places pos ν).chance B ≤
    Hide.chance (host places pos ν) true ((B ()).via (pass places pos)) fun a s => .ret (wide a s) := by
  have e : Many.early places pos ν = Hop.box (Many.Cell.law ν) () (earlyCall (N := N) places pos) fun _ => True := by
    unfold Many.early; congr 1
  rw [e, box_eq, chance_eq places pos ν true _ wide]
  refine ENNReal.toReal_mono (finite places pos ν _ _ _) ?_
  rw [lv, planted ν _ _ Finset.univ]
  refine avg_mono _ fun f => ?_
  rw [wide_eq]
  by_cases inj : Injective f
  · simp only [wide, inj, not_true, decide_false, Bool.or_false]
    rw [lv, serve_pass places pos (h' := trueCall places pos) (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ => rfl]
    exact (early_eq places pos ν inj indB (B ()) [] _ _ (by simp) ⟨fun h => by simp [plant], fun x ns => rfl⟩).le
  · simp only [wide, inj, not_false_eq_true, decide_true, Bool.or_true]
    exact (lv_le_one (B ()) fun a _ => ind_le a).trans_eq (Key.avg_const _ _).symm
theorem late_le (B : Caller (Many.Call.Reply (N := N) Y places pos)) :
    Hide.chance (host places pos ν) false ((B ()).via (pass places pos)) (fun a s => .ret (wide a s)) ≤
      (Many.late places pos ν).chance B + Fintype.card H ^ 2 / (2 * Fintype.card N) := by
  have e : Many.late places pos ν = Hop.box (Many.Cell.law ν) [] (lateCall (N := N) places pos) fun _ => True := by
    unfold Many.late; congr 1
  have u := late_eq places pos ν (fun a _ => indB a) (fun _ _ _ _ _ => rfl) ((B ()).via (pass places pos)) []
    (fun _ => none) (fun f => f) fun _ _ _ => rfl
  have top := finite places pos ν (world places pos false) ((B ()).via (pass places pos)) fun a _ => a
  simp only [Key.avg_const] at u
  rw [u, lv, serve_pass places pos (h' := lateCall places pos) (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ => rfl] at top
  rw [lv, serve_pass places pos (h' := lateCall places pos) (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ => rfl] at u
  rw [e, box_eq, chance_eq places pos ν false _ wide]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), lv, ENNReal.ofReal_toReal top, ← u]
  refine le_trans ?_ (add_le_add le_rfl clash)
  rw [← avg_add]
  refine avg_mono _ fun f => ?_
  rw [wide_eq, lv, lv, ← Key.avg_const _ (indB (decide (¬ Injective f))), ← avg_add]
  refine avg_mono _ fun r => ?_
  simp only [wide]; cases r.1 <;> simp [indB]
end ManyPf
open Rime.Estimates.Repair.ManyPf in
theorem places : Places := fun N P H X Y places pos _ _ _ _ ν b B v few bounds => by
  intro μ
  have near := ((bounds 1 0).1 μ (by positivity)).1 _ _ _ _ (relay places pos)
    (relay_fits places pos B (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl) _ _
    (host places pos ν) (fun a s => .ret (wide a s)) (host_ok places pos ν) (Repair.ManyPf.hidden places pos ν b few)
  rw [relay_run] at near
  have u := late_le places pos ν B
  exact (Real.sqrt_le_sqrt (early_le places pos ν B)).trans
    (near.trans (add_le_add (Real.sqrt_le_sqrt (by linarith)) le_rfl))
end Rime.Estimates.Repair
