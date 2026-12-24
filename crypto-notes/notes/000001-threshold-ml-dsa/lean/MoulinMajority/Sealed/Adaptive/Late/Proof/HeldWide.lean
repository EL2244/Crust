import MoulinMajority.Sealed.Adaptive.Late.Proof.SimBase
import MoulinMajority.Adaptive.Proof.HeldSums
import MoulinMajority.Adaptive.Proof.HeldWide
/-! # Wide masks and sums of dithers in the game with a buffer, with late names -/
open Common.Hop
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Late
open Classical Function Shared.Games Moulin.Proof Common
open MoulinMajority.Check (factor one_le_factor)
open scoped ENNReal
variable {G : Setup} {α : Type}

theorem widesLate : WidesLate := by
  intro G g A hG
  have all : Lifts (fun r : Unit × World G × Held G => val (stepLate Task.plan (heldMode g G.maxRuns)) (fun a z => heldPay g a z.2) A r.2)
      fun r => val (stepLate Task.plan (heldMid g World.ideal)) (fun a z => heldPay g a z.2) A r.2 := by
    induction A with
    | ret a =>
      intro _ w h J _ _
      refine (val_ret ..).trans_le (le_of_le_of_eq (le_mul_of_one_le_left' (one_le_pow₀ one_le_factor))
        (congrArg _ ((Up.mean_const (wideTable G) (lined g a (h.s, h.lost))).symm.trans (Up.mean_congr _ fun n _ => (val_ret
          (stepLate Task.plan (heldMid g World.ideal)) (fun a z => heldPay g a z.2) a
          (w.noised (mixed h.Waits n J), h.noised (mixed h.Waits n J))).symm))))
    | draw q k ih =>
      intro r w h J hw fit
      exact (val_draw ..).trans_le (le_of_le_of_eq (Up.mean_mono _ fun b _ => ih b r w h J hw fit) ((Up.mean_mul ..).trans
        (congrArg _ ((Up.mean_comm ..).trans (Up.mean_congr _ fun n _ => (val_draw ..).symm)))))
    | ask x k ih =>
      intro r w h J hw fit
      have := held_step (x := x) g hG
        (FL := fun r => val (stepLate Task.plan (heldMode g G.maxRuns)) (fun a z => heldPay g a z.2) (k r.1) r.2)
        (FM := fun r => val (stepLate Task.plan (heldMid g World.ideal)) (fun a z => heldPay g a z.2) (k r.1) r.2)
        (fun r w h J hw fit => ih r () w h J hw fit) (late_sane (x := x) hw)
        (fit.grow (fun _ _ hy => by rw [late_committed]; exact hy) fun d j => (late_entered d j).2) J
      simp only [late_keyed, ← late_noised] at this
      exact (val_ask ..).trans_le (le_of_le_of_eq this (congrArg _ (Up.mean_congr _ fun n _ => (val_ask
        (stepLate Task.plan (heldMid g World.ideal)) (fun a z => heldPay g a z.2) x k
        (w.noised (mixed h.Waits n J), h.noised (mixed h.Waits n J))).symm)))
  refine (all () World.empty Held.init 0 (keeps G _ hG (planned G hG)).1
    ⟨fun _ t => (List.not_mem_nil t).elim, fun _ t => (List.not_mem_nil t).elim, fun _ _ _ _ t => by cases t⟩).trans_eq ?_
  rw [← factor_eq]
  exact congrArg _ (Up.mean_const (wideTable G) (worthLate Task.plan (heldMid g World.ideal) (heldPay g) A Held.init))
section
open Round
theorem hopLate {U : Above G} {μ μ' : Mode G (Laws U)} {c : ℝ≥0∞} (hG : G.Ok) (plain : μ.Plain) (plain' : μ'.Plain)
    (first : ∀ w a κ s F, a.transcript.task.Ok → avg (μ.firstCommit w a κ s) F ≤ (if a.transcript.task.cap.1 = 1 then c else 1) * avg (μ'.firstCommit w a κ s) F)
    (hc : 1 ≤ c) (pay : α → U.σ → ℝ≥0∞) (A : Prog (Move G) Move.Reply α) (s : U.σ) :
    worthLate Task.plan μ pay A s ≤ c ^ G.maxBatches * worthLate Task.plan μ' pay A s := by
  have all : ∀ (w : World G) s, w.Sane Task.plan → val (stepLate Task.plan μ) (fun a z => pay a z.2) A (w, s) ≤
      c ^ (G.maxBatches - batches w) * val (stepLate Task.plan μ') (fun a z => pay a z.2) A (w, s) := by
    induction A with
    | ret a => exact fun w s _ => (val_ret ..).trans_le ((le_mul_of_one_le_left' (one_le_pow₀ hc)).trans_eq
        (congrArg _ (val_ret (stepLate Task.plan μ') (fun a z => pay a z.2) a (w, s)).symm))
    | draw q k ih => exact fun w s hw => (val_draw ..).trans_le ((Up.mean_mono _ fun b _ => ih b w s hw).trans_eq
        ((Up.mean_mul ..).trans (congrArg _ (val_draw ..).symm)))
    | ask x k ih =>
      intro w s hw
      have := hop_step (x := x) keeps planned passed hG plain plain' first (F := fun r => val (stepLate Task.plan μ) (fun a z => pay a z.2) (k r.1) r.2)
        (F' := fun r => val (stepLate Task.plan μ') (fun a z => pay a z.2) (k r.1) r.2) (fun r w s hw => ih r w s hw) (late_sane (x := x) hw) s
      rw [batches, late_committed] at this
      exact (val_ask ..).trans_le (this.trans_eq (congrArg _ (val_ask (stepLate Task.plan μ') (fun a z => pay a z.2) x k (w, s)).symm))
  exact all .empty s (keeps G _ hG (planned G hG)).1
theorem sumsLate : SumsLate := by
  intro G g A hG
  have c1 : 1 ≤ ENNReal.ofReal (Real.exp (2 ^ (-76.4 : ℝ))) := ENNReal.one_le_ofReal.2 (Real.one_le_exp (by positivity))
  refine (hopLate hG (μ := heldMid g World.ideal) (μ' := heldMid g fun w => w.idealOn Task.blurred)
    ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
    ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩ (fun w a κ s F ok => ?_) c1 (heldPay g) A Held.init).trans_eq ?_
  · have form (aim : Aim G) : avg ((heldMid g aim).firstCommit w a κ s) F =
        avg ((mode' Task.plan (heldOn G g midWide) true aim G.maxRuns).firstCommit w a κ s) fun r => avg (each 1301 fun _ => gauss sW) fun u =>
          F (r.1 + fun j => Pi.single .wideMask (if a.transcript.task matches .keygen _ ∧ a.transcript.task.IsLeader j then wideVals u else 0), r.2) :=
      (Up.mean_bind ..).trans (congrArg _ (funext fun r => (Up.mean_bind ..).trans ((Up.mean_map ..).trans
        (congrArg _ (funext fun u => Up.mean_pure ..)))))
    have one : 1 ≤ (if a.transcript.task.cap.1 = 1 then ENNReal.ofReal (Real.exp (2 ^ (-76.4 : ℝ))) else 1) := by split_ifs; exacts [c1, le_rfl]
    rw [form, form]
    generalize hc : (if a.transcript.task.cap.1 = 1 then ENNReal.ofReal (Real.exp (2 ^ (-76.4 : ℝ))) else 1) = c at one ⊢
    simp only [mode']
    split_ifs
    · exact le_mul_of_one_le_left' one
    · refine (Up.mean_map ..).trans_le (le_of_le_of_eq ?_ (congrArg _ (Up.mean_map ..).symm))
      refine (Up.mean_bind ..).trans_le (le_of_le_of_eq ?_ (congrArg _ (Up.mean_bind ..).symm))
      exact hc ▸ ideal_le hG w a κ ok _
    · exact le_mul_of_one_le_left' one
  · rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
end
end MoulinMajority.Adaptive.Late
