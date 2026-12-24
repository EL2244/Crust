import MoulinHelped.LateNames.Proof.SimBase
/-! # Wide masks and sums of dithers, with late names -/
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.LateNames
open MoulinMajority
open Classical Function Shared.Games Moulin.Proof Common
open MoulinMajority.Check (factor one_le_factor)
open scoped ENNReal
variable {G : Setup} {α : Type}

theorem widesL : WidesL := by
  intro G α g pay A s hG
  have all : Carries (fun r : Unit × World G × State G × Bool => val (stepL (bareMode g) (tests g)) (fun a z => pay a z.2) A r.2)
      fun r => val (stepL (midOn g (Aim.bare World.ideal)) (tests g)) (fun a z => pay a z.2) A r.2 := by
    induction A with
    | ret a =>
      intro _ w s J _
      refine (val_ret ..).trans_le (le_of_le_of_eq (le_mul_of_one_le_left' (one_le_pow₀ one_le_factor))
        (congrArg _ ((Up.mean_const (wideTable G) (pay a s)).symm.trans (Up.mean_congr _ fun n _ => (val_ret
          (stepL (midOn g (Aim.bare World.ideal)) (tests g)) (fun a z => pay a z.2) a (w.noised (mixed w.Pending n J), s)).symm))))
    | draw q k ih =>
      intro r w s J hw
      exact (val_draw ..).trans_le (le_of_le_of_eq (Up.mean_mono _ fun b _ => ih b r w s J hw) ((Up.mean_mul ..).trans
        (congrArg _ ((Up.mean_comm ..).trans (Up.mean_congr _ fun n _ => (val_draw ..).symm)))))
    | ask x k ih =>
      intro r w s J hw
      refine (val_ask ..).trans_le (le_of_le_of_eq ?_ (congrArg _ (Up.mean_congr _ fun n _ => (val_ask ..).symm)))
      by_cases e : ∃ c q, x = .online (.peek c q)
      · obtain ⟨c, q, rfl⟩ := e
        exact (Up.mean_pure ..).trans_le ((ih (s.1.probed g c q) () w s J hw).trans_eq
          (congrArg _ (Up.mean_congr _ fun n _ => (Up.mean_pure (s.1.probed g c q, w.noised (mixed w.Pending n J), s)
            fun r => val (stepL (midOn g (Aim.bare World.ideal)) (tests g)) (fun a z => pay a z.2) (k r.1) r.2).symm)))
      · have o1 := stepP_other (bareMode g) (tests g) fun c q u => e ⟨c, q, u⟩
        have o2 := stepP_other (midOn g (Aim.bare World.ideal)) (tests g) fun c q u => e ⟨c, q, u⟩
        have := wides_step (x := x) g fronts_holds hG (FL := fun r => val (stepL (bareMode g) (tests g)) (fun a z => pay a z.2) (k r.1) r.2)
          (FM := fun r => val (stepL (midOn g (Aim.bare World.ideal)) (tests g)) (fun a z => pay a z.2) (k r.1) r.2)
          (fun r w s J hw => ih r () w s J hw) (late_sane (x := x) hw) s J
        simp only [late_keyed, late_pending, ← late_noised] at this
        exact (congrArg (avg · _) (o1 _)).trans_le (this.trans_eq (congrArg _ (Up.mean_congr _ fun n _ => congrArg (avg · _) (o2 _).symm)))
  refine (all () World.empty s 0 (keeps G _ hG (planned G hG)).1).trans_eq ?_
  rw [← factor_eq]
  exact congrArg _ (Up.mean_const (wideTable G) (worthL (midOn g (Aim.bare World.ideal)) (tests g) pay A s))

section
open Round
variable {U : Above G} {μ μ' : Mode G (Laws U)} {c : ℝ≥0∞}
theorem hopL (hG : G.Ok) (plain : μ.Plain) (plain' : μ'.Plain)
    (first : ∀ w a κ s F, a.transcript.task.Ok → avg (μ.firstCommit w a κ s) F ≤ (if a.transcript.task.cap.1 = 1 then c else 1) * avg (μ'.firstCommit w a κ s) F)
    (hc : 1 ≤ c) (π) (pay : α → U.σ → ℝ≥0∞) (A : Prog (Move G) Move.Reply α) (s : U.σ) :
    worthL μ π pay A s ≤ c ^ G.maxBatches * worthL μ' π pay A s := by
  have all : ∀ (w : World G) s, w.Sane Task.plan → val (stepL μ π) (fun a z => pay a z.2) A (w, s) ≤
      c ^ (G.maxBatches - batches w) * val (stepL μ' π) (fun a z => pay a z.2) A (w, s) := by
    induction A with
    | ret a => exact fun w s _ => (val_ret ..).trans_le ((le_mul_of_one_le_left' (one_le_pow₀ hc)).trans_eq
        (congrArg _ (val_ret (stepL μ' π) (fun a z => pay a z.2) a (w, s)).symm))
    | draw q k ih => exact fun w s hw => (val_draw ..).trans_le ((Up.mean_mono _ fun b _ => ih b w s hw).trans_eq
        ((Up.mean_mul ..).trans (congrArg _ (val_draw ..).symm)))
    | ask x k ih =>
      intro w s hw
      refine (val_ask ..).trans_le (le_of_le_of_eq ?_ (congrArg _ (val_ask ..).symm))
      by_cases e : ∃ n q, x = .online (.peek n q)
      · obtain ⟨n, q, rfl⟩ := e
        exact (Up.mean_pure ..).trans_le ((ih (π s n q) w s hw).trans_eq (congrArg _ (Up.mean_pure (π s n q, w, s)
          fun r => val (stepL μ' π) (fun a z => pay a z.2) (k r.1) r.2).symm))
      · have := hop_step (x := x) keeps planned passed hG plain plain' first (F := fun r => val (stepL μ π) (fun a z => pay a z.2) (k r.1) r.2)
          (F' := fun r => val (stepL μ' π) (fun a z => pay a z.2) (k r.1) r.2) (fun r w s hw => ih r w s hw) (late_sane (x := x) hw) s
        rw [batches, late_committed] at this
        unfold stepL
        rw [stepP_other μ π fun c q u => e ⟨c, q, u⟩, stepP_other μ' π fun c q u => e ⟨c, q, u⟩]
        exact this
  exact all .empty s (keeps G _ hG (planned G hG)).1
theorem sumsL : SumsL := by
  intro G α g pay A s hG
  have c1 : 1 ≤ ENNReal.ofReal (Real.exp (2 ^ (-76.4 : ℝ))) := ENNReal.one_le_ofReal.2 (Real.one_le_exp (by positivity))
  refine (hopL hG (μ := midOn g (Aim.bare World.ideal)) (μ' := midMode g) ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
    ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩ (fun w a κ s F ok => ?_) c1 (tests g) pay A s).trans_eq ?_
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
end
end MoulinHelped.LateNames
