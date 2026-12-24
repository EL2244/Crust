import MoulinMajority.LateNames.Proof.SimBase
/-! # The test of a resharing, wide masks and sums of dithers, with late names -/
open Common.Hop
noncomputable section
namespace MoulinMajority.LateNames
open Classical Function Shared.Games Moulin.Proof Common
open MoulinMajority.Check (factor one_le_factor)
open scoped ENNReal
variable {G : Setup} {α : Type}

section
open Hand
def stepLL (g : Oracles) (x : Move G) (z : World G × State G × Bool) : PMF (x.Reply × World G × State G × Bool) := stepLate Task.plan (leftMode g) x z
theorem family_leLate {g : Oracles} (hG : G.Ok) (A : Prog (Move G) Move.Reply Unit) : ∀ w s ds, Hand.Good g w s ds → avg (unif (Hand.Coins G)) (fun δ =>
    Hop.val (stepLL g) (fun a z => payOn g State.Split a z.2) A (member w s ds δ)) ≤ pot w s ds := by
  have falls (A : Prog (Move G) Move.Reply Unit) (z) :
      Hop.val (stepLL g) (fun a z => payOn g State.Split a z.2) A z ≤ if z.2.2 = true then 0 else 1 := by
    refine val_le_falls (fun z : World G × State G × Bool => if z.2.2 = true then 0 else 1) (fun _ z => ?_) (fun x z => ?_) A z
    · unfold payOn; split_ifs; exacts [le_rfl, le_rfl, zero_le]
    · obtain ⟨w, s, _ | _⟩ := z
      · exact av_le _ fun r _ => by rw [if_neg (show ¬ false = true from nofun)]; split_ifs; exacts [zero_le, le_rfl]
      · exact av_le _ fun r hr => by rw [if_pos (lost_step parts x r hr)]; exact zero_le
  induction A with
  | ret a => exact fun w s ds good => family_le hG parts fronts_holds firsts_holds enters_holds truth kept_holds (.ret a) w s ds good
  | draw q k ih =>
    intro w s ds good
    simp only [val_draw]
    rw [av_comm]
    exact av_le _ fun b _ => ih b w s ds good
  | ask x k ih =>
    intro w s ds good
    simp only [val_ask]
    have e (δ) : stepLL g x (member w s ds δ) = stepL g x (member (w.late Task.plan x) s ds δ) :=
      congrArg (fun v => step Task.plan (leftMode g) x (v, _)) (late_shift _)
    simp only [e]
    exact (step_le hG parts fronts_holds firsts_holds enters_holds truth kept_holds x ⟨fun r => (falls ..).trans (by split_ifs; exacts [zero_le, le_rfl]),
      fun r w s => le_zero_iff.1 ((falls ..).trans_eq (if_pos rfl)), fun r => ih r⟩ ⟨late_well hG good.1, good.2⟩).trans_eq (pot_congr late_committed)
end
theorem handsSplitLate (g : Oracles) (A : Prog (Move G) Move.Reply Unit) (hG : G.Ok) :
    worthLate Task.plan (leftMode g) (payOn g State.Split) A (GameState.init.2, false) ≤ G.maxRuns / 2 ^ 690 := by
  have := family_leLate (g := g) hG A _ _ [] ⟨(kept_holds G g hG).1, Nat.zero_le _⟩
  refine ((Hand.av_const _ _).symm.trans_le this).trans_eq ?_
  simp [Hand.pot, Hand.budget, World.crowds, div_eq_mul_inv]

theorem widesLate (g : Oracles) (pay : α → State G × Bool → ℝ≥0∞) (A : Prog (Move G) Move.Reply α) (s) (hG : G.Ok) :
    worthLate Task.plan (leftMode g) pay A s ≤ .ofReal (Real.exp (G.maxKeys * 2 ^ (-89.29 : ℝ))) * worthLate Task.plan (midOn g World.ideal) pay A s := by
  have all : Carries (fun r : Unit × World G × State G × Bool => val (stepLate Task.plan (leftMode g)) (fun a z => pay a z.2) A r.2)
      fun r => val (stepLate Task.plan (midOn g World.ideal)) (fun a z => pay a z.2) A r.2 := by
    induction A with
    | ret a =>
      intro _ w s J _
      refine (val_ret ..).trans_le (le_of_le_of_eq (le_mul_of_one_le_left' (one_le_pow₀ one_le_factor))
        (congrArg _ ((Up.mean_const (wideTable G) (pay a s)).symm.trans (Up.mean_congr _ fun n _ => (val_ret
          (stepLate Task.plan (midOn g World.ideal)) (fun a z => pay a z.2) a (w.noised (mixed w.Pending n J), s)).symm))))
    | draw q k ih =>
      intro r w s J hw
      exact (val_draw ..).trans_le (le_of_le_of_eq (Up.mean_mono _ fun b _ => ih b r w s J hw) ((Up.mean_mul ..).trans
        (congrArg _ ((Up.mean_comm ..).trans (Up.mean_congr _ fun n _ => (val_draw ..).symm)))))
    | ask x k ih =>
      intro r w s J hw
      have := wides_step (x := x) g fronts_holds hG (FL := fun r => val (stepLate Task.plan (leftMode g)) (fun a z => pay a z.2) (k r.1) r.2)
        (FM := fun r => val (stepLate Task.plan (midOn g World.ideal)) (fun a z => pay a z.2) (k r.1) r.2)
        (fun r w s J hw => ih r () w s J hw) (late_sane (x := x) hw) s J
      simp only [late_keyed, late_pending, ← late_noised] at this
      exact (val_ask ..).trans_le (le_of_le_of_eq this (congrArg _ (Up.mean_congr _ fun n _ => (val_ask (stepLate Task.plan (midOn g World.ideal)) (fun a z => pay a z.2) x k
        (w.noised (mixed w.Pending n J), s)).symm)))
  refine (all () World.empty s 0 (keeps G _ hG (planned G hG)).1).trans_eq ?_
  rw [← factor_eq]
  exact congrArg _ (Up.mean_const (wideTable G) (worthLate Task.plan (midOn g World.ideal) pay A s))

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
theorem sumsLate (g : Oracles) (pay : α → State G × Bool → ℝ≥0∞) (A : Prog (Move G) Move.Reply α) (s) (hG : G.Ok) :
    worthLate Task.plan (midOn g World.ideal) pay A s ≤ .ofReal (Real.exp (G.maxBatches * 2 ^ (-76.4 : ℝ))) * worthLate Task.plan (midMode g) pay A s := by
  have c1 : 1 ≤ ENNReal.ofReal (Real.exp (2 ^ (-76.4 : ℝ))) := ENNReal.one_le_ofReal.2 (Real.one_le_exp (by positivity))
  refine (hopLate hG (μ := midOn g World.ideal) (μ' := midMode g) ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
    ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩ (fun w a κ s F ok => ?_) c1 pay A s).trans_eq ?_
  · have form (aim : Aim G) : avg ((midOn g aim).firstCommit w a κ s) F =
        avg ((mode' Task.plan (laterOn G g midWide) true aim G.maxRuns).firstCommit w a κ s) fun r => avg (each 1301 fun _ => gauss sW) fun u =>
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
      exact hc ▸ ideal_le hG w a κ ok _
    · exact le_mul_of_one_le_left' one
  · rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
end
end MoulinMajority.LateNames
