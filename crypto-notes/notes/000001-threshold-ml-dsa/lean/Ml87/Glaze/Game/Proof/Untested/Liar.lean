import Ml87.Glaze.Game.Proof.Untested.LiarMass
import Ml87.Glaze.Game.Proof.Untested.StrictNear
import Ml87.Glaze.Game.Proof.Untested.StrictJoin
import Ml87.Glaze.Game.Proof.Untested.StrictPool
import Ml87.Glaze.Game.Proof.Untested.Relay
-- A copy of `Glaze.Game.Proof.Untested.Liar` at the constants of ML-DSA-87.
/-! # False scores against all rules -/
noncomputable section
namespace Glaze.Game.Untested.Proof
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Glaze.Game.Run Glaze.Game.Prem OnePool Join StrictJoin Real
open Finset hiding image
open scoped ENNReal
namespace Liar
variable {Γ : Setting} {P : Probe Γ}

/-- A pool of the lying network is a turn that passes only near the start of the window. -/
theorem gives {Qa Qs} (row : Γ.ρ ∈ rows) (fits : P.Fits Qa Qs) : Gives strict P (P.lie strict) (bareAt P (Close Γ.ρ)) := by
  obtain ⟨size, ls, mem, other, -, -, -, -, same⟩ := fits
  intro g k d K st id w hst fresh
  refine (prepare_law (G := fun e t E y => (scoreFor P g k d 0 e y).map (resultAs strict P g k d False 0 e t E y)) size same ls mem (rows_few _ row)
    (fun Q pl sd y w a dr t => (Cpl.map_eq ((hearAs_cpl False row size same mem other hst pl 0 (.inl a) dr t).imp fun _ _ e => e.1))) fresh).trans ?_
  refine congrArg (PMF.bind _) (funext fun e => congrArg (PMF.bind _) (funext fun t => congrArg (PMF.bind _) (funext fun E =>
    congrArg (PMF.bind _) (funext fun y => ?_))))
  refine .trans ?_ (fixed_steered _ _ _).symm
  unfold resultAs
  simp only [scoreFor, pickFor, add_zero]
  cases pickAt g.H (Γ.rules #P.S) k (muAt g.H k.pk P.M) (cells (image k.1.2 y.2)) with
  | none => split_ifs; exacts [PMF.pure_map _ _, rfl]
  | some p =>
    split_ifs with fit
    · refine congrArg (PMF.bind _) (funext fun θ => congrArg PMF.pure ?_)
      simp only [Option.bind_some, fit, implies_true, true_and, true_imp_iff, false_imp_iff, not_false_eq_true, add_sub_assoc, Int.cast_add, and_comm]
    · refine .trans (PMF.bind_const _ _).symm (congrArg (PMF.bind _) (funext fun θ => congrArg PMF.pure ?_))
      exact (if_neg fun h => fit h.1).symm
theorem plays : Plays (·.lie strict) Close := fun _ _ _ _ row fits => Relay.played row fits (fun _ _ _ _ => Relay.only_lie ..) (gives row fits)
theorem near : NearAt Close 16 := nearAt fun _ r e => ⟨StrictNear.thin r e, rfl, (StrictNear.thin_mem r e).1⟩
theorem one_le (g : Run.Table Γ) {r k d} (mu) (s : Sane P r k d) (one : Γ.ρ.T' = Γ.ρ.T) : mean (fixed g (bareAt P (Close Γ.ρ) k d mu)) (fun o => ind (o ≠ none)) ≤
    .ofReal (0.0073 * exp (-(Γ.ρ.level / 1000))) := by
  have c := s.check
  refine ((StrictNear.strict_cpl g mu (StrictNear.thin s.row one) s).mean_le' fun _ => ind_le_one _).trans ?_
  rw [one_mul, mean_map, StrictNear.shownAt, mean_bind]
  refine (add_le_add (mean_le _ fun w _ => le_trans ?_ ((StrictNear.at_pick (pickOf P g k mu) s.row s.smooth c.2 (StrictNear.pick_fit g mu) w
    (StrictNear.Plain (StrictNear.thin s.row one))).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal es_le) (mul_le_mul' (mean_ind_le_one ..)
      ((StrictNear.plain_le _).trans (mul_le_mul_right (StrictNear.thin_mem s.row one).2 _)))))) le_rfl).trans ?_
  · rw [mean_bind]
    refine mean_mono _ fun z _ => ?_
    rw [StrictNear.mean_step, TwiceRate.atPick]
    cases pickOf P g k mu (image k.1.2 z.2.2) with
    | none => exact (ind_neg fun h => h rfl).le
    | some c => exact mean_mono _ fun θ _ => mean_mono _ fun E _ => ind_mono fun h => by_contra fun no => h (by rw [if_neg no]; rfl)
  · have b := StrictNear.exp_six
    have e : exp (-(6 : ℕ)) ≤ exp (-(Γ.ρ.level / 1000)) := exp_le_exp.2 (by push_cast; linarith [(Passing.level_mem s.row).2])
    rw [one_mul, half_pow]
    simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [show (2⁻¹ : ℝ) ^ 163 ≤ 1 / 10 ^ 9 by norm_num, show (1 + 2⁻¹ ^ 108 : ℝ) ≤ 1.0001 by norm_num]
theorem some_le {α : Type} (p : PMF (Option α)) (n : ℕ) : mean (listLaw p n) (fun l => ind (l ≠ [])) ≤ n * mean p fun o => ind (o ≠ none) := by
  induction n with
  | zero => exact (mean_map ..).trans_le (mean_le _ fun _ _ => by simp [ind])
  | succ n ih =>
    rw [listLaw_succ, mean_bind, Nat.cast_succ, add_mul, one_mul, add_comm, ← mean_add_const]
    refine mean_mono _ fun o _ => ?_
    cases o with
    | none => rw [mean_map]; exact le_add_left ih
    | some a => rw [ind_pos (Option.some_ne_none a)]; exact le_add_right (mean_le_one _ fun _ => ind_le_one _)
end Liar

theorem liarRare (small : KeySmall) : LiarRare := by
  intro Γ Qa Qs P r row fits haar sound caps
  have r0 := rate_nonneg sound
  refine AllTables.imp (tables_le ((strict.model Γ Qa Qs).game P.C (fun l _ => pure (l ≠ [])) (P.network strict (P.lie strict))) (pure True) (a := 1) (b := 0)
    (c := .ofReal (P.ids.length * (0.0073 * exp (-(Γ.ρ.level / 1000))) + 2⁻¹ ^ 290 + r / 2 ^ 700)) fun (g : Run.Table Γ) => ?_) fun E h => ?_
  swap
  · rw [one_mul, zero_mul, zero_add] at h
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h
  rw [one_mul, zero_mul, zero_add, fixed_goal]
  refine (Liar.plays Γ Qa Qs P row fits g _ (fun x => ind (x.2.2 ≠ [])) (fun _ => ind_le_one _) fun a x e => ind_mono fun w => by rw [e.1]; exact w).trans ?_
  rw [one_mul, add_zero, mean_plainWith]
  refine (overKeys_le P small row haar sound fits (G := fun _ _ => P.ids.length * .ofReal (0.0073 * exp (-(Γ.ρ.level / 1000))))
    (fun _ _ => mean_le_one _ fun _ => ind_le_one _) fun k d s _ => (Liar.some_le ..).trans (mul_le_mul_right (Liar.one_le g _ s fits.2.2.2.2.2.2.2.1) _)).trans_eq ?_
  rw [overKeys_const, half_pow, ← ENNReal.ofReal_natCast]
  simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add, add_assoc]
theorem liarIdle (solves : ThinnedSolves) (small : KeySmall) : LiarIdle := idle_of Liar.plays Liar.near solves small
theorem liarLands (solves : ThinnedSolves) (small : KeySmall) (rare : RarelyNarrowAt) : LiarLands := lands_of Liar.plays Liar.near solves small rare
theorem liarMisses (solves : ThinnedSolves) (small : KeySmall) (rare : RarelyNarrowAt) (rest : RestPasses) : LiarMisses :=
  missed_of Liar.plays Liar.near solves small rare rest

end Glaze.Game.Untested.Proof
