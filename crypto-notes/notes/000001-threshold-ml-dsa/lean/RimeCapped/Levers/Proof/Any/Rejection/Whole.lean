import RimeCapped.Levers.Proof.Any.Rejection.Facts
import RimeCapped.Levers.Proof.Rejection.Whole
/-! # Lemma 3 for any signer set, from its steps -/
noncomputable section
namespace RimeCapped.Levers.Any.Teams
open Classical Finset Function Real Common Levers.Row
open scoped ENNReal
variable {G : Sharing} {κ : Choice} {A : Mat} {g : Seed → Out} {key : Key G}

theorem final_le_one (w : Win) (a : Rho × Mat) (o : Forgery) (t : Shared G) : final 0 w a o t ≤ 1 := by
  unfold final Shared.win
  split_ifs
  · exact zero_le
  · rcases t.key with _ | k; exacts [zero_le, PMF.coe_le_one ..]
theorem value_lost (E : Engine G.ρ) (w : Win) (a : Rho × Mat) (B : Core.Player G) :
    E.value κ A g key (final 1 w a) B ≤ E.value κ A g key (fun _ t => ind t.long) B +
      E.value κ A g key (fun _ t => ind t.old) B + E.value κ A g key (final 0 w a) B := by
  simp only [Engine.value, ← mean_add, final]
  refine mean_mono _ fun r _ => ?_
  split_ifs with h
  · rw [add_zero, add_comm]; exact (ind_pos h).ge.trans (ind_or_le ..)
  · exact le_add_self
/-- The power mean passes from the order R to R - 1. -/
theorem moment_lower (E : Engine G.ρ) (B : Core.Player G) {R a l : ℝ} (hR : 1 < R) (ha : 0 < a)
    (h : E.value κ A g key (fun _ t => .ofReal (exp (R * t.spent))) B ≤ .ofReal (exp (R * l))) :
    E.value κ A g key (fun _ t => .ofReal (exp ((R - 1) * t.spent))) B ^ (1 / ((R - 1) * a)) ≤ .ofReal (exp (l / a)) := by
  have R0 : 0 < R := by linarith
  have R1 : 0 < R - 1 := by linarith
  have e (s : ℝ) : ENNReal.ofReal (exp ((R - 1) * s)) = ENNReal.ofReal (exp (R * s)) ^ ((R - 1) / R) := by
    rw [Hop.Moment.ex_rpow]; congr 2; field_simp
  have : E.value κ A g key (fun _ t => .ofReal (exp ((R - 1) * t.spent))) B ≤ .ofReal (exp ((R - 1) * l)) := by
    simp only [e]
    exact (mean_rpow_le _ _ (by positivity) ((div_le_one R0).2 (by linarith))).trans (ENNReal.rpow_le_rpow h (by positivity))
  refine (ENNReal.rpow_le_rpow this (by positivity)).trans_eq ?_
  rw [Hop.Moment.ex_rpow, show (R - 1) * l * (1 / ((R - 1) * a)) = l / a by field_simp]
theorem rejection_of_steps (core : FromCore) (hides : Hides) (steps : Steps) (old : OldBound) (long : LongBound) (priced : Priced) (moment : Moment)
    (summed : Summed) (coins : Coins) (tried : Tried) (sim : ToSim) : Any.Rejection := by
  intro G κ ℓ F D near a g key good bal rests w B n hB
  obtain ⟨-, a2, R1, a0, -⟩ := F.row.1.orders
  obtain ⟨post, Ok, H⟩ := steps G.ρ κ F.row.1 a.2 good D.toDraws
  have p0 : 0 ≤ 1 - 1 / κ.a0 := by rw [sub_nonneg, div_le_one (by linarith)]; exact a0.le
  have o1 : 0 ≤ overTerm ℓ G := by unfold overTerm Levers.overTerm offers topRate meanRate; positivity
  have o2 : 0 ≤ oldTerm κ G n := by unfold oldTerm; positivity
  have s0 : 0 ≤ sumFactor κ G := (exp_pos _).le
  have o3 : 0 ≤ stopTerm G := by unfold stopTerm; positivity
  have last := priced G κ ℓ F a.2 good g key _ near.accept B (final 0 w a) (final_le_one w a)
  have tail := (summed G κ ℓ F a good g key w B).trans (mul_le_mul_right ((coins G κ ℓ F a.2 g key bal _ B).le.trans
    ((tried G κ ℓ F a.2 g key bal B _ (final_le_one w a)).trans (add_le_add_left (sim G κ ℓ F a g key w B) _))) _)
  have all := (core G κ ℓ F a g key D.exact rfl w B).trans ((hides _ _ _ _ _ _ _ _ _ H ..).le.trans ((value_lost ..).trans
    (add_le_add (add_le_add (long G κ ℓ F a.2 good g key bal rests _ B) (old G κ ℓ F a.2 good g key _ B n hB)) (last.trans (mul_le_mul'
      (moment_lower _ B R1 (by linarith) (moment G κ ℓ F a.2 g key bal rests B)) (ENNReal.rpow_le_rpow tail p0))))))
  refine ENNReal.toReal_le_of_le_ofReal (by unfold odds; positivity) (all.trans_eq ?_)
  rw [ENNReal.ofReal_add (by positivity) (by unfold odds; positivity), ENNReal.ofReal_add o1 o2, ENNReal.ofReal_mul (exp_pos _).le, odds,
    ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg s0 (add_nonneg ENNReal.toReal_nonneg o3)) p0, ENNReal.ofReal_mul s0,
    ENNReal.ofReal_add ENNReal.toReal_nonneg o3, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
end RimeCapped.Levers.Any.Teams
