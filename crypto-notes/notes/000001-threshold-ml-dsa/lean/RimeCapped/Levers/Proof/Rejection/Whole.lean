import RimeCapped.Levers.Proof.Rejection.Hides
import RimeCapped.Levers.Proof.Rejection.Priced
import RimeCapped.Levers.Proof.Rejection.Shift
/-! # Ideal rejection under a pick, from its steps -/
noncomputable section
namespace RimeCapped.Levers.Reject
open Classical Finset Function Real Common Levers.Row RimeCapped.Reject
open scoped ENNReal
variable {ρ : Row} {κ : Choice} {A : Mat} {g : Seed → Out} {x : Pair}

theorem win_le_one (w : Win) (a : Rho × Mat) (o : Forgery) (t : Shared ρ) : win w a o t ≤ 1 := by
  unfold win; rcases t.key with _ | k; exacts [zero_le, PMF.coe_le_one ..]
theorem value_lost (E : Engine ρ) (φ : Forgery → Shared ρ → ℝ≥0∞) (B : Core.Player ρ) :
    value κ A g x E (fun o t => if t.lost then 1 else φ o t) B ≤ value κ A g x E (fun _ t => ind t.long) B +
      value κ A g x E (fun _ t => ind t.old) B + value κ A g x E (fun o t => if t.lost then 0 else φ o t) B := by
  simp only [value, ← mean_add]
  refine mean_mono _ fun r _ => ?_
  split_ifs with h
  · rw [add_zero, add_comm]; exact (ind_pos h).ge.trans (ind_or_le ..)
  · exact le_add_self
/-- The power mean passes from the order R to R - 1. -/
theorem moment_lower (E : Engine ρ) (B : Core.Player ρ) {R a l : ℝ} (hR : 1 < R) (ha : 0 < a)
    (h : value κ A g x E (fun _ t => .ofReal (exp (R * t.spent))) B ≤ .ofReal (exp (R * l))) :
    value κ A g x E (fun _ t => .ofReal (exp ((R - 1) * t.spent))) B ^ (1 / ((R - 1) * a)) ≤ .ofReal (exp (l / a)) := by
  have R0 : 0 < R := by linarith
  have R1 : 0 < R - 1 := by linarith
  have e (s : ℝ) : ENNReal.ofReal (exp ((R - 1) * s)) = ENNReal.ofReal (exp (R * s)) ^ ((R - 1) / R) := by
    rw [Hop.Moment.ex_rpow]; congr 2; field_simp
  have : value κ A g x E (fun _ t => .ofReal (exp ((R - 1) * t.spent))) B ≤ .ofReal (exp ((R - 1) * l)) := by
    simp only [e]
    exact (mean_rpow_le _ _ (by positivity) ((div_le_one R0).2 (by linarith))).trans (ENNReal.rpow_le_rpow h (by positivity))
  refine (ENNReal.rpow_le_rpow this (by positivity)).trans_eq ?_
  rw [Hop.Moment.ex_rpow, show (R - 1) * l * (1 / ((R - 1) * a)) = l / a by field_simp]
theorem priced_of (h : Readings) (h' : Prices) : Priced := fun ρ κ F A G g x accept acc B φ h1 => by
  have S := signer_of h F G
  have ha : 1 < κ.a := by linarith [F.orders.2.1]
  have e : 0 ≤ κ.e1 - 1 := sub_nonneg.2 (one_le_e1 F)
  have P := (h' ρ κ F).2 A G accept acc
  refine value_paid F ⟨renyi_of_within ha e ?_, fun k I => renyi_of_within ha (by positivity) (S.finer x accept k I),
    fun I w c l => (P I c (real x) w l).1, fun I w c l => ?_⟩ B φ h1
  · rw [add_sub_cancel]; exact S.index x accept
  · rw [release_shift F]; exact (renyi_map ha ..).trans (P I c (real x) w l).2
theorem rejection_of_steps (core : FromCore) (sim : ToSim) (steps : Steps) (coins : Coins) (tried : Tried) (old : OldBound) (long : LongBound) (moment : Moment)
    (priced : Priced) : Rejection := by
  intro ρ κ F D near a g x G bal key w B n hB
  obtain ⟨-, a2, R1, a0, -⟩ := F.orders
  obtain ⟨post, Ok, H⟩ := steps ρ κ F a.2 G x D
  obtain ⟨post', Ok', H'⟩ := coins ρ κ F a.2 g x bal
  have p0 : 0 ≤ 1 - 1 / κ.a0 := by rw [sub_nonneg, div_le_one (by linarith)]; exact a0.le
  have o1 : 0 ≤ overTerm ρ := by unfold overTerm offers topRate meanRate; positivity
  have o2 : 0 ≤ oldTerm ρ κ n := by unfold oldTerm; positivity
  have o3 : 0 ≤ stopTerm ρ := by unfold stopTerm; positivity
  have h1 (o) (t : Shared ρ) : (if t.lost then 0 else win w a o t) ≤ 1 := by split_ifs; exacts [zero_le, win_le_one ..]
  have last := priced ρ κ F a.2 G g x _ near.accept B _ h1
  rw [← hides _ _ _ _ _ _ _ _ _ H' (fun o t => if t.lost then 0 else win w a o t)] at last
  have all := (core ρ κ F a g x D.exact rfl w B).trans ((hides _ _ _ _ _ _ _ _ _ H ..).le.trans ((value_lost ..).trans
    (add_le_add (add_le_add (long ρ κ F a.2 G g x bal key _ B) (old ρ κ F a.2 G g x _ B n hB)) (last.trans (mul_le_mul'
      (moment_lower _ B R1 (by linarith) (moment ρ κ F a.2 g x bal key B)) (ENNReal.rpow_le_rpow
        ((tried ρ κ F a.2 g x bal B _ h1).trans (add_le_add_left (sim ρ κ F a g x w B) _)) p0))))))
  refine ENNReal.toReal_le_of_le_ofReal (by unfold odds; positivity) (all.trans_eq ?_)
  rw [ENNReal.ofReal_add (by positivity) (by unfold odds; positivity), ENNReal.ofReal_add o1 o2, ENNReal.ofReal_mul (exp_pos _).le, odds,
    ← ENNReal.ofReal_rpow_of_nonneg (add_nonneg ENNReal.toReal_nonneg o3) p0, ENNReal.ofReal_add ENNReal.toReal_nonneg o3, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
end RimeCapped.Levers.Reject
