import MoulinHelped.Witness.PackedControls.GameCoverRealPay
import MoulinHelped.Witness.PackedControls.Walk
open MoulinMajority MoulinHelped.Ablation
noncomputable section
namespace MoulinHelped.Packed.Ablation.Game.Cover
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Packed.Ablation.Walk (hon num runC γC pC oC ridC histK hubBuild buildS saidC WorldAt)

variable {T : Table Gc} {δ : Party Gc → ℕ → Pair}

theorem hδ0 (δ : Party Gc → ℕ → Pair) : ∀ i ∈ hon tc, i ∉ tc.rounders → dRound δ i = 0 := fun i _ hi => by simp [dRound, hi]

theorem pay_real (hun : ¬ Unlucky tc (values tc (pointsOf tc (oT bareCopy T δ))))
    (h0 : ∀ e < Packed.roots tc, (pointsOf tc (oT bareCopy T δ) false bad (rest tc false + e)).1 ≠ 0) {w₀ : World Gc}
    (hw : WorldAt bareCopy Task.plan tc T (γT T δ) (pT T δ) (dRound δ) 17 w₀) :
    payc (guessC bareCopy (histT T δ)) (sEnd (T := T) (δ := δ) w₀ (ended tc (γT T δ))) = 1 := by
  obtain ⟨T17, S, hgo⟩ := true17 hun
  set τ := firstTold (ysOf tc (γT T δ))
  set X := (outs tc (γT T δ)).shared (.noise τ) 0
  have hown : ∀ j ∈ three, w₀.own (keptT T δ j) = oT bareCopy T δ j := fun j hj => by
    rw [Witness.own_eq_ownT (T := T) (by rw [keptT_rid]; simpa using hw.tables (by omega)), ownT_kept,
      Walk.ownT_runC tcPack (hδ0 δ) (three_hon hj) (by omega), oT, Walk.oC_eq]
  have hout : ∀ j ∈ three, (outOf w₀ (keptT T δ j) (ended tc (γT T δ)) 0) (.noise τ) 0 =
      ((eval tc j (oT bareCopy T δ j) X, 0) : Twin) := fun j hj => by
    simp only [outOf, keptT_seat, hown j hj, Pi.add_apply, Pi.zero_apply, add_zero]
    rw [Pi.single_apply, if_neg (by simp)]
    simp [ended, X]
  have hent : ∀ j ∈ three, (((sEnd (T := T) (δ := δ) w₀ (ended tc (γT T δ))).1 j).elim 0 fun o => o (.noise τ) 0) =
      ((eval tc j (oT bareCopy T δ j) X, 0) : Twin) := fun j hj => by
    rcases three_cases j hj with rfl | rfl | rfl
    · simp only [sEnd, stAt, Function.update_apply, show s0 ≠ s2 by decide, show s0 ≠ s1 by decide, if_false, if_true,
        Option.elim]
      exact hout s0 hj
    · simp only [sEnd, stAt, Function.update_apply, show s1 ≠ s2 by decide, if_false, if_true, Option.elim]
      exact hout s1 hj
    · simp only [sEnd, stAt, Function.update_apply, if_true, Option.elim]
      exact hout s2 hj
  have hsome : ∀ j ∈ three, ((sEnd (T := T) (δ := δ) w₀ (ended tc (γT T δ))).1 j).isSome := fun j hj => by
    rcases three_cases j hj with rfl | rfl | rfl <;> simp only [sEnd, stAt, Function.update_apply] <;> split_ifs <;> rfl
  have hthr : through3 (sEnd (T := T) (δ := δ) w₀ (ended tc (γT T δ))).1 (.noise τ) = X (values tc (pointsOf tc (oT bareCopy T δ))) := by
    unfold through3
    rw [show through Gc.point three (fun j => ((sEnd (T := T) (δ := δ) w₀ (ended tc (γT T δ))).1 j).elim 0
        fun o => o (.noise τ) 0) 0 = through Gc.point three (fun j => ((eval tc j (oT bareCopy T δ j) X, 0) : Twin)) 0 from
      sum_congr rfl fun j hj => by congr 1; exact hent j hj]
    exact held_three T17 (by omega) X (S.outs _ _)
  rw [guess_true hun h0]
  simp only [payc]
  rw [if_pos ⟨rfl, hsome, hthr⟩]

theorem hon_len : (hon tc).length = 4 := by
  unfold Walk.hon; rw [Finset.length_sort]; decide
theorem hon_ne : hon tc ≠ [] := fun h => by have := hon_len; rw [h] at this; simp at this

theorem copyPays : CopyPaysC (hubCov bareCopy) (Bad bareCopy) := fun T δ hb => by
  have hun : ¬ Unlucky tc (values tc (pointsOf tc (oT bareCopy T δ))) := fun h => hb (.inl h)
  have h0 : ∀ e < Packed.roots tc, (pointsOf tc (oT bareCopy T δ) false bad (rest tc false + e)).1 ≠ 0 :=
    fun e he h => hb (.inr (.inl ⟨e, he, h⟩))
  obtain ⟨-, -, hgo⟩ := true17 hun
  obtain ⟨w₀, hw, hlaw⟩ := Walk.walk17 bareCopy Gc tc Task.plan Uc (μR T δ) rc T Kc (dRound δ) 0
    (bareGives tc) 0 (finC bareCopy) sc okc tcPack hon_ne (by rw [hon_len]; rfl) cap_tc names_rc quiet_rc (gvAlike_bare tc)
    (bad_round δ) (hδ0 δ) (fun w hw => fixedC_table w hw) (fun w a hr hd => fixedC_dith w a hr hd)
    (fun j s' => by rw [fixedC_takes]; rfl) hgo
  obtain ⟨w₃, hl⟩ := law_real hgo hw
  have hlaw' : lawWith (Game.stepC (memberG true false) true Task.plan (μR T δ)) (hubCov bareCopy)
      (World.empty, sc) = PMF.pure (guessC bareCopy (histT T δ), (w₃, sEnd (T := T) (δ := δ) w₀ (ended tc (γT T δ)))) :=
    hlaw.trans hl
  unfold worthAt Game.worthC Hop.val
  rw [hlaw']
  simp only [avg, PMF.pure_apply]
  rw [tsum_eq_single (guessC bareCopy (histT T δ), (w₃, sEnd (T := T) (δ := δ) w₀ (ended tc (γT T δ))))
    (fun b hb => by simp [hb])]
  simp only [if_true, one_mul]
  exact pay_real hun h0 hw
end MoulinHelped.Packed.Ablation.Game.Cover
