import MoulinUnaided.Carries.Proof.Honest.CtlCore
import MoulinUnaided.Carries.Proof.Honest.CtlJoin
import MoulinUnaided.Proof.EngineWitness.CtlLong
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Ctl
open Classical Finset
open scoped ENNReal
namespace Long

theorem long_testsC (hO : OwnRC) {D : Scene four} {τ : Tape four} {c : Coin3} (h : LastC D 0 τ c (longRing D)) :
    D.E1 ∧ (∀ r, D.Ω r = τ.os r + τ.w (.lk r) + 0) ∧
    D.Binds D.t.old D.T (challenge c) D.V (D.answer (challenge c)) ∧ (∀ e, D.err (challenge c) D.V (D.answer (challenge c)) (.cl e) = 0) ∧
    ∀ r, size (D.answer (challenge c) (.lk r)) ≤ 27 * 2 ^ 45 * D.T ∧
      size (D.err (challenge c) D.V (D.answer (challenge c)) (.ko r)) ≤ 27 * 2 ^ 45 * D.T := by
  have calm : Calmly D (challenge c) (longRing D) (onLk 0) :=
    ⟨fun _ _ => ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl, fun _ => rfl⟩, fun _ => slip_plain _ ⟨nofun, nofun⟩ ⟨rfl, rfl⟩,
      fun _ => slip_plain _ ⟨nofun, nofun⟩ ⟨rfl, rfl⟩⟩
  have z0 : size (0 : O) ≤ 27 * 2 ^ 45 := (size_eq_zero.2 rfl).trans_le (Nat.zero_le _)
  obtain ⟨ans, ko⟩ := h.answer hO calm fun r => ⟨z0, 0, z0, by
    have e : slip D (challenge c) (longRing D) (onLk 0) (.ko r) =
        0 + challenge c * 0 - (D.V (.kb r) * 0 + D.V (.ka r) * 0 + Γ • (0 : O)) := rfl
    rw [e]; simp only [mul_zero, smul_zero, add_zero, sub_zero]; exact Cong.refl _ _⟩
  obtain ⟨t14, hΩ⟩ := h.t14 hO fun _ => rfl
  refine ⟨t14, fun r => (hΩ r).trans (add_zero _).symm, h.binds hO calm ans rfl
    (fun _ _ => slip_plain _ ⟨nofun, nofun⟩ ⟨rfl, rfl⟩) (slip_plain _ ⟨nofun, nofun⟩ ⟨rfl, rfl⟩),
    h.claims hO ans fun e => ?_, ko⟩
  have e1 : slip D (challenge c) (longRing D) (onLk 0) (.cl e) = 0 + challenge c * ((if e.val < 12 then D.Ξ e 0 vb 0 0 else 0) - 0 -
      if e.val < 12 then D.Ξ e 0 (shownSide (longRing D)) 0 0 else 0) -
      (D.Ξ e (fun g => -D.hide (onLk 0) (g.castAdd 36)) (D.secret (onLk 0)) 0 0 - D.hide (onLk 0) (e.natAdd 6)) := rfl
  rw [e1, shownSide_long, secret_onLk]
  simp only [hide_onLk, neg_zero, sub_zero, sub_self, mul_zero, add_zero, zero_sub]
  rw [show (fun _ : Fin 6 => (0 : O)) = 0 from rfl, Ξ_zero, neg_zero]
  exact Cong.refl _ _
theorem needed_longC (hG : GivenC) (proj : Bool) : NeededC (if proj then .e2 else .e6) (1 / 2) := by
  obtain ⟨s, hs, hB, hl⟩ := exists_string
  have hX := long_mild proj
  refine needed_ofC hG hX hs hB hl fun τ k hτ hgo => ⟨?_, Plot.lost_longC fun _ _ =>
    show (if (0 : Fin 1) = 0 then big else 0) = big from if_pos rfl⟩
  have last := Plot.lastC hG hX hs hτ hgo
  have hΔ : (longPlot proj).diffC τ k s = longRing ((longPlot proj).endC τ k s) := by
    funext f
    rcases f with l | _ | _ | _ | _ | _ | _ | _
    · cases l with
      | cl e =>
        have a := (longPlot proj).alikeC 0 τ k (first s) 6 (by norm_num)
        exact if_ctx_congr Iff.rfl (fun he => Ξ_bridge_congr a.t a.L (a.c1 le_rfl) (a.c2 le_rfl).1 he _ _ _ _) fun _ => rfl
      | _ => rfl
    all_goals rfl
  rw [hΔ] at last
  obtain ⟨t14, hΩ, binds, claims, ko⟩ := long_testsC hG.own last
  have hq (b : ℕ) : ∀ p ∈ (first s).pairs, Cong Q ((first s).quad p 0) ((0 : Fin 192 → O) p) ∧
      size ((0 : Fin 192 → O) p) ≤ b := fun p _ =>
    ⟨by rw [quad_zero]; exact Cong.refl _ _, (size_eq_zero.2 rfl).trans_le (Nat.zero_le _)⟩
  refine Plot.fineC hG hX hs hτ hgo (.inr t14) ?_ ⟨.inr binds, .inr claims, .inr ko⟩ ?_
    (.inr (Plot.t20C hG hX hs hτ hgo (ω := 0) (μ := 0) (κ := 0) (δ := 0) hΩ (hq _) (by rw [sub_self]; exact hq _) ?_
      fun e he => ?_))
  · cases proj
    · exact .inr (last.two ▸ last.t16 hG.own)
    · exact .inl rfl
  · cases proj
    · exact .inl rfl
    · refine .inr (last.t19 hG.own fun e he => ?_)
      obtain ⟨-, ft, fL, f1, -⟩ := (longPlot true).fixedC 0 τ k (first s)
      have hp := proj_congr (D := (longPlot true).endC τ k s) (D' := (longPlot true).s2C 0 τ k (first s)) ft fL f1
      show co (if e.val < 12 then _ else 0) 0 ≡ _ [ZMOD _]
      rw [if_pos he, co_Ξ_bridge _ he, hp]; rfl
  · exact elim_nil fun y : Fin 192 × Cell => cell 0 y.2
  · rw [hΔ]
    have e0 : (fun l : Fin 3 => k.2.1.2 l (.inr 0) * (longPlot proj).ε) = 0 := funext fun _ => mul_zero _
    rw [e0, Half.nth_nil, ZMod.val_zero, Nat.cast_zero, ite_self, add_zero, Ξ_zero]
    show co (if e.val < 12 then _ else 0) 0 ≡ _ [ZMOD _]
    rw [if_neg (by omega)]
end Long

open MoulinUnaided.Engine.Witness.Ctl.Long in
theorem needed_t16C (hG : GivenC) : NeededC .e2 (1 / 2) := needed_longC hG true
open MoulinUnaided.Engine.Witness.Ctl.Long in
theorem needed_t19C (hG : GivenC) : NeededC .e6 (1 / 2) := needed_longC hG false
end MoulinUnaided.Engine.Witness.Ctl
