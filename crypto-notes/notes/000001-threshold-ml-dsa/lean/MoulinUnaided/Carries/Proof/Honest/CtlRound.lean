import MoulinUnaided.Carries.Proof.Honest.CtlJoin
import MoulinUnaided.Carries.Proof.Honest.CtlRoundAns
import MoulinUnaided.Proof.EngineWitness.CtlRound
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Ctl
open Classical Finset
attribute [local irreducible] size rounded cen cut pos onCo poly
open MoulinUnaided.Engine.Witness.Ctl.Round

theorem needed_koC (hG : GivenC) : NeededC .ko (1 / 2 ^ 33) := by
  obtain ⟨s, hs⟩ := exists_special
  refine needed_atC hG mild hs.rings hs.binding (.inr ⟨rfl, rfl, hs.long⟩) fun τ k hτ hk hgo => ?_
  have h := Plot.lastC hG mild hs.rings hτ hgo
  obtain ⟨es, -, eL, -⟩ := plot.fixedC 0 τ k (first s)
  set D := plot.endC τ k s with hD
  set Δ := plot.diffC τ k s with hΔ
  have ha : ∀ i, D.s.a i = if i = 0 then 2 else 0 := by rw [es]; exact hs.a
  have hko (r : Fin 1) : Δ (.line (.ko r)) = Γ • rounded Γ (cen QK (τ.sentC D 0 (challenge k.2.2) (.line (.ko r)))) + rem -
      τ.sentC D 0 (challenge k.2.2) (.line (.ko r)) := by
    rw [← plot.mine_eqC 0 τ k (first s) (.line (.ko r))]; rfl
  have htau (r : Fin 1) : Δ (.tau (.ko r)) = Γ • rounded Γ (cen QK (τ.sentC D 0 (challenge k.2.2) (.tau (.ko r)))) + Round.off -
      τ.sentC D 0 (challenge k.2.2) (.tau (.ko r)) := by
    rw [← plot.mine_eqC 0 τ k (first s) (.tau (.ko r))]; rfl
  have hcl (e : Fin 36) : Δ (.line (.cl e)) = D.Ξ e 0 0 0 μ := by
    have a := plot.alikeC 0 τ k (first s) 6 (by simp)
    exact Ξ_lk_congr a.s a.L (a.c2 le_rfl).2 e μ
  have hc : Calmly D (challenge k.2.2) Δ (onLk fun _ => challenge k.2.2) :=
    ⟨fun _ _ => ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl, fun _ => rfl⟩, fun _ => slip_plain _ (by simp) ⟨rfl, rfl⟩,
      fun _ => slip_plain _ (by simp) ⟨rfl, rfl⟩⟩
  obtain ⟨t14, hΩ⟩ := t14_koC hG.own h hko
  have hans := answer_koC hG.own h hko (sign_gamma hk) (by rw [es]; exact hs.ka) (fun _ => rfl) htau hc
  have hΩ' (r : Fin 1) : D.Ω r = τ.os r + τ.w (.lk r) + (0 : Fin 1 → O) r := (hΩ r).trans (add_zero _).symm
  have hκ : ∀ p ∈ (first s).pairs, Cong Q ((first s).quad p 0) ((0 : Fin 192 → O) p) ∧ size ((0 : Fin 192 → O) p) ≤ 2 ^ 90 :=
    fun p _ => ⟨by rw [quad_four rfl hs.a, Pi.zero_apply, smul_zero]; exact Cong.refl _ _, by rw [Pi.zero_apply, size_eq_zero.2 rfl]; norm_num⟩
  refine ⟨Plot.fineC hG mild hs.rings hτ hgo (.inr t14) (.inr ?_) ⟨.inr ?_, .inr ?_, .inl rfl⟩ (.inr ?_) (.inr ?_),
    Plot.lost_movedC mild (δ := gone) (Plot.total_eqC hG mild hs.rings hτ hgo hΩ' hκ rfl)
      (by rw [show plot.ε = 0 from rfl, add_zero]; exact cell_gone)⟩
  · exact h.two ▸ h.t16 hG.own
  · exact h.binds hG.own hc hans rfl (fun _ _ => slip_plain _ (by simp) ⟨rfl, rfl⟩) (slip_plain _ (by simp) ⟨rfl, rfl⟩)
  · exact h.claims hG.own hans fun e => slip_cl (In_gamma _) e rfl (fun _ => rfl)
      (funext fun x => by cases x <;> rfl) (hcl e) fun p => by
        rw [quad_four eL ha, quad_four eL ha, μ, mul_smul_comm, mul_one]; exact Cong.refl _ _
  · refine h.t19 hG.own (dpr := 0) fun e he => ?_
    rw [hcl, Ξ_bridge D he, co_zero]
    simp [nth, Int.ModEq]
  · refine Plot.t20C hG mild hs.rings hτ hgo (μ := μ) (δ := gone) hΩ' hκ (fun p _ => ⟨by
      rw [quad_four rfl hs.a, Pi.sub_apply, Pi.zero_apply, zero_sub, μ, smul_neg, gone, neg_smul]; exact Cong.refl _ _,
        size_gone p⟩) rfl
      fun e _ => ?_
    rw [← hΔ, ← hD, hcl]
    simp [nth, plot, Int.ModEq]
end MoulinUnaided.Engine.Witness.Ctl
