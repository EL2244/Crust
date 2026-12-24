import MoulinUnaided.Carries.Proof.Honest.CtlEasyCore
import MoulinUnaided.Carries.Proof.Honest.CtlJoin
import MoulinUnaided.Proof.EngineWitness.CtlEasy
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Ctl
open Classical Finset
open scoped ENNReal
attribute [local irreducible] Z co poly strand
open MoulinUnaided.Engine.Witness.Ctl.Easy

theorem needed_easyC (hG : GivenC) (cl ck : Bool) {n : Test} {s : Crs four} (hs : s.Rings) (hB : s.Binding)
    (hl : long false s ≤ 1 / 8) (hck : ck → cl ∧ s.cb = 0 ∧ s.cm = 1) (h20 : n = .e7 ∨ cl)
    (hcl : n = .claims ∨ cl = ck) (hb : n = .binds ∨ ck = false) : NeededC n (1 / 2) := by
  have hX := easy_mild cl ck
  refine needed_ofC hG hX hs hB hl fun τ k hτ hgo => ?_
  have last := Plot.lastC hG hX hs hτ hgo
  have fix := (easyPlot cl ck).fixedC 0 τ k (first s)
  have hΔ : (easyPlot cl ck).diffC τ k s = easyRing cl ck ((easyPlot cl ck).endC τ k s) (challenge k.2.2) := by
    funext f
    exact easyRing_congr cl ck f (fun h => (((easyPlot cl ck).alikeC 0 τ k (first s) _ (step_cases f)).c2 h).1)
      fun h => if_pos h
  rw [hΔ] at last
  obtain ⟨t14, hΩ, t19, binds, claims, ko⟩ := easy_testsC hG.own cl ck last (fix.1 ▸ hck)
  have hκ (w : Fin 1 → O) (hw : w = 0) (p : Fin 192) : Cong Q ((first s).quad p w) ((0 : Fin 192 → O) p) := by
    rw [hw, quad_zero]; exact Cong.refl _ _
  have h0 (b : ℕ) (p : Fin 192) : size ((0 : Fin 192 → O) p) ≤ b := (size_eq_zero.2 rfl).trans_le (Nat.zero_le _)
  have hmove : (easyPlot cl ck).move =
      Sum.elim (fun _ => 0) fun y => cell ((0 : Fin 192 → O) y.1) y.2 - cell ((0 : Fin 192 → O) y.1) y.2 := move_zero
  refine ⟨Plot.fineC hG hX hs hτ hgo (.inr t14) (.inr (last.two ▸ last.t16 hG.own))
    ⟨hb.imp_right binds, hcl.imp_right claims, .inr ko⟩ (.inr t19) (h20.imp_right fun hc =>
      Plot.t20C hG hX hs hτ hgo (μ := 0) hΩ (fun p _ => ⟨hκ _ rfl p, h0 _ p⟩) (fun p _ => ⟨hκ _ (sub_self _) p, h0 _ p⟩)
        hmove fun e he => ?_), Plot.lost_movedC hX (δ := 0) (Plot.total_eqC hG hX hs hτ hgo hΩ
          (fun p _ => ⟨hκ _ rfl p, h0 _ p⟩) hmove) (by rw [Pi.zero_apply, cell_zero, zero_add]; exact one_ne_zero)⟩
  · rw [hΔ, Ξ_zero, co_zero, zero_add]
    show co (if cl then (Easy.lp _ e : O) else 0) 0 ≡ _ [ZMOD _]
    rw [if_pos hc, co_lp, Easy.lp, fix.2.2.2.2.1]
    by_cases h4 : (e.val - 12) % 8 = 0
    · rw [if_pos ⟨he, h4⟩, if_pos h4]; rfl
    · rw [if_neg fun h => h4 h.2, if_neg h4]; rfl

theorem needed_t20C (hG : GivenC) : NeededC .e7 (1 / 2) := by
  obtain ⟨s, hs, hB, hl⟩ := exists_string
  exact needed_easyC hG false false hs hB hl nofun (.inl rfl) (.inr rfl) (.inr rfl)
theorem needed_claimsC (hG : GivenC) : NeededC .claims (1 / 2) := by
  obtain ⟨s, hs, hB, hl⟩ := exists_string
  exact needed_easyC hG true false hs hB hl nofun (.inr rfl) (.inl rfl) (.inr rfl)
theorem needed_bindsC (hG : GivenC) : NeededC .binds (1 / 2) := by
  obtain ⟨s, hs, hB, hl⟩ := exists_string
  exact needed_easyC hG true true (s := { s with cb := 0, cm := 1 }) hs hB hl (fun _ => ⟨rfl, rfl, rfl⟩) (.inr rfl)
    (.inr rfl) (.inl rfl)
end MoulinUnaided.Engine.Witness.Ctl
