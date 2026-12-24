import Pingo.Game.Numbers
import Pingo.Game.Engine.Join
import Pingo.Game.Engine.Counts
import Pingo.Game.Ramp.Rows
import Pingo.Game.Stock
import Pingo.Scores.Main
import Pingo.Bound.MainSize
import Pingo.Bound.Main
import Pingo.Coin.Main
/-! The figures with no premise on the lack or the tail, for any chances `φ` and `ψ`. -/
noncomputable section
namespace Pingo.Game
open Finset Real
open Common Common.Threshold Coin JointTest

theorem sizedAt_of {φ} (k : KeyOnlyInNumbersAt φ) : Contents.SizedAt φ := by
  intro Γ C h some deal pass R A N hp hr hR hN y hy
  obtain ⟨x, hx, e⟩ := List.mem_map.1 (Bound.ranges.2.1 ▸ hp.row : Γ.row ∈ Bound.lines.map Prod.fst)
  obtain ⟨ρ, x⟩ := x
  obtain rfl : ρ = Γ.row := e
  obtain ⟨hl, ht⟩ := Scores.fromRotations Γ C hp.row hp.few hr
  obtain ⟨z1, z2⟩ := Bound.rowLack _ hx
  have t1 := Bound.rowTail _ hp.row
  have t0 : 0 ≤ Scores.rowTail Γ.row := by unfold Scores.rowTail; positivity
  have b118 : Glaze.Terms.bits 118 = 2⁻¹ ^ 118 := by
    unfold Glaze.Terms.bits; rw [Real.rpow_neg zero_le_two, inv_pow]; norm_cast
  have b352 : Glaze.Terms.bits 352 ≤ 1 / 2 ^ 350 := by
    unfold Glaze.Terms.bits
    rw [show (1 : ℝ) / 2 ^ 350 = 2 ^ (-350 : ℝ) by rw [Real.rpow_neg zero_le_two, one_div]; norm_cast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  rw [b118] at z2
  have within {a b : ℕ} (c : N.Capped a b) : N.Within (Γ.row, x) a b (Scores.rowZ Γ.row + 2⁻¹ ^ 118)
      (Scores.rowTail Γ.row + Γ.row.f * 2 ^ (-169.9 : ℝ)) := by
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := c
    have p : (0 : ℝ) < 2⁻¹ ^ 118 := by positivity
    refine ⟨c1, c2, c3, c4, c5, c6, c7, ⟨by linarith, le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) z2⟩,
      by positivity, add_le_add (t1.trans b352) le_rfl⟩
    exact_mod_cast c4
  have := k Γ C h some deal pass R _ _ A N x hx hp hR hN hl ht (max y (1 / 2 ^ 192)) (hy.trans (le_max_left _ _)) (le_max_right _ _)
  exact ⟨fun c => this.1 (within c), fun c => this.2 (within c)⟩

theorem figures_wholeAt {φ ψ} (u : Contents.WithEngineAt φ ψ) {Γ : Family} {κ : Arith Γ} {C A} {N : Budget} {R y : ℝ}
    (row : Γ.row ∈ rows) (few : #C ≤ Γ.row.f) (fit : κ.Fit) (hN : N.Covers A)
    (h : N.relayed.Figures Γ.row R (φ Γ C (relay C A)) y) : N.relayed.Figures Γ.row R (ψ Γ κ C A - 1 / 2 ^ 122) y := by
  have w := u Γ κ C A N row few fit hN
  have T : Γ.row.T ≤ 17 := (Coin.rowSizes.2 _ row).corrupt.2.2.2
  have e {a b : ℕ} (ha : a ≤ 17) (c : N.relayed.Capped a b) : N.engine κ C ≤ 1 / 2 ^ 122 :=
    Engine.engineAtCaps Γ κ C N fit c.1 (c.2.2.2.2.1.trans (Nat.mul_le_mul_right _ ha))
  exact ⟨fun c => by linarith [h.1 c, e (by omega) c], fun c => by linarith [h.2 c, e T c]⟩

theorem rampSizedAt_of {φ ψ} (u : Contents.WithEngineAt φ ψ) (s : Contents.SizedAt φ) (p : Scores.Printed) :
    Contents.RampSizedAt ψ := by
  intro _ ρ h shape C U some R N K row ramp hC hU rate Γ κ A fit hN B
  have pos : (K.deal ρ shape).toOuterMeasure {d | AllPass ρ d} ≠ 0 := fun z => by simp [z] at rate
  obtain ⟨proper, key⟩ := (Ramp.rampKey ρ h Scores.printed K shape C (7.2, 1.475) row
    ((Ramp.rampRows.1 ρ row ramp).2.2.1 _ (by norm_num) le_rfl (by norm_num) le_rfl)).2 U hC hU
  have hp := proper p.2.1 ((event_ne_zero_iff.1 pos).imp fun _ h => h.symm)
  have := s Γ C (K.handed shape U C) some (K.deal ρ shape) (AllPass ρ) R (relay C A) N.relayed hp p.2.2 rate
    (Engine.relayCounts Γ κ C A N hN) _ (key B).1
  have e : ((K.deal ρ shape).map fun d => (K.seen U d.1, d.2)).map (·.1) = (K.deal ρ shape).map fun d => K.seen U d.1 :=
    PMF.map_comp _ _ _
  exact figures_wholeAt u (Γ := Γ) row hp.few fit hN (e ▸ this)

theorem stockSizedAt_of {φ ψ} (u : Contents.WithEngineAt φ ψ) (s : Contents.SizedAt φ) (p : Scores.Printed) :
    Contents.StockSizedAt ψ := by
  intro _ ρ h K C x some R N row few meet apart rate Γ κ A fit hN B
  have pos : K.deal.toOuterMeasure {d | AllPass ρ d} ≠ 0 := fun z => by simp [z] at rate
  obtain ⟨hp, same⟩ := stockKey.1 ρ h Scores.printed K C x row few p.2.1 meet apart ((event_ne_zero_iff.1 pos).imp fun _ h => h.symm)
  have := s Γ C (ownParts Γ C ()) some K.deal (AllPass ρ) R (relay C A) N.relayed hp p.2.2 rate
    (Engine.relayCounts Γ κ C A N hN) _ ((JointTest.ends _ B).1 _)
  refine figures_wholeAt u (Γ := Γ) row few fit hN (Eq.mp (congrArg _ ?_) this)
  exact congrArg₂ _ (same _) (congrArg (World.rom.stmsis65 <| solving · B) (PMF.map_comp _ _ _))

/-! At the chances that count at approval. -/
theorem atApproval : Contents.WithEngineAt forgery fun _ κ => κ.forgery := Engine.withEngine
theorem sized_of (k : KeyOnlyInNumbers) : Sized := sizedAt_of (φ := forgery) k
theorem figures_whole {Γ : Family} {κ : Arith Γ} {C A} {N : Budget} {R y : ℝ} (row : Γ.row ∈ rows) (few : #C ≤ Γ.row.f) (fit : κ.Fit)
    (hN : N.Covers A) (h : N.relayed.Figures Γ.row R (forgery Γ C (relay C A)) y) :
    N.relayed.Figures Γ.row R (κ.forgery C A - 1 / 2 ^ 122) y := figures_wholeAt atApproval row few fit hN h
theorem rampSized_of (s : Sized) (p : Scores.Printed) : RampSized := rampSizedAt_of atApproval s p
theorem stockSized_of (s : Sized) (p : Scores.Printed) : StockSized := stockSizedAt_of atApproval s p
end Pingo.Game
