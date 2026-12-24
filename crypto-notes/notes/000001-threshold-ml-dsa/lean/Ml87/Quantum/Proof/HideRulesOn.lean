import Ml87.Quantum.Proof.HideRulesBase
import Common.Prog
import Common.Oracle
-- A copy of `Quantum.Proof.HideRulesOn` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Hide for the player of an adversary, from the game of trees -/
noncomputable section
namespace Quantum.Hiding
open Classical Common

theorem hidden_nonneg {Q X Z : Type} {R : Q → Type} {Y : X → Type} {V : Z → Type} {C : Hide.Host R Y V} {μ : ℝ}
    (h : Hide.Hidden C μ) : 0 ≤ μ :=
  le_trans ENNReal.toReal_nonneg (h (.ret none))

theorem sqrt_four_mul (x : ℝ) : √(4 * x) = 2 * √x := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num [show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]

theorem hideOn_of (g : GameHide) (ln : LinearNear) : HideOn := by
  intro Q α R A o stem j q d h μ hA D Z V C out ok hstem hid b
  have hμ := hidden_nonneg hid
  have key := g Q Q α R R A.S ((A.tree ()).play o) A.start stem j q d h μ hA.1 ((caps_play (hA.2 ())).congr_mark fun c => by cases c <;> rfl) Z V C out ok
    hstem hid b
  rw [shadow_play] at key
  have := ln _ _ _ _ (add_nonneg ENNReal.toReal_nonneg (by positivity)) (by positivity) key
  rwa [sqrt_four_mul] at this

theorem hidePlayer_of (hOn : HideOn) : HidePlayer := by
  intro Q α R A o j q d h μ hA Z V C out ok hid
  exact hOn Q α R A o id j q d h μ ⟨hA.1, fun i => (hA.2 i).mono (fun f hf => plain_stems hf) le_rfl le_rfl le_rfl⟩
    Z V C out ok (fun _ _ => rfl) hid true

theorem hideStems_of (hOn : HideOn) : HideStems := by
  intro Q α R A o stem j q d h μ hA
  exact ⟨fun Z V C out ok hs hid => hOn Q α R A o stem j q d h μ hA Z V C out ok hs hid true,
    fun Z V C out ok hs hid => hOn Q α R A o stem j q d h μ hA Z V C out ok hs hid false⟩

theorem sqrt_split {a μ : ℝ} (ha : 0 ≤ a) : 2 * √a * √μ = 2 * √(a * μ) := by
  rw [mul_assoc, ← Real.sqrt_mul ha]

theorem sdRules_of (hOn : HideOn) : FlaggedHide := by
  intro Q α R A o β j q d h hA
  have hs := hideStems_of hOn (Bool × Q) α (fun c => R c.2) A (Tell.asks o) (Prod.map id β) j q d h
  have res : Tell.Resists o (A.shadow ()) (2 * √(j * d * q)) h β := by
    refine ⟨by positivity, by positivity, fun μ hμ => ?_⟩
    rw [sqrt_split (by positivity)]
    exact (hs μ hA).1
  refine ⟨res, res, fun μ hμ => ?_⟩
  rw [sqrt_split (by positivity)]
  exact (hs μ hA).2
end Quantum.Hiding
