import LargeTables.Statement.Programs.Joined
import LargeTables.Proof.Signer.All

/-! # The joined bound, and the bound in numbers -/
noncomputable section
namespace LargeTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine Frame
open LargeTables.Wire (translate)
open MoulinCores (bits smoothFactor)
open MoulinCores.Join (bits_pos bits_ofNat)
open MoulinTables (Row)

namespace Joining
variable {p : Profile}
theorem three_le (ok : p.Ok) : 3 ≤ p.dev.1 ∧ 3 ≤ p.dev.2 := by
  obtain ⟨a, b, c, d⟩ := ok.widths
  have n₁ : p.T₁ ≤ 256 := ((ok.panels 0).1 0).symm.trans_le ((card_le_univ _).trans ((Fintype.card_fin _).trans_le ok.sizes.1))
  have n₂ : p.T₂ ≤ 256 := ((ok.panels 0).2 0).symm.trans_le ((card_le_univ _).trans ((Fintype.card_fin _).trans_le ok.sizes.1))
  have m₁ : ((p.T₁ - p.f : ℕ) : ℝ) ≤ 256 := by exact_mod_cast (Nat.sub_le ..).trans n₁
  have m₂ : ((p.T₂ - p.f : ℕ) : ℝ) ≤ 256 := by exact_mod_cast (Nat.sub_le ..).trans n₂
  have s₁ : 0 ≤ Row.three.smooth₁ := by unfold Row.smooth₁; positivity
  have s₂ : 0 ≤ Row.three.smooth₂ := by unfold Row.smooth₂; positivity
  constructor
  · refine le_of_not_gt fun h => ?_
    have : p.dev.1 ^ 2 ≤ 9 := by nlinarith
    nlinarith [sq_nonneg p.dev.1]
  · refine le_of_not_gt fun h => ?_
    have : p.dev.2 ^ 2 ≤ 9 := by nlinarith
    nlinarith [sq_nonneg p.dev.2]
theorem game_same (C : Finset p.Party) (Q : ℕ) {A B : Adversary p (Bytes × Sig)} (e : A.Same B) : Pr (game C Q A) = Pr (game C Q B) :=
  MoulinCores.Hash.pr_same (Prog.Same.right _ fun _ => ((e.serve _ _).serve _ _).left _)
theorem factor_pos (dealer : Bool) : 0 < factor dealer := by
  have := bits_pos 14
  unfold factor; split <;> positivity
end Joining
open Joining

theorem joined_of (runs : ToRuns) (over' : OverRuns) (wire : Wire.Translates) (calls : Wire.TranslatorCalls) : Joined := by
  intro p F X d C C' Q dealer P N h h' n m J fit dev cap hN hP m' B
  obtain ⟨a₁, c₁, c₂⟩ := runs p F X C C' Q dealer (drawn d) P N h h' n m J hN hP
  obtain ⟨a₂, c₃⟩ := over' p F X C C' Q dealer (drawn d) _ h h' n m _ _ J c₁ c₂
  set A := toWire C C' Q X dealer (toRuns C C' X P)
  have a₃ := wire p F.rings C C' Q Unit (drawn d) (beside (pure ())) (fun _ => A) h h' m' J.profile J.frame.messages J.sets.1 J.sets.2 fun _ => c₃
  have c₄ := calls p F.rings C C' Q _ A h h' m' c₃
  have under : Under p.dev (drawn d) roundings (Real.exp (bits 88.4)) :=
    dev ▸ Signer.noise d fit (dev ▸ (three_le J.profile).1) (dev ▸ (three_le J.profile).2)
  have a₄ := ((Signer.shown p Unit C Q).1 (drawn d) roundings _ 1 (beside (pure ())) (pure ()) (fun _ => translate C Q C' A) under
    (by rw [ENNReal.ofReal_one]; exact RatioLe.refl _)).1
  have c₅ : B.Calls h (17 * m') m' := by
    simp only [B, reduced, Signer.Sampling.moving_eq]
    exact ⟨Signer.Sampling.calls_moving _ _ (fun _ _ _ => rfl) c₄.1, Signer.Sampling.calls_moving _ _ (fun _ _ _ => rfl) c₄.2.1,
      Signer.Sampling.calls_moving _ _ (fun _ _ _ => rfl) c₄.2.2⟩
  rw [game_same C Q (B := B) (by
    simp only [B, reduced, Signer.Sampling.moving_eq]; exact (Prog.Same.sample_pure () _).via _), one_mul, ← Real.exp_nat_mul] at a₄
  have a₅ := Signer.unforgeable' p C Q B h (17 * m') m' J.profile (J.sets.2 ▸ card_le_card J.sets.1) cap c₅
  refine ⟨c₅, a₁.trans ?_⟩
  have a₆ := a₃.trans (add_le_add (a₄.trans (mul_le_mul_of_nonneg_left a₅ (Real.exp_pos _).le)) le_rfl)
  have a₇ := a₂.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left a₆ (factor_pos dealer).le))
  simp only [Nat.cast_mul] at a₇
  rw [show F.top + 3 + 1 = F.top + 4 from rfl] at a₇
  linarith

end LargeTables.Run
