import LowerBounds.Trapdoor.Sharp.Main
import LowerBounds.Trapdoor.Mldsa.Witness.Whole
import LowerBounds.Trapdoor.Middle.Witness.Bound
/-! # The further premise can be met, and the entropy of signatures is needed

The middle statement that holds the child's whole proof also meets the premise on strong forgery, so at ML-DSA-65 all
premises of the sharper bound hold together. With a signer whose signature is fixed, the same design breaks the count at
`κ = 10`. -/
noncomputable section
namespace LowerBounds.Trapdoor.Sharp.Witness
open Classical Function Middle Mldsa
open Common hiding ind ind_le_one
open scoped ENNReal

theorem strong_le {Γ : Scheme} {Pf Pf₂ Salt : Type} [Fintype Salt] [Nonempty Salt] [Nonempty Pf] [Nonempty Pf₂]
    (ρ₁ : Room Γ Unit Pf Salt) (ρ₂ : Room Γ (Mid ((Mldsa.Witness.never Pf).changed ρ₁) Unit Pf) Pf₂ Unit) (hs : Signs Γ (1 / 16)) : (Mldsa.Witness.never Pf).snd (fun _ => False) (B₁ (Mldsa.Witness.D₁ ρ₁ ρ₂)) +
    Γ.suf Env.closed (B₂ (Mldsa.Witness.D₁ ρ₁ ρ₂)) ≤ 1 / (2 * 4) := by
  have a1 : (Mldsa.Witness.never Pf).snd (fun _ => False) (B₁ (Mldsa.Witness.D₁ ρ₁ ρ₂)) = 0 := by
    rw [snd_eq]; simp [ind, ex_const]
  have fin : ∀ {a : ℝ≥0∞}, a ≤ 0 + ENNReal.ofReal (1 / 16) + ENNReal.ofReal (1 / 16) → a.toReal ≤ 1 / (2 * 4) := fun h => by
    refine (ENNReal.toReal_mono (by finiteness) h).trans ?_
    rw [zero_add, ← ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.toReal_ofReal (by norm_num)]; norm_num
  rw [a1, zero_add]
  refine (suf_oneRequest _ _ _).trans_le (fin ((ex_le_on _ fun k₁ hk₁ => ?_).trans (ex_const _ _).le))
  simp only [ex_bind, ex_map, ex_pure, distr_ret']
  refine (ex_le_on _ fun k₂ hk₂ => (ex_mono _ fun r => ?_).trans (ex_const _ _).le).trans (ex_const _ _).le
  refine Mldsa.Witness.ex_sign hs hk₁ _ _ (ex_le_one _ fun _ => ex_le_one _ fun _ => ex_le_one _ fun _ => ind_mul_le _ _)
    fun σ hσ => ?_
  simp only [above, signed, ex_map, ex_pure]
  refine Mldsa.Witness.ex_sign hs hk₂ _ _ (ex_le_one _ fun _ => ind_mul_le _ _) fun τ _ => ?_
  refine ((congrArg (ex · _) (distr_ret' ((), ρ₁.join r σ))).trans ((ex_pure _ _).trans ?_)).le
  rw [ind_false (by simp [Room.spell, ρ₁.fits _ _ r σ hσ]), zero_mul]

/-- **Witness.** At ML-DSA-65 under the zero matrix, any rooms, and so those of `Mldsa.Witness.whole_meets`, meet the
further premise. -/
theorem strong_meets (H : Bytes → Out) (full : Bool) {Pf Pf₂ Salt : Type} [Fintype Salt] [Nonempty Salt] [Nonempty Pf]
    [Nonempty Pf₂] (ρ₁ : Room (mldsa H (fun _ => 0) full 1024) Unit Pf Salt)
    (ρ₂ : Room (mldsa H (fun _ => 0) full 1024) (Mid ((Mldsa.Witness.never Pf).changed ρ₁) Unit Pf) Pf₂ Unit) :
    (Mldsa.Witness.never Pf).snd (fun _ => False) (B₁ (Mldsa.Witness.D₁ ρ₁ ρ₂)) +
      (mldsa H (fun _ => 0) full 1024).suf Env.closed (B₂ (Mldsa.Witness.D₁ ρ₁ ρ₂)) ≤ 1 / (2 * 4) := by
  have g : GivesUp H (fun _ => 0) 1024 (1 / 16) := fun rho s hs msg =>
    (Mldsa.Witness.givesUp_1024 H rho s hs msg).trans (by norm_num)
  exact strong_le ρ₁ ρ₂ (signs_claim H _ full 1024 _ g)

open Middle.Witness in
/-- **Control.** Under a signer with one fixed signature, the bound of `MiddleGame` at `κ = 10` fails. -/
theorem spread_needed : ¬ innerWin (Mldsa.Witness.D₁ (room 1) (Whole.room₂ 1)) (fun _ => False) (unbounded _) ≤
    (Mldsa.Witness.never (Salt 1 × Bool)).snd (fun _ => False) (B₁ (Mldsa.Witness.D₁ (room 1) (Whole.room₂ 1))) +
    toy.suf Env.closed (B₂ (Mldsa.Witness.D₁ (room 1) (Whole.room₂ 1))) +
    (Fintype.card (Salt 1 × Bool) + 1) * (2 ^ (-(10 : ℝ)) / Fintype.card (Salt 1)) := by
  have hs : Signs toy (1 / 16) := fun k hk m => ⟨(toy_signs k hk m).1.trans (by norm_num), (toy_signs k hk m).2⟩
  have a := strong_le (room 1) (Whole.room₂ 1) hs
  have h := Mldsa.Witness.hard (room 1) (Whole.room₂ 1) hs
  have f := unbounded_forges hs (Mldsa.Witness.takes (room 1) (Whole.room₂ 1)) le_rfl
  have c : ((Fintype.card (Salt 1 × Bool) : ℝ) + 1) * (2 ^ (-(10 : ℝ)) / Fintype.card (Salt 1)) ≤ 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]; simp; norm_num
  rcases Mldsa.Witness.proves (room 1) (Whole.room₂ 1) (unbounded _) (fun _ _ _ _ _ c => by cases c <;> trivial)
    (by linarith) with w | w | ⟨i, -⟩
  · intro n; linarith
  · linarith [middle_le hs (Mldsa.Witness.D₂ (room 1) (Whole.room₂ 1)), h.2.1]
  · exact i.elim

end LowerBounds.Trapdoor.Sharp.Witness
