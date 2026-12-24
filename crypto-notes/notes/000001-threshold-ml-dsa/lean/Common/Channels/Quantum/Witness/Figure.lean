import Common.Channels.Quantum.Statement
import Common.Channels.Witness.Budget
import Mathlib.Analysis.Real.Pi.Bounds
/-! # The sizes of the figure can be met, the figure is tight there, and a call of `G` needs both private calls -/
noncomputable section
namespace Common.Channels.Quantum.Witness
open Common.Threshold Common.Channels.Witness
set_option exponentiation.threshold 1024

/-- Rounds of 256 parties on check shares of one bit. -/
@[reducible] def wideRounds : Rounds ℕ where
  Pl := Unit
  Cx := Unit
  V := ZMod 2
  D := ZMod 2
  ctx := id
  watchers _ := ∅
  N := 256
/-- Tags of 256 bits, and openings and fingerprints of 512 bits. -/
@[reducible] def wideSuite : Suite wideRounds where
  KN := Unit
  W := ZMod 2
  Dig := Unit
  K := Unit
  Tag := Fin 256 → Bool
  Rnd := Fin 512 → Bool
  Fp := Fin 512 → Bool
  keyOf := id
  enc := id
  dec := some
  dec_enc _ := rfl
  digest _ := ()
  F _ _ := (0, 0, default)
theorem card_bits (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
/-- The suite has the sizes of `Figure`. At `2^64` steps of 256 acts and `2^140` quantum calls in as many layers, the root term
equals `2^-115`, and the added terms pass `2^-88`. So no bound below `2^-115` holds for the first, and none at `2^-88` for
the second. -/
def Tight : Prop := (Fintype.card wideSuite.Tag = 2 ^ 256 ∧ Fintype.card wideSuite.Rnd = 2 ^ 512 ∧
    Fintype.card wideSuite.Fp = 2 ^ 512) ∧
  root (τ := plainTypes) wideSuite (2 ^ 64) (2 ^ 140) (2 ^ 140) 0 256 = 1 / 2 ^ 115 ∧
  1 / 2 ^ 88 < extra (τ := plainTypes) wideSuite (2 ^ 64) (2 ^ 140) (2 ^ 140) 0 256
theorem tight : Tight := by
  refine ⟨⟨card_bits _, card_bits _, card_bits _⟩, ?_, ?_⟩
  · simp only [root, Gains.quantum, gameCalls, card_bits]
    push_cast
    rw [(Real.sqrt_eq_iff_mul_self_eq (y := 1 / 2 ^ 116) (by positivity) (by positivity)).2 (by norm_num)]
    norm_num
  · simp only [extra, Gains.quantum, gameCalls, card_bits]
    push_cast
    have pi : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    refine lt_add_of_lt_of_nonneg (lt_add_of_nonneg_of_lt (by positivity) ?_) (by positivity)
    rw [lt_div_iff₀ (by positivity)]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right pi (by positivity))
    norm_num
/-- Control: at a point that no opening wrote, the simulator's answer to a call of `G` does not fit in one call. -/
def NeedsTwo : Prop := ∀ (τ : Types) [LinearOrder τ.Id] (O : Type) (RO : O → Type) (ρ : Rounds τ.Id) (P : Protocol τ O RO ρ)
  (Γ : Suite ρ) bad a j r, ¬ Law.Plain (fun _ => true) (ans (P := P) (data (QSim.init (Γ := Γ) bad)) (.ideal none (.inr (.G a j r)))) 1
theorem needsTwo : NeedsTwo := fun _ _ _ _ _ _ Γ _ _ _ _ h => by
  simp only [ans] at h
  erw [if_pos (by simp)] at h
  exact absurd (h.2.2 (default : Γ.Fp)).2.1 (lt_irrefl 0)
end Common.Channels.Quantum.Witness
