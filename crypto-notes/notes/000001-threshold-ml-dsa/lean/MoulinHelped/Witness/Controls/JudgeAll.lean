import MoulinHelped.Proof.Fast.BoundHigh
import MoulinHelped.Witness.Controls.JudgeCollude
import MoulinHelped.Witness.Controls.JudgeExact
import MoulinHelped.Witness.Controls.JudgeLives
import MoulinHelped.Witness.Controls.JudgeSame
import MoulinHelped.Witness.Controls.JudgeSearch
open MoulinHelped.Fast
noncomputable section
namespace MoulinHelped.Ablation.Judge
open Finset

theorem not_sureC {keep test above : Bool} {extra : ℕ} (h : HonestNamed (fun _ ρ => noteC keep test above ρ) extra) :
    ¬ SureC keep test above extra := by
  intro hs
  obtain ⟨G, ρ, L, n, p, hG, hL, hl, i, hi, hiL⟩ := h
  exact hiL ((hs G ρ L n p hG hL hl).1 i hi)

theorem breaks : Breaks := by
  have hf : ∀ (G : Setup) (ρ : ℕ), (noteC true true true ρ : Selector G → List (Party G) → Finding G → Selector G) =
      Selector.note ρ := fun G ρ => funext fun p => funext fun S => funext fun y => same.2.1 G ρ p S y
  refine ⟨not_sureC (countNamed pickPlain prefer dataCollude), not_sureC (noTest pickPlain prefer dataCollude),
    not_sureC (atF pickPlain prefer), not_sureC ?_, ?_⟩
  · obtain ⟨G, ρ, L, n, p, hG, hL, hl, hi⟩ := moreLiars pickPlain prefer
    refine ⟨G, ρ, L, n, p, hG, hL, ?_, hi⟩
    show LifeC (noteC true true true ρ) ρ L univ n p
    rw [hf]; exact hl
  · intro hb
    obtain ⟨G, ρ, L, K, n, p, z, hG, hne, hLK, hKon, hL, hK, hl, hz⟩ := moreSilent pickPlain pickNone prefer
    have h := (hb G ρ L K n p hG hne hLK hKon hL (le_of_eq hK) hl).2.1 z
    rw [hz] at h; exact absurd h (by simp)

theorem all : All :=
  ⟨exactWit pickPlain prefer pickPair dataWide, named pickPlain prefer dataNamed,
    suspects pickPlain prefer dataSuspects, wide pickPlain prefer dataWide, most_vals, same,
    countNamed pickPlain prefer dataCollude, noTest pickPlain prefer dataCollude, atF pickPlain prefer,
    moreLiars pickPlain prefer, moreSilent pickPlain pickNone prefer, breaks,
    Bound.high pickPlain prefer Bound.dataHigh⟩
end MoulinHelped.Ablation.Judge
