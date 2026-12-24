import MoulinMajority.AnyDepth.Proof.Wide
import MoulinMajority.WithoutKeyFile.AnyDepth.Hosts
import MoulinMajority.WithoutKeyFile.AnyDepth.Proof.Join
noncomputable section
namespace MoulinMajority.WithoutKeyFile.AnyDepth
open MoulinMajority.AnyDepth
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.WithoutKeyFile.OnBytes
set_option exponentiation.threshold 6000
variable {G : Setup} {k : Kit G}

theorem fewHosts : FewHosts := fun _ _ _ ok c i => (card_le_fixed ok.2.2.1 i).trans c.2.2.2.2.2.2.1
theorem fixed_wide {M : ℕ} (c : WideCaps k M) : 0 ≤ fixedTerms k ∧ fixedTerms k ≤ 1 / 2 ^ 100 := by
  obtain ⟨c1, -, -, c4, -, c6, c7, c8, c9⟩ := c
  have f0 : 0 ≤ k.K.fail := ENNReal.toReal_nonneg
  have e0 : 0 ≤ k.K.clash := ENNReal.toReal_nonneg
  have κ := wide_kem c6 c7 f0 e0 c8 c9
  have q : (G.maxRuns : ℝ) ≤ 2 ^ 64 := by exact_mod_cast c1
  have r : (G.maxKeys : ℝ) ≤ 2 ^ 23 := by exact_mod_cast c4
  unfold fixedTerms checkError
  exact ⟨by positivity, le_trans (by gcongr : _ ≤ (2 : ℝ) ^ 23 / 2 ^ 133 + 6 * (2 ^ 64 / 2 ^ 329) + 3 * 2 ^ 23 / 2 ^ 146 + 1 / 2 ^ 102) (by norm_num)⟩
theorem manyHosts (level : ℕ) : ManyHosts level := fun G k n M ok c => by
  obtain ⟨y0, y1⟩ := fixed_wide c
  have hM : M ≤ 2 ^ 73 := c.2.2.2.2.1
  obtain ⟨a, b⟩ := combined level G k n M ok ⟨c.2.2.2.1, c.2.1, c.2.2.1, hM.trans (by norm_num)⟩
  have e (A : CombinedAdversary G) : further k level n A =
      hard k level n A + (if level < 2 then 0 else (n : ℝ) / 2 ^ (22.88 : ℝ)) + fixedTerms k := add_right_comm ..
  refine ⟨fun A q d h cap hd hs => ⟨fun hq hh => ?_, fun hq hh => ?_⟩, fun A h cap hh hs => ?_⟩
  · exact (a A q d h cap (by omega) hs).trans (e _ ▸ (wide_le hd hM y0 y1).1 hq hh)
  · exact (a A q d h cap (by omega) hs).trans (e _ ▸ (wide_le hd hM y0 y1).2 hq hh)
  · have t := b A h cap (by omega) hs
    rw [e] at t
    linarith [wide_guessed hh hM, show (1 : ℝ) / 2 ^ 100 + 1.26 / 2 ^ 83 ≤ 1 / 2 ^ 81 by norm_num]
end MoulinMajority.WithoutKeyFile.AnyDepth
