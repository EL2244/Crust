import MoulinCores.Statement.ToStandard
import MoulinCores.Main
/-! # The end term carried on to the standard -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Finset
open Fips204 (Target FromKeyOnly KeyOnlySize)

theorem endAtStandard (join : FromKeyOnly) : EndAtStandard := fun τ p C N A h m c =>
  have j := join τ (forger N C A) _ (Main.forgerCalls p C N A h m c)
  ⟨add_le_add (add_le_add j.1 le_rfl) le_rfl, j.2⟩
theorem joinedBound_le {p N a e y y'} (h : y ≤ y') : joinedBound p N a e y ≤ joinedBound p N a e y' :=
  mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left (max_le_max h le_rfl) (Real.rpow_nonneg zero_le_two _)))
    (by positivity)
theorem Run.engineToStandard (join : FromKeyOnly) (size : KeyOnlySize) : Run.EngineToStandard := by
  intro τ p F C C' X N d P h h' h'' m a s c m' y q
  obtain ⟨u, v, calls⟩ := (Main.joinedOnEngine p F C C' X N).2 d P h h' h'' m a s c
  obtain ⟨j, counts⟩ := join τ (forger N C (Run.Frame.joinedAdversary N X P)) q calls
  have e : endTerm C N (Run.Frame.joinedAdversary N X P) (h + 4 * m + 4 * m') (2 * m') ≤ y :=
    add_le_add (add_le_add (j.trans_eq (by congr 2; simp only [q]; omega)) le_rfl) le_rfl
  refine ⟨fun k b ε a₁ a₂ a₃ => (u k b ε a₁ a₂ a₃).trans (add_le_add le_rfl (joinedBound_le e)),
    fun l a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ => (v l a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉).trans (add_le_add le_rfl (joinedBound_le e)), counts, fun a₁ a₂ a₃ => ?_⟩
  have l : q ≤ 14 * 2 ^ 128 := by simp only [q]; omega
  have l' : (q : ℝ) ≤ 14 * 2 ^ 128 := by exact_mod_cast l
  refine ⟨l.trans (by norm_num), (size τ q).2.trans ?_⟩
  calc _ ≤ 2.001 * (14 * 2 ^ 128) / 2 ^ 256 + 1 / 2 ^ 179 := by gcongr
    _ ≤ (_ : ℝ) := by norm_num
end MoulinCores
