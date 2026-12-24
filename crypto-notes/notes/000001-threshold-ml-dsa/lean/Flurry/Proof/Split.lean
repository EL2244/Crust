import Flurry.Proof.SplitReal
import Flurry.Proof.SplitRare
import Common.MLDSA
import Common.Prog
import Common.Basic
/-! # Split: an event of the real game is a clash, a rare draw or the sharp event -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function Cut
open scoped ENNReal

theorem split : Split := by
  intro G E 𝒜 qS qD v h
  have a : keyedGame (fun f ok _ m _ => E f ok m) 𝒜 ≤
      clash 𝒜 + keyedGame (fun f ok _ m K => K.toKept.Apart ∧ E f ok m) 𝒜 :=
    game_le_add _ _ (fun _ _ _ _ K e => (Classical.em K.toKept.Apart).symm.imp id (⟨·, e⟩)) 𝒜
  have b : keyedGame (fun f ok _ m K => K.toKept.Apart ∧ E f ok m) 𝒜 ≤
      keyedGame (fun _ _ _ m K => Rest m K) 𝒜 + sharp (newly E) 𝒜 :=
    game_le_add _ _ (fun _ _ _ m K e => (Classical.em (Rest m K)).imp id fun n => by
      simp only [Rest, Twice, not_or, not_not, not_and] at n
      exact ⟨⟨e.1, n.2.1 e.1, n.2.2.2⟩, n.1, n.2.2.1, e.2⟩) 𝒜
  have u1 : (qD : ℝ≥0∞) ^ 2 / 2 ^ 384 ≠ ⊤ := ENNReal.div_ne_top (by finiteness) (by simp)
  have u2 : (G.N : ℝ≥0∞) ^ 2 / 2 ^ 256 ≠ ⊤ := ENNReal.div_ne_top (by finiteness) (by simp)
  have top := ENNReal.add_ne_top.2 ⟨u1, u2⟩
  have t1 : clash 𝒜 ≠ ⊤ := chance_ne_top _
  have t2 : sharp (newly E) 𝒜 ≠ ⊤ := chance_ne_top _
  have t3 := ENNReal.add_ne_top.2 ⟨top, t2⟩
  refine (real_le E 𝒜).trans ((ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨t1, t3⟩)
    (a.trans (add_le_add le_rfl (b.trans (add_le_add (rest_le 𝒜 h) le_rfl))))).trans (le_of_eq ?_))
  rw [ENNReal.toReal_add t1 t3, ENNReal.toReal_add top t2, add_assoc, ENNReal.toReal_add u1 u2, ENNReal.toReal_div,
    ENNReal.toReal_div]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
end Flurry
