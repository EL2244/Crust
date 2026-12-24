import Ml87.Glaze.Rime.Proof.Figures.SampBase
import Ml87.Glaze.Rime.Model.Functions
import Common.Hops.Game
import Ml87.Common.MLDSA
import Ml87.Glaze.Rime.Proof.Figures.Defs
import Ml87.Glaze.Rime.Proof.Lemmas.Sampler.Hop
import Rime.Proof.Lemmas.Sampler.JointVec
-- A copy of `Rime.Proof.Figures.SampLaw`, cut to what is used here, with no constant changed.
open Common
noncomputable section
namespace Rime.Constants
open Classical Finset Function Rime.Lemmas.Sampler
open scoped ENNReal

theorem card_bits (a b c d : ℕ) (h : 8 * (b * a) = c * d) :
    Fintype.card (Fin a → Fin b → Fin 256) = Fintype.card (Fin c × Fin d → Bool) := by
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_prod]
  rw [← pow_mul, ← h, pow_mul 2 8]; rfl
theorem map_le_count {Ω β : Type} [Fintype Ω] [Nonempty Ω] (f : Ω → β) (b : β) (E : Ω → Prop) [DecidablePred E]
    (h : ∀ ω, f ω = b → E ω) : (unif Ω).map f b ≤ .ofReal ((#(univ.filter E) : ℝ) / Fintype.card Ω) := by
  rw [Hop.map_unif_apply, ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  exact ENNReal.div_le_div_right (Nat.cast_le.2 (card_le_card fun ω hω => by simpa using h ω (by simpa using hω))) _

variable {v₁ v₂ : ℕ × ℕ} (hM : strBits (blk v₁.1 v₁.2) (blk v₂.1 v₂.2) ≤ 5440)
include hM
end Rime.Constants
