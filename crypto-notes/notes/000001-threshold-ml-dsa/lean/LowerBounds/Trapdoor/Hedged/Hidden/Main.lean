import LowerBounds.Trapdoor.Hedged.Hidden.Statement
import LowerBounds.Trapdoor.Hedged.Proof.Stock
/-! # The trapdoor beside the hedged signer: the theorem -/
namespace LowerBounds.Trapdoor.Hedged

theorem mldsa65Trapdoor : Mldsa65TrapdoorClaim := by
  intro u K _ _ H expandA full L F S _ _ C E q δ δ' φ a ρ hL hC hE hc hx hs ha hf hsum hu hρ hY
  have P := transfer_claim S (stock H expandA full L) F C E q δ δ' φ a (exact_claim H expandA full L) hC hE hc hx hs ha hf
  have c : (Fintype.card (Fin 32 → Fin 256) : ℝ) = 2 ^ 256 := by simp; norm_num
  rw [c] at P
  exact LowerBounds.Trapdoor.mldsa65_trapdoor_claim H expandA full L S C _ δ _ _ ρ hL P (by linarith) hu hρ hY
end LowerBounds.Trapdoor.Hedged
