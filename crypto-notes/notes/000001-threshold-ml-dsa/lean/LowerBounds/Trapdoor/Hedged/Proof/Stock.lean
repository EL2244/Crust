import LowerBounds.Trapdoor.Hedged.Proof.Transfer
import LowerBounds.Trapdoor.Retrieval.Proof.Pads
/-! # The stock signer is nonced, and part (i) at ML-DSA-65 for the hedged signer -/
noncomputable section
namespace LowerBounds.Trapdoor.Hedged
open Classical Function Common

theorem exact_claim : ExactClaim := by
  intro H expandA full L sk m
  refine Retrieval.ext_ex fun G => ?_
  rw [ex_map, unif_pi]
  refine (Retrieval.firstPass_law (Stock.attempt (fun x => (pure (H x) : Prog Empty (fun _ => Unit) Out)) 55 sk.1.2 sk.2 _)
    (fun b => Retrieval.attemptOn H sk m (Retrieval.nonce b)) ?_ 0 L G).trans ?_
  · rw [attempt_eq, distr_draw]
    simp only [distr_ret]
    exact PMF.bind_map ..
  · rfl

theorem mldsa65_claim : Mldsa65Claim := by
  intro u K _ _ H expandA full L F S _ _ C E q δ δ' φ a ε hL hC hE hc hx hs ha hf h0 hH hsum
  have P := transfer_claim S (stock H expandA full L) F C E q δ δ' φ a (exact_claim H expandA full L) hC hE hc hx hs ha hf
  have Hd := hides_claim S (stock H expandA full L) F E ε h0 hH
  have c : (Fintype.card (Fin 32 → Fin 256) : ℝ) = 2 ^ 256 := by simp; norm_num
  rw [c] at P
  exact LowerBounds.Trapdoor.mldsa65_claim H expandA full L S C _ δ _ _ ε hL P Hd (by linarith)

end LowerBounds.Trapdoor.Hedged
