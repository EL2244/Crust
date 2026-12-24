import Graupel.Proof.Delivery.TieCloseCentre
import Graupel.Proof.Delivery.TieCloseTop
/-! # Graupel: the step Close of the plan of Tied -/
noncomputable section
namespace Graupel.Luck.Close
open Classical Finset Function Common Graupel.Live
open Common (avg)
open Graupel.Proof.Flood (Div)
open Graupel.NoiseDraw (bits)
open scoped ENNReal

theorem sim_eq (S : Finset Party) (x : Pair) (φ : (Fin (5 * 256) → Fq) × (Fin (6 * 256) → Fq) → ℝ≥0∞) :
    avg (unif (Party → Use.Coins .wideNoise)) (fun u => avg (unif (Party → Use.Coins .narrowNoise)) fun u' =>
      φ (Tie.sums S (sharesClear S x u u'))) =
    avg (vecLaw S (simC S (bits .wide) (scaledNonce x).1) (simC S (bits .narrow) (scaledNonce x).2)) φ := by
  simp only [sums_eq, sharesClear]
  refine (avg_pair _ _ (fun (u : Party → Use.Coins .wideNoise) i =>
      ((∑ j ∈ S, roundGrid (bits .wide) (simC S (bits .wide) (scaledNonce x).1 i j) (Noise.wide.value (u j i)) : ℤ) : Fq))
    (fun (u : Party → Use.Coins .narrowNoise) i =>
      ((∑ j ∈ S, roundGrid (bits .narrow) (simC S (bits .narrow) (scaledNonce x).2 i j) (Noise.narrow.value (u j i)) : ℤ) : Fq))
    φ).trans ?_
  rw [vecLaw, sums_law Noise.wide .wide nofun (fun _ => rfl) S, sums_law Noise.narrow .narrow nofun (fun _ => rfl) S]
/-- The centres of the real shares, for the block b. -/
def realC {E : Evaluator} (F : Primitives E) (T N : ℕ) (κ : Keys) (co : Fin (T - 1) → RQ) (S : Finset Party) (b : E.Block)
    (k : Fin 7) (n : ℕ) (i : Fin (5 * 256 + 6 * 256)) (j : Party) : ℤ :=
  E.scaled n q ((readNonce k fun g => phaseShare (dealt F T N κ co 0 j) S (E.ctNonce b g)) i)
set_option maxRecDepth 100000 in
theorem real_eq {E : Evaluator} (F : Primitives E) (T N : ℕ) (κ : Keys) (co : Fin (T - 1) → RQ) (S : Finset Party) (b : E.Block)
    (k : Fin 7) (φ : (Fin (5 * 256) → Fq) × (Fin (6 * 256) → Fq) → ℝ≥0∞) :
    avg (unif (Party → Use.Coins .wideNoise)) (fun u => avg (unif (Party → Use.Coins .narrowNoise)) fun u' =>
      φ (Tie.sums S (Tie.realShares F T N κ co S b k u u'))) =
    avg (vecLaw S (fun i => realC F T N κ co S b k (bits .wide) (i.castAdd _))
      (fun i => realC F T N κ co S b k (bits .narrow) (i.natAdd _))) φ := by
  let A (u : Party → Use.Coins .wideNoise) (i : Fin (5 * 256)) : Fq :=
    ((∑ j ∈ S, roundGrid (bits .wide) (realC F T N κ co S b k (bits .wide) (i.castAdd _) j) (Noise.wide.value (u j i)) : ℤ) : Fq)
  let B (u : Party → Use.Coins .narrowNoise) (i : Fin (6 * 256)) : Fq :=
    ((∑ j ∈ S, roundGrid (bits .narrow) (realC F T N κ co S b k (bits .narrow) (i.natAdd _) j) (Noise.narrow.value (u j i)) : ℤ) : Fq)
  have e (u u') : Tie.sums S (Tie.realShares F T N κ co S b k u u') = (A u, B u') := by rw [sums_eq]; rfl
  simp only [e]
  refine (avg_pair _ _ A B φ).trans ?_
  rw [vecLaw, sums_law Noise.wide .wide nofun (fun _ => rfl) S, sums_law Noise.narrow .narrow nofun (fun _ => rfl) S]

set_option maxRecDepth 100000 in
theorem close : Tie.Close := by
  intro E F T N κ co S α k φ pos room most inside right passes hφ
  have hS : S.Nonempty := card_pos.1 (pos.trans_le room)
  have h128 : #S ≤ 128 := (card_le_univ S).trans_eq (Fintype.card_fin _)
  obtain ⟨e, he, cen⟩ := centres F κ co α k pos room right passes
  rw [sim_eq, real_eq]
  exact means (sim_div hS h128 (scaledNonce (nonce (generate (seedOf κ.sk) α) k)))
    (real_div hS h128 (scaledNonce (nonce (generate (seedOf κ.sk) α) k)) (realC F T N κ co S (E.eval κ.table α) k) e he cen) φ hφ
end Graupel.Luck.Close
