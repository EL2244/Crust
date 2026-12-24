import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.Inner
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Whole.Parts.Rules
open MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.CrsLayer
noncomputable section
namespace MoulinUnaided.Whole.Parts.Wide
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join Finset _root_.Real
open Moulin.Engine
open MoulinUnaided.Whole.Relaxed (keeping)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.CrsLayer (Supply naming)
open Common.Gains (quantum)
open _root_.Common (Gains)
open Moulin.Proof.Chain (toKey toSis)
open Moulin.Proof.Box (X)
set_option exponentiation.threshold 6000
variable {G : Box.Setup}

theorem small_terms (hc : G.coins ≤ 2 ^ 30) (hR : G.R ≤ 2 ^ 23) (hh : G.Rh ≤ 2 ^ 22) (hB : G.B ≤ 2 ^ 64) {nb : ℕ} (hb : nb ≤ 2 ^ 64) :
    0 ≤ hides G ∧ hides G ≤ 1 / 2 ^ 150 ∧ 0 ≤ swapping (eng G) nb ∧ swapping (eng G) nb ≤ 1 / 2 ^ 150 := by
  have hc : (G.coins : ℝ) ≤ 2 ^ 30 := by exact_mod_cast hc
  have hR : (G.R : ℝ) ≤ 2 ^ 23 := by exact_mod_cast hR
  have hh : (G.Rh : ℝ) ≤ 2 ^ 22 := by exact_mod_cast hh
  have hB : (G.B : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hB
  have hb : (nb : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hb
  refine ⟨by unfold hides CheckKeys.hides; positivity, ?_, by unfold swapping; positivity, ?_⟩
  · refine le_trans (b := (2 * 2 ^ 23 + 2 ^ 64 + 2 * 2 ^ 22) * ((2 ^ 30 + 2) * 256 / 2 ^ 257)) ?_ (by norm_num)
    unfold hides CheckKeys.hides
    gcongr
  · refine le_trans (b := 2 * ((2 ^ 30) ^ 2 + 3 * 2 ^ 64) * (2 ^ 30 + 2) * 256 / 2 ^ 257) ?_ (by norm_num)
    show 2 * ((G.coins : ℝ) ^ 2 + 3 * nb) * (G.coins + 2) * 256 / 2 ^ 257 ≤ _
    gcongr
theorem cover_le (D) (hc : G.coins ≤ 2 ^ 30) : (128 * (CrsLayer.naming D (eng G)).cover.card / 2 ^ 294 : ℝ) ≤ 1 / 2 ^ 230 := by
  have a : (CrsLayer.naming D (eng G)).cover.card ≤ 128 + (G.coins + 1) * 128 :=
    (card_union_le _ _).trans (add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp [eng])))
  have b : ((CrsLayer.naming D (eng G)).cover.card : ℝ) ≤ 2 ^ 40 := by exact_mod_cast (by omega : (CrsLayer.naming D (eng G)).cover.card ≤ 2 ^ 40)
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b (by norm_num)) (by positivity)).trans (by norm_num)
end MoulinUnaided.Whole.Parts.Wide
