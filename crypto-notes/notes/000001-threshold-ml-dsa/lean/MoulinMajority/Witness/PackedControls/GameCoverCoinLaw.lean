import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.BaseEachLaw
import Moulin.Proof.Engine.Inner
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Proof.PostPlan
import MoulinMajority.Witness.Runs.Pass
noncomputable section
namespace MoulinMajority.Packed.Ablation.Game.Cover
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem avg_each0 {β : Type} [Fintype β] {n : ℕ} (P : Fin (n + 1) → PMF β) (ψ : β → ℝ≥0∞) :
    avg (each (n + 1) P) (fun z => ψ (z 0)) = avg (P 0) ψ := by
  unfold avg
  simp only [tsum_fintype, Moulin.Engine.Base.each_apply]
  let g (i : Fin (n + 1)) (b : β) : ℝ≥0∞ := if i = 0 then P 0 b * ψ b else P i b
  have e : ∀ z : Fin (n + 1) → β, (∏ i, P i (z i)) * ψ (z 0) = ∏ i, g i (z i) := fun z => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [g, if_pos rfl, Fin.succ_ne_zero, if_false]
    ring
  simp only [e]
  rw [← Fintype.prod_sum, Fin.prod_univ_succ]
  simp only [g, if_pos rfl, Fin.succ_ne_zero, if_false]
  have h1 : ∀ i : Fin n, ∑ b, P i.succ b = 1 := fun i => by
    have := PMF.tsum_coe (P i.succ); rwa [tsum_fintype] at this
  simp only [h1, Finset.prod_const_one, mul_one]

theorem avg_unif_prod {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (φ : A × B → ℝ≥0∞) :
    avg (unif (A × B)) φ = avg (unif A) fun a => avg (unif B) fun b => φ (a, b) := by
  unfold avg unif
  simp only [PMF.uniformOfFintype_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    Finset.mul_sum, ← mul_assoc]
  rw [ENNReal.mul_inv (by simp) (by simp)]

end MoulinMajority.Packed.Ablation.Game.Cover
