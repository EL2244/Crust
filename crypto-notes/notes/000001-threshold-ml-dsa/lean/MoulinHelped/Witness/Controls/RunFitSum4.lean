import Quantum.Proof.BaseServe
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Proof.PostPlan
import MoulinHelped.Proof.Redraw.Quad
open MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem summing_valueK {G : Setup} {t : Task G} {o : Party G → PartyState G}
    (hpads : ∀ u, ∑ j ∈ t.dealers.toFinset, padOver j t.dealers.toFinset (o j).streams u = 0) (n : ℕ)
    (R : Fold) (x : Party G → PartyState G → ℕ → Kp)
    (g₀ : ℕ → Kp) (r : Broadcast G)
    (hr : r.sum = ∑ j ∈ t.dealers.toFinset, (o j).padded t j n (16 * R.len - 16) (flatten (x j (o j))))
    (hq : ∀ m, ∑ j ∈ t.dealers.toFinset, (weightIn t.dealers.toFinset j).1 • x j (o j) m = g₀ m)
    (m : ℕ) (hm : 8 * m + 8 ≤ 16 * R.len - 16) : (wide (skip (8 * m, 0) r.sum)).1 = g₀ m := by
  have hk : ∀ k < 16 * R.len - 16, (r.sum k).1 = flatten g₀ k := by
    intro k hk
    have hpad := congrFun (hpads (.opening (.ofNat 32 n))) k
    have hp' : ∑ j ∈ t.dealers.toFinset, (padOver j t.dealers.toFinset (o j).streams (.opening (.ofNat 32 n)) k).1 = 0 := by
      have := congrArg Prod.fst hpad
      rw [Finset.sum_apply, Prod.fst_sum] at this
      simpa using this
    rw [hr]
    simp only [PartyState.padded, Finset.sum_apply, Prod.fst_sum, cut, if_pos hk, Pi.add_apply, Prod.fst_add, Finset.sum_add_distrib,
      Pi.smul_apply, smul_eq_mul, ofP, Prod.fst_mul]
    rw [hp', add_zero]
    exact Quad.sum_quads _ _ _ k (hq (k / 8))
  simp only [wide, skip]
  rw [← LinearEquiv.symm_apply_apply coords (g₀ m)]
  congr 1
  funext c
  rw [hk (8 * m + c) (by have := c.isLt; omega)]
  simp only [flatten]
  have e1 : (8 * m + c) / 8 = m := by have := c.isLt; omega
  have e2 : (Fin.ofNat 8 (8 * m + c.val) : Fin 8) = c := by ext; simp
  rw [e1, e2]
end MoulinHelped.Ablation.Game.Fit
