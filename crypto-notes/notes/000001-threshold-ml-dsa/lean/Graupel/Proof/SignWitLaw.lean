import Common.Hops.Proof.Eval
import Graupel.LockHides.Proof.Lead
import Graupel.Proof.Gauss.Core.OneJoinBase
import Graupel.Proof.Oracle.Lifted.Base
import Graupel.Proof.Signer.WCDitherCoset
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Circuit.Base1Graupel
noncomputable section
namespace Graupel.Proof.Sign.Wit
open Classical Function Graupel.Proof.Games Common
open Graupel (chance)
open scoped ENNReal

theorem given_mem {α : Type} {p : PMF α} {E : α → Prop} (h : ∃ x, E x ∧ p x ≠ 0) (x : α) :
    x ∈ (given p E).support ↔ E x ∧ p x ≠ 0 := by
  have top : (∑' y, if E y then p y else 0) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((ENNReal.tsum_le_tsum fun y => by split_ifs <;> simp).trans p.tsum_coe.le)
  rw [PMF.mem_support_iff, Figures.given_apply h, mul_ne_zero_iff, and_iff_right (ENNReal.inv_ne_zero.2 top)]
  split_ifs with e <;> simp [e]
end Graupel.Proof.Sign.Wit
