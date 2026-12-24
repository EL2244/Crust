import Common.Hops.Proof.Eval
import Quantum.Proof.BaseServe
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinHelped.Model.MacField
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem lookup_snoc {α β : Type} [BEq α] [LawfulBEq α] (l : List (α × β)) (x : α) (y : β) (h : l.lookup x = none) :
    (l ++ [(x, y)]).lookup x = some y := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rcases p with ⟨k, v⟩
    by_cases hk : (x == k) = true
    · simp [List.lookup, hk] at h
    · rw [Bool.not_eq_true] at hk
      simp only [List.lookup, List.cons_append, hk] at h ⊢; exact ih h

end MoulinHelped.Ablation.Game
