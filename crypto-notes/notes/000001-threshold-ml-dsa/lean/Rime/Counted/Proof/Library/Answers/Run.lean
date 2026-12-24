import Quantum.Proof.WalkChainRuleCut
import Rime.Counted.Proof.Library.Answers.Bits
import Rime.Counted.Proof.Library.Game.Answer
import Rime.Counted.Proof.Library.Game.Open
import Rime.Counted.Proof.Library.MainLow
import Rime.Counted.Proof.Library.Potential.Kept
import Rime.Counted.Proof.Library.Replies.Answer
import Rime.Counted.Proof.Library.Replies.Lead
import Rime.Counted.Proof.Library.Tables.Flat
import Rime.Counted.Proof.Library.Tables.Spec
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 10300
namespace Rime.Counted.Library.Tables.Ans
open Classical Shared.Games Shared.GamesRime Rime.Counted.Library.Named Cost.Val Common
open Cost.Data (code)
open Rime.Counted.Library.Programs.Ans (ofFn_le)
variable {n m : ℕ}

theorem digits_eq : ∀ {n : ℕ} (u : Fin n → Fin 256), digits u = Cost.body (List.ofFn u)
  | 0, _ => rfl
  | n + 1, u => by
    have := digits_eq fun i : Fin n => u i.succ
    unfold digits Cost.body at *
    rw [Fin.sum_univ_succ, List.ofFn_succ, List.map_cons, Nat.ofDigits_cons, ← this, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
theorem digits_of {i : ℕ} (h : i < 2 ^ (8 * n)) : digits (bytesOf (n := n) (num i)) = i := by
  rw [digits_eq]; exact (congrArg Cost.body (ofFn_le n i)).trans (Programs.Ans.body_le h)
theorem code_digits (u : Fin n → Fin 256) : code u = num (digits u + 2 ^ (8 * n)) := by
  show num (Cost.pack _) = _
  rw [Cost.pack_eq, List.length_ofFn, digits_eq]

end Rime.Counted.Library.Tables.Ans
