import Common.Laws
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import Moulin.Statement.Field
/-! # Ranges of calls, and the term for two messages with one μ -/
noncomputable section
namespace MoulinUnaided.Box
open Common
/-- A table of caps on n quantum calls in d layers and h classical calls, with the term e that the claims charge there for
two messages with one μ. It has content only beside the caps on the adversary and on its messages. Outside these rows
no e is given. -/
def Ranged {I Q α : Type} {R : Q → Type} (o : Q → Bool) (A : I → Prog Q R α) (n d h : ℕ) (e : ℝ) : Prop :=
  n + h ≤ 2 ^ 128 ∧ d + h ≤ 2 ^ 128 ∧ e = 1 / 2 ^ 120 ∨ n ≤ 2 ^ 182 ∧ d + h ≤ 2 ^ 40 ∧ e = 1 / 2 ^ 100 ∨
  n + h ≤ 2 ^ 182 ∧ (d + h) * (n + h) ≤ 2 ^ 249 ∧ e = 1 / 2 ^ 73 ∨ (∀ i, Law.Calls o (A i) (2 ^ 194)) ∧ e = 1 / 2 ^ 120
end MoulinUnaided.Box
