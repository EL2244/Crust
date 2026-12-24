import MoulinMajority.Sessions.Claims
import Common.Threshold.Refused.Statement.Deaf
/-! # Majority Moulin in sessions: the bound when commands to reshare count for nothing

The protocol in sessions has no resharing, and its steps do not read the holding that a command to move a key names. The
common game logs such a command, and it can make the key count as lost (one command at level 0). Here the win is read on
the log in which each such command names a void committee (Common/Threshold/Refused/Statement/Deaf). The bound is that of
Unforgeable, with sound sources and no copies, for the adversary behind the swap. The compiled forms (guarded, sealed and
padded) are in Refused/Compiled, since there a command enters transcripts.

The swap keeps no state and reads no rule. Nothing is left of the loss by commands: by SwapPlain, a key is protected
exactly if it was born and the model bears the corrupt parties of its committee.
It keeps each count of moves (Refused.swap_counts). Refused/Quantum has the quantum bound, and the compiled
quantum forms are not restated. -/
noncomputable section
namespace MoulinMajority.Sessions.Refused
open Common Common.Threshold Resets Finset
/-- The condition holds, and so does the bound at each level. -/
def Unforgeable : Prop := ∀ (G : Setup) (V Y : Type) (D : Form G V Y), (model D).Deaf ∧
  ∀ n₀ M₀ S₀ n M (level : Fin 5) A, Fits D n₀ M₀ S₀ n M →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M →
  (model D).adv (.random (Oracle.law G)) G.corrupt ((model D).unapproved level).voided A ≤
    bound D ((plain D).swap.run A) n₀ M₀ n M
end MoulinMajority.Sessions.Refused
