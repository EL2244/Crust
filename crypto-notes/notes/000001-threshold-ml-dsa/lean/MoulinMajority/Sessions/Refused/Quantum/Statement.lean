import MoulinMajority.Sessions.Statement
import Common.Threshold.Refused.Statement.Deaf
/-! # Majority Moulin in sessions against quantum calls, when commands to move a key do not lose it

The steps do not read the old committee of a command to reshare, but the game logs the command, so that such commands can
make a key count as lost (above level 0, once the parties asked and the corrupt ones reach the threshold). Here the goal is
read on the log in which each such command names a void holding (Common/Threshold/Refused/Statement/Deaf). On such a log a
key is protected exactly if it was born and the model bears the corrupt parties of its committee (SwapPlain). The bound is
that of AgainstQuantum, with sound sources and no copies, at the quantum program that runs the adversary behind the swap on
its own registers. Each such command still uses its run number and counts as a move. The claim is for level 4 alone,
as AgainstQuantum is. The guarded and sealed quantum forms keep the loss, and no witness in this folder plays the loss. -/
noncomputable section
namespace MoulinMajority.Sessions.Refused.Quantum
open Common Common.Threshold Resets MoulinMajority.Clean
/-- Sessions.forgery, with the goal read on the voided log. -/
def stricter {G : Setup} {V Y : Type} (D : Form G V Y) (A : Threshold.Adversary (plain D) (Forgery (types G V))) : ℝ :=
  (model D).adv (.random (Oracle.law G)) G.corrupt ((model D).unapproved 4).voided A
/-- The stricter chance is at least the chance in the game as it stands, and it has the bound of AgainstQuantum. The program
behind the swap keeps the counts. -/
def Unforgeable : Prop := ∀ (G : Setup) (V Y : Type) (D : Form G V Y), (∀ A, forgery D A ≤ stricter D A) ∧
  ∀ (n₀ M₀ S₀ M n d h : ℕ) (A : _root_.Quantum.Attacker _ (Threshold.Move (plain D)) Threshold.Move.Reply (Forgery (types G V))),
  G.Ok → Room D.driver n₀ M₀ S₀ M → Sizes G (moves M₀ M) → n + d + h + n₀ ≤ 2 ^ 258 → A.Caps Threshold.Move.isOracle 1 n d h →
  Sends Threshold.Move.isOracle A.shadow M → let N := moves M₀ M + 2; let v := Gains.quantum n d h
  let B := A.inside (plain D).swap
  (B.Caps Threshold.Move.isOracle 1 n d h ∧ Sends Threshold.Move.isOracle B.shadow M) ∧
  Near (stricter D A.shadow) (KeyOnly.bound G false ((toGame D).run B.shadow) (v.search 1 (n₀ + 4096 * N) (1 / 2 ^ 512)) +
    v.collide 1 (n₀ + 1024 * N) (1 / 2 ^ 512)) (v.hideX 1 0 (1 / 2 ^ 512)) (v.hideE 1 0 (1 / 2 ^ 512) + slack G M)
end MoulinMajority.Sessions.Refused.Quantum
