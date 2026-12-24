import Refine.MoulinHelpedSealed.Statement
import Common.Threshold.Refused.Statement.Deaf
/-! # The sealed game of helped Moulin on the code: the bounds when commands to reshare do not lose the key

The caller of this game drops a command to move a key, since it starts no run that moves keys. The crate has such runs,
and they are outside this game. The game logs such a command, and it can make the key count as lost (one command at level 0). Here the goal is read on the record in which each such command names a void committee
(Common/Threshold/Refused/Statement/Deaf). The bounds are those of Unforgeable and UnforgeableQuantum, where the swap stands
between the attacker, lifted to the game on bytes, and the reductions. It writes the void committee into these commands and
passes all moves on. The advantages of the second claim are those of code around the shadow. ForgerInBound names the circuit of the
forger with no swap, and no claim names it for this one.

The swap keeps no state and reads no rule. Nothing is left of the loss by commands: by SwapPlain, a key is protected
exactly if it was born and the model bears the corrupt parties of its committee.
The swap keeps each count of moves (Refused.swap_counts). Each dropped command still counts as one of the M steps, and the
budget on forks stays. No other bound of the folder is restated. -/
noncomputable section
namespace Refine.MoulinHelpedSealed.Refused
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sessions (types holding Shares Room)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part)
open Moulin.Proof.Box (Ora)
open scoped ENNReal
/-- Forgery on the code, against a classical attacker with n calls and M steps. -/
def Unforgeable : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) K r n₀ M₀ S₀ n M (level : Fin 5) A, Suits N → Refine.Helped.Sized K →
  Fits N.form n₀ M₀ S₀ (n + 4 * M) M → (∀ i, Law.Calls Call.isOra (A i) n) → Sends Call.isOra A M → let c := n + 4 * M + n₀ + own G M
  chance N K r ((model N.form).unapproved level).voided A ≤
    loss G (fun κ => World.rom.nma65 true (forgerProbed G κ ((unlayer N.form).run ((relay N _).run ((onBytes N).swap.run (lifted N A))))) + fixedPoint c (moves M₀ M)) +
    collision c (moves M₀ M) + addedTerm (.counted (n + 4 * M)) G (n₀ + own G M) M₀ M + 1 / 2 ^ 2000
/-- Forgery on the code, against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) K r n₀ M₀ S₀ n d h M (level : Fin 5)
  (A : Quantum.Attacker _ (Call G V) Call.Reply (Forgery (types G V))), Suits N → Refine.Helped.Sized K →
  Fits N.form n₀ M₀ S₀ (2 * (n + d + h) + 4 * M) M → A.Caps Call.isOra 1 n d h → Sends Call.isOra A.shadow M →
  let L := moves M₀ M + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := n₀ + own G M
  Near (chance N K r ((model N.form).unapproved level).voided A.shadow)
    (loss G (fun κ => World.rom.nma65 true (forgerProbed G κ ((unlayer N.form).run ((relay N _).run ((onBytes N).swap.run (lifted N A.shadow))))) +
      v.search 1 (c + 4096 * L) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * L) (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M₀ M + 1 / 2 ^ 2000)
end Refine.MoulinHelpedSealed.Refused
