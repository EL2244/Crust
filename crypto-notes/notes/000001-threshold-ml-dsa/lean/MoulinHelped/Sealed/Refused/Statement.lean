import MoulinHelped.Sealed.Statement
import Common.Threshold.Refused.Statement.Deaf
import Common.Threshold.Refused.Statement.Spoil
/-! # The sealed layer of helped Moulin: the bounds when commands to reshare do not lose the key

In the game of Layer, resharing lies in the set-up, and during play the machines ignore a command to move a key.
Games in which parties reshare during play are outside this file. The common game logs such a command, and it can make the
key count as lost (one command at level 0). Here the win is read on the log in which each such command names a void
committee (Common/Threshold/Refused/Statement/Deaf). The bounds are those of Unforgeable and UnforgeableQuantum, at the same counts, for the adversary behind the swap, which writes the void committee
into these commands and passes all moves on. The swap keeps no state, reads no rule, and adds no call and no step.

By SwapPlain a key is then protected exactly if it was born and the model bears the corrupt parties of its committee. Each
ignored command still uses its run number and counts as one of the M steps. The budget on forks stays, so a session in which
each honest signer forks still voids the win for all keys. These claims keep the loss by commands and are not restated:
Borne and the other bounds on forgery that count forked signers. -/
noncomputable section
namespace MoulinHelped.Sealed.Refused
open Common Common.Threshold Finset
open MoulinMajority
open MoulinHelped.Sessions (types Room)
variable {G : Setup} {V : Type}
/-- The stricter chance of a forgery at a level, counted at approval, within the budget. -/
def strict (D : Form G V) (level : Fin 5) (A : Threshold.Adversary (layered D) (Forgery (types G V))) : ℝ :=
  (model D).adv (.random (Oracle.law G)) G.corrupt
    (Goal.voided fun f g => do pure ((← (model D).unapproved level f g) ∧ Budget g.log)) A
/-- The condition Model.Deaf holds. More is true: each machine answers each command to reshare with nothing and keeps its state. -/
def Meets : Prop := ∀ (G : Setup) (V : Type) (D : Form G V), (model D).Deaf ∧
  (layered D).NeverReshares (.nothing, none)
/-- The win is stricter. Take an adversary that sends one command and returns a fixed output. A command to an honest member to
move the key from its committee to one with no party and threshold 0 gives chance 0 at level 0 in the game as it stands. On
the stricter win, at each level, any one command leaves the chance as it is with no command. -/
def Stricter : Prop := ∀ (G : Setup) (V : Type) (D : Form G V), (∀ level A, forgery D level A ≤ strict D level A) ∧
  (∀ (a : Forgery (types G V)) i aux, i ∈ a.origin.com.parties → i ∉ G.corrupt →
    forgery D 0 (Refused.spoil i a.origin ⟨0, ∅, 0⟩ aux a) = 0) ∧
  ∀ level a i h new aux, strict D level (Refused.spoil i h new aux a) = forgery D level fun _ => pure a
/-- Against a classical adversary with n calls. -/
def Unforgeable : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ n M (level : Fin 5) A, Fits D n₀ M₀ S₀ n M →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M → let c := n + n₀ + own G M
  strict D level A ≤ loss G (fun κ => World.rom.nma65 true (forgerProbed G κ ((unlayer D).run ((layered D).swap.run A))) + fixedPoint c (moves M₀ M)) +
    collision c (moves M₀ M) + addedTerm (.counted n) G (n₀ + own G M) M₀ M
/-- Against n calls in superposition, in d layers, and h classical calls. The swap runs on the adversary's registers. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) n₀ M₀ S₀ n d h M (level : Fin 5)
  (A : Quantum.Attacker _ (Threshold.Move (layered D)) Threshold.Move.Reply (Forgery (types G V))), Fits D n₀ M₀ S₀ (n + d + h) M →
  A.Caps Threshold.Move.isOracle 1 n d h → Sends Threshold.Move.isOracle A.shadow M →
  let N := moves M₀ M + 2; let v := Gains.quantum n d h; let c := n₀ + own G M
  Near (strict D level A.shadow) (loss G (fun κ => World.rom.nma65 true (forgerProbed G κ ((unlayer D).run (A.inside (layered D).swap).shadow)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M₀ M)
end MoulinHelped.Sealed.Refused
