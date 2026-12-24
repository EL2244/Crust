import MoulinMajority.Threshold.Claims
import Common.Threshold.Refused.Statement.Bearing
/-! # MoulinMajority on fixed committees: refused or ignored commands to reshare do not void the bounds

In the game of Threshold/Statement, commands to reshare toward a committee that the model does not bear make the key count
as lost, also if the parties ignore them. No forgery counts after this. The claims here drop this loss. A forgery counts
under each key that an honest party generated, whatever commands were given. The committees are fixed in advance and stay
within the bound on corrupt parties (Setup.Ok), and a party acts on no command that names another committee. The scheme,
the play, the count at approval, the translation toGame and the bounds are those of Threshold/Claims. They hold at each level.

The premise Setup.Ok alone bounds the corrupt parties here. The list is a premise on the deployment: where holders accept
a move to an unfit committee off the list, they hand over the key, and this win counts the forgery. Only the claims below are restated. The sealed forms, the
sessions, the ties to code, secrecy, robustness and blame keep the loss by commands unless a folder Refused of their own
restates them. Threshold/Relay/Refused has the form with an honest coordinator. -/
noncomputable section
namespace MoulinMajority.Threshold.Refused
open Common Common.Threshold
open Moulin.Proof.Box (Ora)

/-- The chance of a forgery at a level, counted at approval, where no command makes the key count as lost. -/
def forgery (G : Setup) (level : Fin 5) (A : Threshold.Adversary (scheme G) (Forgery (types G))) : ℝ :=
  (model G).adv (.random Ora.law) G.corrupt ((model G).bearing.unapproved level) A
/-- This chance is at least the chance in the game as it stands, and a forgery wins the scheme's own game with no further
term. -/
def InOurGame : Prop := ∀ (G : Setup) level A, Threshold.forgery G level A ≤ forgery G level A ∧
  (G.Ok → forgery G level A ≤ MoulinMajority.forgery G ((toGame G).run A))
/-- Threshold.Unforgeable for this chance. -/
def Unforgeable : Prop := ∀ (G : Setup) (M n : ℕ) (level : Fin 5) (A : Threshold.Adversary (scheme G) (Forgery (types G))), G.Ok →
  Clean.Sizes G (5 * (M + 2)) → n ≤ 2 ^ 258 → (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M →
  forgery G level A ≤ loss G (fun κ => World.rom.nma65 true (forger G κ ((toGame G).run A)) + fixedPoint n (5 * (M + 2))) +
    collision n (5 * (M + 2))
/-- Threshold.UnforgeableQuantum for this chance. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (M n d h : ℕ) (level : Fin 5)
  (A : Quantum.Attacker _ (Threshold.Move (scheme G)) Threshold.Move.Reply (Forgery (types G))), G.Ok → Clean.Sizes G (5 * (M + 2)) →
  n + d + h ≤ 2 ^ 258 → A.Caps Threshold.Move.isOracle 1 n d h → Sends Threshold.Move.isOracle A.shadow M →
  let N := 5 * (M + 2) + 2; let v := Gains.quantum n d h
  forgery G level A.shadow ≤ loss G (fun κ => World.rom.nma65 true (forger G κ ((toGame G).run A.shadow)) +
    v.search 1 (4096 * N) (1 / 2 ^ 512)) + v.collide 1 (1024 * N) (1 / 2 ^ 512)
/-- Threshold.UnforgeableFromStandard for this chance. -/
def UnforgeableFromStandard : Prop := ∀ (G : Setup) (M n : ℕ) (level : Fin 5) (A : Threshold.Adversary (scheme G) (Forgery (types G))),
  G.Ok → Clean.Sizes G (5 * (M + 2)) → n ≤ 2 ^ 258 → (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) →
  Sends Threshold.Move.isOracle A M → let B κ := forger G κ ((toGame G).run A); let N := 5 * (M + 2)
  (∀ L pre S, 814 ≤ L → L ≤ 2 ^ 64 → forgery G level A ≤ loss G (fun κ => World.rom.euf65 false L
    (LowBits.reduce .rom pre S (2 ^ 38) (LowBits.silent .rom (B κ))) + 1 / 2 ^ 199 + fixedPoint n N) + collision n N) ∧
  forgery G level A ≤ loss G (fun κ => World.rom.mlwe65 (Ladder.toMlwe .rom true 55 (B κ)) +
    World.rom.stmsis65 (Ladder.toStmsis .rom true (B κ)) + fixedPoint n N) + collision n N
end MoulinMajority.Threshold.Refused
