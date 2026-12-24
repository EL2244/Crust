import Refine.MoulinHelpedSealed.WitnessRun
import MoulinHelped.Sealed.OnBytes.Unhit.Statement
import Common.Threshold.Refused.Statement.Deaf
/-! # The sealed game of helped Moulin on the code with no copy and no repeated draw

The bounds of `Statement` count a win only while each session keeps an honest signer on one line. Here that condition leaves the goal. The attacker copies no process and names no period and seed twice
at one machine, as in Theorem A of proofs/resets-moulin-majority.md. The bounds are those of `Statement`, with one more term for a collision among the first 64 bytes of Hash, XOF and
PRF. The set-up, the duties of the caller and the other limits stay. The condition is on the program: it holds on each path, for each reply, and refused starts count. A source that gives fresh uniform seeds meets it but for a
repeat among them, a step that is by hand. In `Unforgeable` and `UnforgeableQuantum` commands to move a key can still make it count as lost. `Plain` removes this for classical calls alone, and no claim here is on secrets against calls in superposition. -/
noncomputable section
namespace Refine.MoulinHelpedSealed.Unhit
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof
open MoulinHelped.Sessions (types)
open Refine.Helped (Tables Rest upper)
variable {G : Setup} {V α : Type}

abbrev Used (G : Setup) := List (Party G × Fin (2 ^ 64) × Dig)
/-- The draws after a call, or none if it copies a process or repeats a draw. -/
def after (s : Used G) : Call G V → Option (Used G)
  | .step _ _ (.inr (.copy ..)) => none
  | .step i _ (.inr (.open _ _ period seed)) => if (i, period, seed) ∈ s then none else some ((i, period, seed) :: s)
  | _ => some s
/-- On each path the program makes no copy and repeats no draw. -/
def Clean : Prog (Call G V) Call.Reply α → Used G → Prop
  | .ret _, _ => True
  | .draw p k, s => ∀ b ∈ p.support, Clean (k b) s
  | .ask x k, s => ∃ s' ∈ after s x, ∀ r, Clean (k r) s'
/-- The chance that a call does not return, or that the goal is reached. -/
def chanceAll (N : Setting G V) (K : Kem) (r : Rest) (win : Goal (layered N.form) α) (A : Adversary G V α) : ℝ :=
  upper fun d => playWith N (tablesOf K r d) (fun _ => True) win A True
/-- What such an attacker wins on the code is won on bytes within the budget, but for a collision. -/
def Transfer : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) K r (v : Gains) M, Suits N → Refine.Helped.Sized K → let e := v.collide 1 (hashed G M) (1 / 2 ^ 512)
  (∀ level A, (∀ i, Clean (A i) []) → v.Bounds Call.isOra A → Sends Call.isOra A M →
    chanceAll N K r ((model N.form).unapproved level) A ≤ forgeryOnBytes N level (lifted N A) + e) ∧
  ∀ A, (∀ i, Clean (A i) []) → v.Bounds Call.isOra A → Sends Call.isOra A M → chanceAll N K r found A ≤ exposureOnBytes N (lifted N A) + e
/-- Forgery on the code, against a classical attacker with n calls and M steps. -/
def Unforgeable : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) K r n₀ M₀ S₀ n M (level : Fin 5) A, Suits N → Refine.Helped.Sized K →
  Fits N.form n₀ M₀ S₀ (n + 4 * M) M → (∀ i, Clean (A i) []) → (∀ i, Law.Calls Call.isOra (A i) n) → Sends Call.isOra A M → let c := n + 4 * M + n₀ + own G M
  chanceAll N K r ((model N.form).unapproved level) A ≤
    loss G (fun κ => World.rom.nma65 true (forgerProbed G κ ((unlayer N.form).run ((relay N _).run (lifted N A)))) + fixedPoint c (moves M₀ M)) +
    collision c (moves M₀ M) + addedTerm (.counted (n + 4 * M)) G (n₀ + own G M) M₀ M + 1 / 2 ^ 2000 + (Gains.counted n).collide 1 (hashed G M) (1 / 2 ^ 512)
/-- Keys and shares on the code. -/
def Secret : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) K r n₀ M₀ S₀ n M pre A, Suits N → Refine.Helped.Sized K →
  Fits N.form n₀ M₀ S₀ (n + 4 * M) M → (∀ i, Clean (A i) []) → (∀ i, Law.Calls Call.isOra (A i) n) → Sends Call.isOra A M → let c := n + 4 * M + n₀ + own G M
  chanceAll N K r found A ≤ loss G (fun κ => resigned G ((exposing N.form).run ((relay N _).run (lifted N A))) pre κ + fixedPoint c (moves M₀ M)) +
    addedTerm (.counted (n + 4 * M)) G (n₀ + own G M) M₀ M + 1 / 2 ^ 2000 + (Gains.counted n).collide 1 (hashed G M) (1 / 2 ^ 512)
/-- Forgery on the code, against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) K r n₀ M₀ S₀ n d h M (level : Fin 5)
  (A : Quantum.Attacker _ (Call G V) Call.Reply (Forgery (types G V))), Suits N → Refine.Helped.Sized K →
  Fits N.form n₀ M₀ S₀ (2 * (n + d + h) + 4 * M) M → (∀ i, Clean (A.shadow i) []) → A.Caps Call.isOra 1 n d h → Sends Call.isOra A.shadow M →
  let L := moves M₀ M + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := n₀ + own G M
  Near (chanceAll N K r ((model N.form).unapproved level) A.shadow)
    (loss G (fun κ => World.rom.nma65 true (forgerProbed G κ ((unlayer N.form).run ((relay N _).run (lifted N A.shadow)))) +
      v.search 1 (c + 4096 * L) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * L) (1 / 2 ^ 512)) (rootTerm v G c M)
    (addedTerm v G c M₀ M + 1 / 2 ^ 2000 + (Gains.quantum n d h).collide 1 (hashed G M) (1 / 2 ^ 512))
/-- The same where commands to move a key, which the caller drops, do not make it count as lost (as in `Refused/Statement`), so that no move of such an attacker voids the claim. -/
def Plain : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) K r n₀ M₀ S₀ n M (level : Fin 5) A, Suits N → Refine.Helped.Sized K →
  Fits N.form n₀ M₀ S₀ (n + 4 * M) M → (∀ i, Clean (A i) []) → (∀ i, Law.Calls Call.isOra (A i) n) → Sends Call.isOra A M → let c := n + 4 * M + n₀ + own G M
  chanceAll N K r ((model N.form).unapproved level).voided A ≤
    loss G (fun κ => World.rom.nma65 true (forgerProbed G κ ((unlayer N.form).run ((relay N _).run ((onBytes N).swap.run (lifted N A))))) + fixedPoint c (moves M₀ M)) +
    collision c (moves M₀ M) + addedTerm (.counted (n + 4 * M)) G (n₀ + own G M) M₀ M + 1 / 2 ^ 2000 + (Gains.counted n).collide 1 (hashed G M) (1 / 2 ^ 512)
/-- The calls of the run that signs make no copy and repeat no draw. -/
def SignsClean : Prop := ∀ key task B W r, Clean (calls key task B W r) []
/-- A copy and a repeated draw each break the condition. No forgery is shown. -/
def Binds : Prop := ∀ (G : Setup) (V : Type) (i : Party G) run p p' task task' period seed,
  ¬ Clean (.ask (.step i run (.inr (.copy p p'))) fun _ => .ret () : Prog (Call G V) Call.Reply Unit) [] ∧
  ¬ Clean (.ask (.step i run (.inr (.open p task period seed))) fun _ => .ask (.step i run (.inr (.open p' task' period seed))) fun _ => .ret () :
    Prog (Call G V) Call.Reply Unit) []
/-- Among up to 2^15 machines at 2^59 steps, the new term is at most 2^-256 at 2^128 classical calls, and 2^-180 at 2^128 calls in 2^32 layers beside 2^64 classical ones. -/
def Small : Prop := ∀ G : Setup, G.n ≤ 2 ^ 15 → (Gains.counted (2 ^ 128)).collide 1 (hashed G (2 ^ 59)) (1 / 2 ^ 512) ≤ 1 / 2 ^ 256 ∧
  (Gains.quantum (2 ^ 128) (2 ^ 32) (2 ^ 64)).collide 1 (hashed G (2 ^ 59)) (1 / 2 ^ 512) ≤ 1 / 2 ^ 180
end Refine.MoulinHelpedSealed.Unhit
