import Refine.MoulinSealedBound.Refused.Statement
import MoulinMajority.Sealed.OnBytes.Fresh.Statement
/-! # The sealed game on the code, with no copy and no repeated draw

The bounds of `Statement` count a win only within the budget on forks, and a command to move the key can void those on forgery. Here neither holds. The attacker still names the period and the seed of each draw,
but it copies no process and names no period and seed twice at one machine, refused starts included. Then each forgery counts, as in `Refused`, and
each right secret, at the price of the bound within the budget plus the chance of a fork (`MoulinMajority/Sealed/OnBytes/Fresh`). `ReplayForks` shows that a fork needs no luck once either condition is dropped.

Limits. Those of `Statement`, but for the budget: the set-up over ideal channels, the duties of the caller, at most 2^59 steps, and no count of work. A caller with uniform seeds repeats one with chance at
most M^2 / 2^513, and the step to it is by hand. Secrecy is stated for classical calls alone. -/
noncomputable section
namespace Refine.MoulinSealedBound.Fresh
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinMajority.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sessions (types)
open Refine.Moulin (Rest upper)
variable {G : Setup} {V α : Type}

/-- The machine, the period and the seed that a call names. -/
def named : Call G V → List (Party G × ℕ × Dig) | .step i _ (.inr (.open _ _ period seed)) => [(i, period, seed)] | _ => []
/-- On each path no call copies a process, and none names a draw of L or of an earlier call. -/
def Sound : Prog (Call G V) Call.Reply α → List (Party G × ℕ × Dig) → Prop
  | .ret _, _ => True
  | .draw p k, L => ∀ b ∈ p.support, Sound (k b) L
  | .ask x k, L => (∀ i run p p', x ≠ .step i run (.inr (.copy p p'))) ∧ (∀ z ∈ named x, z ∉ L) ∧ ∀ y, Sound (k y) (named x ++ L)
/-- The chance that a call does not return, or that the goal is reached. -/
def free (N : Setting G V) (K : Kem) (r : Rest) (win : Goal (layered N.form) α) (A : Adversary G V α) : ℝ :=
  upper fun d => playWith N (tablesOf K r d) (fun _ => True) win A True
/-- Forgery, against a classical attacker with n calls and M steps. -/
def Unforgeable : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) K r n₀ M₀ S₀ n M (level : Fin 5) A, Suits N → Refine.Moulin.Sized K →
  Fits N.form n₀ M₀ S₀ (n + 4 * M) M → (∀ i, Law.Calls Call.isOra (A i) n) → Sends Call.isOra A M → (∀ i, Sound (A i) []) → let c := n + 4 * M + n₀ + own G M
  free N K r ((model N.form).unapproved level).voided A ≤
    loss G (fun κ => World.rom.nma65 true (forger G κ ((unlayer N.form).run ((relay N _).run ((onBytes N).swap.run (lifted N A))))) + fixedPoint c (moves M₀ M)) +
    collision c (moves M₀ M) + addedTerm (.counted (n + 4 * M)) G (n₀ + own G M) M + forkTerm (.counted (n + 4 * M)) G M + 2 / 2 ^ 2000
/-- Keys and shares. -/
def Secret : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) K r n₀ M₀ S₀ n M pre A, Suits N → Refine.Moulin.Sized K →
  Fits N.form n₀ M₀ S₀ (n + 4 * M) M → (∀ i, Law.Calls Call.isOra (A i) n) → Sends Call.isOra A M → (∀ i, Sound (A i) []) → let c := n + 4 * M + n₀ + own G M
  free N K r found A ≤ loss G (fun κ => resigned G ((exposing N.form).run ((relay N _).run (lifted N A))) pre κ + fixedPoint c (moves M₀ M)) +
    addedTerm (.counted (n + 4 * M)) G (n₀ + own G M) M + forkTerm (.counted (n + 4 * M)) G M + 2 / 2 ^ 2000
/-- Forgery, against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) K r n₀ M₀ S₀ n d h M (level : Fin 5)
  (A : Quantum.Attacker _ (Call G V) Call.Reply (Forgery (types G V))), Suits N → Refine.Moulin.Sized K →
  Fits N.form n₀ M₀ S₀ (2 * (n + d + h) + 4 * M) M → A.Caps Call.isOra 1 n d h → Sends Call.isOra A.shadow M → (∀ i, Sound (A.shadow i) []) →
  let L := moves M₀ M + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := n₀ + own G M
  free N K r ((model N.form).unapproved level).voided A.shadow ≤
    (√(loss G (fun κ => World.rom.nma65 true (forger G κ ((unlayer N.form).run ((relay N _).run ((onBytes N).swap.run (lifted N A.shadow))))) +
      v.search 1 (c + 4096 * L) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * L) (1 / 2 ^ 512) + (addedTerm v G c M + 1 / 2 ^ 2000)) + rootTerm v G c M) ^ 2 +
    (forkRoot v G M + √(forkTerm v G M)) ^ 2 + 1 / 2 ^ 2000
/-- Among 25 parties, at 2^59 steps and 2^128 calls, a fork costs at most 2^-192, and at most 2^-183 for calls in superposition in 2^32 layers beside 2^64 classical calls. -/
def Figure : Prop := ∀ G : Setup, G.n = 25 → forkTerm (.counted (2 ^ 128 + 4 * 2 ^ 59)) G (2 ^ 59) ≤ 1 / 2 ^ 192 ∧
  let v := (Gains.quantum (2 ^ 128) (2 ^ 32) (2 ^ 64)).under (· + 1) (4 * 2 ^ 59); (forkRoot v G (2 ^ 59) + √(forkTerm v G (2 ^ 59))) ^ 2 ≤ 1 / 2 ^ 183
end Refine.MoulinSealedBound.Fresh
