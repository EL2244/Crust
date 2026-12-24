import Refine.MoulinSealedBound.Fresh.Statement
import Refine.MoulinSealedBound.WitnessAtSize
import MoulinMajority.Sealed.OnBytes.Ids.Counts
/-! # The sealed game on the code, with no copy and no repeated draw, counted in starts

The bounds of `Fresh/Statement` charge a batch of 32 attempts to each step, and so end at 2^59 steps. Here the attacker asks for at most S starts of batches over all machines, and for at most T at the least
honest signer (the one with the lowest index) of the batch that the start names, refused starts included. The caps ask for room for S + 1 batches and for the attempts of T + 1 batches, so they allow S = 2^64 - 1, T = 2^59 - 1 and 2^78 steps. No count
and no budget stands in the goal. A batch of 32 takes one start at each honest party and one at its least honest signer, so among 25 parties these counts hold 2^59 - 1 batches, or about 2^64 attempts and 2^63.2 signatures, in about 2^71 steps.

Limits. Those of `Fresh/Statement` but for the cap on steps and the lack of a quantum claim on secrets: the set-up over ideal channels, the duties of the caller, no copy and no repeated draw. A start needs no approval here, so about 2^59 starts at one honest machine, refused and failed ones included, leave the premises for all keys, and each is charged 32 attempts. The code does not count starts, so the caps on them
are duties of the callers. No machine knows whether it is the least honest signer. At 17 of 25, a cap at each machine gives 2^59 - 1 batches if one signing set is fixed, and about 2^56 otherwise (by hand).
The terms grow with the steps. Work is not counted. The reduction as written is cubic in the steps and voids the key-only term from about 2^53 steps over 2^23 keys and 2^60 for one run of key generation (2^47 and 2^55 at the quantum price, by hand), so above
these counts, and at those of `AtSize` for each r, the claims have content only for a reduction with indexed tables, which is not written. The counts of steps take no
call. At 2^128 calls the scans of its lists alone void the sum from about 2^25 steps and the term of one key from about 2^48 (2^7 and 2^30 at the quantum price, for calls
in superposition), with private oracles free. With no step the relay voids the sum from about 2^110 calls on whole streams, or 2^92 in superposition. `AtSize` plays no
move, no run within `Paced` is shown, and no quantum figure is given. -/
noncomputable section
namespace Refine.MoulinSealedBound.Starts
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinMajority.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sessions (types)
open MoulinMajority.Sealed.OnBytes.Ids (Least Suffices)
open Refine.MoulinSealedBound.Fresh (Sound free)
variable {G : Setup} {V : Type}

/-- The call asks for a start. -/
def opens : Call G V → Bool | .step _ _ (.inr (.open ..)) => true | _ => false
/-- The call asks for a start at the least honest signer of the batch that its bytes name. -/
def leads (N : Setting G V) : Call G V → Bool
  | .step i _ (.inr (.open _ task ..)) => decide (∃ pub t, (decodeParts task).bind (N.task pub) = some t ∧ Least i t) | _ => false
/-- At most M steps, S starts and T starts at a least honest signer, with no copy and no repeated draw. -/
def Paced {α : Type} (N : Setting G V) (A : Adversary G V α) (M S T : ℕ) : Prop :=
  Sends Call.isOra A M ∧ ∀ i, Law.Calls opens (A i) S ∧ Law.Calls (leads N) (A i) T ∧ Sound (A i) []
/-- Forgery, against a classical attacker with n calls. -/
def Unforgeable : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) K r n₀ M₀ S₀ S T n M (level : Fin 5) A, Suits N → Refine.Moulin.Sized K →
  Suffices N.form n₀ M₀ S₀ S T (n + 4 * M) M → (∀ i, Law.Calls Call.isOra (A i) n) → Paced N A M S T → let c := n + 4 * M + n₀ + own G M
  free N K r ((model N.form).unapproved level).voided A ≤
    loss G (fun κ => World.rom.nma65 true (forger G κ ((unlayer N.form).run ((relay N _).run ((onBytes N).swap.run (lifted N A))))) + fixedPoint c (moves M₀ M)) +
    collision c (moves M₀ M) + addedTerm (.counted (n + 4 * M)) G (n₀ + own G M) M + forkTerm (.counted (n + 4 * M)) G M + 2 / 2 ^ 2000
/-- Keys and shares. -/
def Secret : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) K r n₀ M₀ S₀ S T n M pre A, Suits N → Refine.Moulin.Sized K →
  Suffices N.form n₀ M₀ S₀ S T (n + 4 * M) M → (∀ i, Law.Calls Call.isOra (A i) n) → Paced N A M S T → let c := n + 4 * M + n₀ + own G M
  free N K r found A ≤ loss G (fun κ => resigned G ((exposing N.form).run ((relay N _).run (lifted N A))) pre κ + fixedPoint c (moves M₀ M)) +
    addedTerm (.counted (n + 4 * M)) G (n₀ + own G M) M + forkTerm (.counted (n + 4 * M)) G M + 2 / 2 ^ 2000
/-- Forgery, against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) K r n₀ M₀ S₀ S T n d h M (level : Fin 5)
  (A : Quantum.Attacker _ (Call G V) Call.Reply (Forgery (types G V))), Suits N → Refine.Moulin.Sized K →
  Suffices N.form n₀ M₀ S₀ S T (2 * (n + d + h) + 4 * M) M → A.Caps Call.isOra 1 n d h → Paced N A.shadow M S T →
  let L := moves M₀ M + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := n₀ + own G M
  free N K r ((model N.form).unapproved level).voided A.shadow ≤
    (√(loss G (fun κ => World.rom.nma65 true (forger G κ ((unlayer N.form).run ((relay N _).run ((onBytes N).swap.run (lifted N A.shadow))))) +
      v.search 1 (c + 4096 * L) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * L) (1 / 2 ^ 512) + (addedTerm v G c M + 1 / 2 ^ 2000)) + rootTerm v G c M) ^ 2 +
    (forkRoot v G M + √(forkTerm v G M)) ^ 2 + 1 / 2 ^ 2000
/-- Keys and shares, against calls in superposition. -/
def SecretQuantum : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) K r n₀ M₀ S₀ S T n d h M pre
  (A : Quantum.Attacker _ (Call G V) Call.Reply Guess), Suits N → Refine.Moulin.Sized K →
  Suffices N.form n₀ M₀ S₀ S T (2 * (n + d + h) + 4 * M) M → A.Caps Call.isOra 1 n d h → Paced N A.shadow M S T →
  let L := moves M₀ M + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := n₀ + own G M
  free N K r found A.shadow ≤ (√((loss G fun κ => resigned G ((exposing N.form).run ((relay N _).run (lifted N A.shadow))) pre κ +
    v.search 1 (c + 4096 * L) (1 / 2 ^ 512)) + (addedTerm v G c M + 1 / 2 ^ 2000)) + rootTerm v G c M) ^ 2 + (forkRoot v G M + √(forkTerm v G M)) ^ 2 + 1 / 2 ^ 2000
/-- At 17 of 25 with 8 corrupt signers, after the set-up of `WitnessAtSize`, which ends with a kept key but for ε, the premises hold at 2^64 - 1 starts, 2^59 - 1 of them at a least honest signer, 2^72 steps and 2^128 calls,
and the bound is r (1.07 (Y + 2^-383)^(511/512) + 2^-133) + 2^-177, where Y bounds each key-only forger. -/
def AtSizeOf (r : ℕ) (ε : ℝ) : Prop := System.Platform.numBits = 64 → ∀ z, ∃ (N : Setting (sized r) (Known r)) (n₀ M₀ S₀ : ℕ), N.driver = making r z ∧
  Suits N ∧ Suffices N.form n₀ M₀ S₀ (2 ^ 64 - 1) (2 ^ 59 - 1) (2 ^ 128 + 4 * 2 ^ 72) (2 ^ 72) ∧
  (Model.static fun c => c.T - 1 : Model (onBytes N)).adv (.random (Octet.law _)) (sized r).corrupt
    (fun _ g => pure (¬ ∃ key, Kept N g.log.pub (fun j => (g.state j).1) key)) (fun _ => pure ()) ≤ ε ∧
  ∀ K rest (level : Fin 5) A (Y : ℝ), Refine.Moulin.Sized K → (∀ i, Law.Calls Call.isOra (A i) (2 ^ 128)) → Paced N A (2 ^ 72) (2 ^ 64 - 1) (2 ^ 59 - 1) →
    (∀ κ < r, World.rom.nma65 true (forger _ κ ((unlayer N.form).run ((relay N _).run ((onBytes N).swap.run (lifted N A))))) ≤ Y) →
    free N K rest ((model N.form).unapproved level).voided A ≤ r * (1.07 * (Y + 1 / 2 ^ 383) ^ (511 / 512 : ℝ) + 1 / 2 ^ 133) + 1 / 2 ^ 177
/-- With up to 2,048 runs of key generation. -/
def AtSize : Prop := AtSizeOf 2048 (1 / 2 ^ 88)
end Refine.MoulinSealedBound.Starts
