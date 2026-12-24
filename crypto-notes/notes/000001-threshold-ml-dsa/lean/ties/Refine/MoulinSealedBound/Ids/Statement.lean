import Refine.MoulinSealedBound.Statement
import MoulinMajority.Sealed.OnBytes.Ids.Statement
/-! # The sealed game on the code, counted in identifiers

The bounds of `Refine/MoulinSealedBound/Statement` stop at 2^59 steps, since each step is charged a batch and 32 attempts. Here a forgery or a right secret counts
while the code at honest parties has stepped under at most S identifiers, as in `MoulinMajority/Sealed/OnBytes/Ids/Statement`. A call that does not return
counts at each time. The caps allow 2^59 - 1 identifiers, each a batch of up to 32 attempts with room for a run at each machine, and 2^78 steps (2^77 for the
caller of the specification). The code keeps no such count, and nothing is claimed on forgery or secrets once S is passed. Two steps at one honest party make a new
identifier with no approval, so about 2^60 steps void these claims for all keys. The terms grow with the steps. The work of the relay and of the reduction is not
counted: as written it voids the key-only term from about 2^53 steps over 2^23 keys and 2^60 for one run of key generation (2^47 and 2^55 at the quantum price), whatever S is, by
hand. The counts of steps take no call. At 2^128 calls the scans of its lists alone void the sum from about 2^25 steps and the term of one key from about 2^48 (2^7 and
2^30 at the quantum price, for calls in superposition), with private oracles free. With no step the relay voids the sum from about 2^110 calls on whole streams, or 2^92
in superposition. The claims Transfer, Borne and Refused name the goals without the count. The game, the caller and all other limits are those of that statement. -/
noncomputable section
namespace Refine.MoulinSealedBound.Ids
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinMajority.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sessions (types)
open MoulinMajority.Sealed.OnBytes.Ids (fewIds)

/-- Forgery on the code, against a classical attacker with n calls and M steps. -/
def Unforgeable : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) K r n₀ M₀ S₀ S n M (level : Fin 5) A, Suits N → Refine.Moulin.Sized K →
  Sealed.OnBytes.Ids.Fits N.form n₀ M₀ S₀ S (n + 4 * M) M → (∀ i, Law.Calls Call.isOra (A i) n) → Sends Call.isOra A M → let c := n + 4 * M + n₀ + own G M
  chance N K r (fewIds S ((model N.form).unapproved level)) A ≤
    loss G (fun κ => World.rom.nma65 true (forger G κ ((unlayer N.form).run ((relay N _).run (lifted N A)))) + fixedPoint c (moves M₀ M)) +
    collision c (moves M₀ M) + addedTerm (.counted (n + 4 * M)) G (n₀ + own G M) M + 1 / 2 ^ 2000
/-- Keys and shares on the code. -/
def Secret : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) K r n₀ M₀ S₀ S n M pre A, Suits N → Refine.Moulin.Sized K →
  Sealed.OnBytes.Ids.Fits N.form n₀ M₀ S₀ S (n + 4 * M) M → (∀ i, Law.Calls Call.isOra (A i) n) → Sends Call.isOra A M → let c := n + 4 * M + n₀ + own G M
  chance N K r (fewIds S found) A ≤ loss G (fun κ => resigned G ((exposing N.form).run ((relay N _).run (lifted N A))) pre κ + fixedPoint c (moves M₀ M)) +
    addedTerm (.counted (n + 4 * M)) G (n₀ + own G M) M + 1 / 2 ^ 2000
/-- Forgery on the code, against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) K r n₀ M₀ S₀ S n d h M (level : Fin 5)
  (A : Quantum.Attacker _ (Call G V) Call.Reply (Forgery (types G V))), Suits N → Refine.Moulin.Sized K →
  Sealed.OnBytes.Ids.Fits N.form n₀ M₀ S₀ S (2 * (n + d + h) + 4 * M) M → A.Caps Call.isOra 1 n d h → Sends Call.isOra A.shadow M →
  let L := moves M₀ M + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := n₀ + own G M
  Near (chance N K r (fewIds S ((model N.form).unapproved level)) A.shadow)
    (loss G (fun κ => World.rom.nma65 true (forger G κ ((unlayer N.form).run ((relay N _).run (lifted N A.shadow)))) +
      v.search 1 (c + 4096 * L) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * L) (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M + 1 / 2 ^ 2000)
/-- Keys and shares on the code, against calls in superposition. -/
def SecretQuantum : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) K r n₀ M₀ S₀ S n d h M pre
  (A : Quantum.Attacker _ (Call G V) Call.Reply Guess), Suits N → Refine.Moulin.Sized K →
  Sealed.OnBytes.Ids.Fits N.form n₀ M₀ S₀ S (2 * (n + d + h) + 4 * M) M → A.Caps Call.isOra 1 n d h → Sends Call.isOra A.shadow M →
  let L := moves M₀ M + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := n₀ + own G M
  Near (chance N K r (fewIds S found) A.shadow) (loss G fun κ => resigned G ((exposing N.form).run ((relay N _).run (lifted N A.shadow))) pre κ +
    v.search 1 (c + 4096 * L) (1 / 2 ^ 512)) (rootTerm v G c M) (addedTerm v G c M + 1 / 2 ^ 2000)
/-- The premises leave room for 2^59 - 1 identifiers, 2^78 steps and 2^128 calls beside a corrupt party. No key is claimed, so no call of the code need run. -/
def Roomy : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (N : Setting G Unit) (n₀ M₀ S₀ : ℕ),
  Suits N ∧ G.corrupt.Nonempty ∧ Sealed.OnBytes.Ids.Fits N.form n₀ M₀ S₀ (2 ^ 59 - 1) (2 ^ 128 + 4 * 2 ^ 78) (2 ^ 78)
end Refine.MoulinSealedBound.Ids
