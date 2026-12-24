import NilasRoot.Statement.Families
import MoulinMajority.Threshold.Claims
/-! # Majority Moulin as a root

The join of `NilasRoot.Statement.Families` for one more root, whose parties are corrupted at the start, at most `(T - 1)/2` of each
committee. At level 4 a certificate needs one request that all its honest signers took through their approvers. Commands to move the key can end the count, as there, and `NilasRoot/Refused` restates the join.

What this join leaves out, beside what the scheme's threshold game leaves out:
- The game has one ideal resource. It holds the links, the streams of each pair, the secret memory of honest parties, exact
  samplers and the caps on runs. The scheme has key generation, batches, resharing and the online phase of six rounds, with
  no sealed layer, and the game on bytes is not joined. No honest run of a join under this root is shown.
- Replies are infinite sequences whose equality is decided by choice, so each reduction has its meaning for replies that are
  finite and written out.
- The reduction that plays this root draws the streams of all pairs of parties for each session, which the count of calls does
  not show. They can be drawn at first use.
- No bound for quantum adversaries reaches the root's term. -/
noncomputable section
namespace NilasRoot
open Classical Function Common Common.Threshold

open Moulin.Proof.Box in
abbrev majorityOracles : Oracles := ⟨Ora, Ora.Ans, Ora.law⟩
/-- Only `H` is shared. ExpandA and the oracle of weights stay the root's own, though a deployment has one SHAKE128 for the matrices
of the root, of the certified keys and of the identity keys. -/
def majorityHash : sharedH.Among majorityOracles := ⟨.h, fun _ _ h => by cases h; rfl, fun _ => rfl, fun _ => PMF.map_id _⟩
abbrev majorityRoot (G : MoulinMajority.Setup) (level : Fin 5) := Root.scheme majorityHash (MoulinMajority.Threshold.model G) G.corrupt id level
/-- At each level the root's term is at most the chance of a forgery in the scheme's game. -/
def UnderMoulinMajority : Prop := ∀ G level B, (majorityRoot G level).forge B ≤ MoulinMajority.Threshold.forgery G level (inScheme B)
/-- A step of the root makes at most 1,024 calls of its oracles, on every branch, so the counted claims and `AtRows` apply, and the
count that `Reductions` asks for is met. -/
def MoulinMajorityWorks : Prop := ∀ G level own, (majorityRoot G level).toChallenger.Works true (own || ·.isLeft) 1024
/-- The root's term down to key-only forgery of ML-DSA-65 on ideal draws and with all of `t` shown, at the factor 1.07 and the power
511/512, for a classical adversary with `n` calls and `M` moves (`UnforgeableFromStandard` has the standard's key, and
`ForgerIsAlgorithm` counts the forger's calls). `G.Ok` asks for `3 ≤ T ≤ N ≤ 128`, the small parameter set and the bound on corrupt
parties in each committee, `Sizes` caps moves, batches and attempts, and the collision term is void from about `2^256` calls. The loss sums
over the allowed starts of key generation, refused and aborted ones too, each with a term `2^-133`. So its floor is `2^-110` at the
cap of `2^23` starts, also for a root with one key. -/
def MoulinMajorityBound : Prop := ∀ (G : MoulinMajority.Setup) level (M n : ℕ) B, G.Ok → MoulinMajority.Clean.Sizes G (5 * (M + 2)) → n ≤ 2 ^ 258 →
  (∀ i, Within false Sum.isLeft (B i) n ∧ Within false (!·.isLeft) (B i) M) →
  (majorityRoot G level).forge B ≤
    MoulinMajority.loss G (fun κ => World.rom.nma65 true (MoulinMajority.forger G κ ((MoulinMajority.Threshold.toGame G).run (inScheme B))) +
      MoulinMajority.fixedPoint n (5 * (M + 2))) + MoulinMajority.collision n (5 * (M + 2))
end NilasRoot
