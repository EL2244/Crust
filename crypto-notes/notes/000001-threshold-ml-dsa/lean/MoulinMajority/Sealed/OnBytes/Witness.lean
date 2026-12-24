import MoulinMajority.Sealed.OnBytes.Statement
/-! # Witnesses and controls for the sealed game on bytes

The premises can be met, honest parties accept the bytes of a task, a false sum of tags stops a process at each table of Hash, XOF and PRF,
and the goal of the adversary can be reached.

Limits. The witnesses choose the oracles, so they bound no chance from below, beyond 0. The forgery takes no step: at a constant hash H and the key 0 a signature needs
no signer, so it tests the goal and not the layer. With a protected key the caps leave room for one step alone,
and large caps are met with no key. `OnBytes/WitnessRun` carries a batch and an online phase on bytes to a signature. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Sessions (types holding)
open Shared.Games Moulin.Proof

/-- The premises hold with room for one step, and the set-up can end with a protected key. Its committee has as many corrupt parties as it
bears. Some bytes name a batch of the whole committee under this key, pass the tests on both hashes, and each honest party admits the batch. -/
def Met : Prop := ∃ (G : Setup) (N : Setting G Unit) (n₀ M₀ S₀ : ℕ) (o : (z : Octet G) → Octet.Ans G z), Fits N.form n₀ M₀ S₀ (2 ^ 128 + 4 * 1) 1 ∧ N.Apart ∧
  ∃ y ∈ (fixed o (onBytes N).setup).support, ∃ key ∈ y.1.1, let t : Task G := .batch (G.members N.home) key 4
    (model N.form).Protects ⟨y.1, G.corrupt.toList.map .corrupt⟩ true (holding G Unit N.level y.1.1 key) ∧ 0 < G.f N.home ∧
    #(G.members N.home ∩ G.corrupt) = G.f N.home ∧ (∀ j ∈ G.members N.home \ G.corrupt, Admits j (y.2.1 j).1.1 t) ∧
    ∃ task parts, N.task y.1.1 parts = some t ∧ fixed o (N.order y.1.1 (.open 0 task 0 0)) = .pure (.start 0 t (2 ^ 65, 0) parts)
/-- The sizes leave room for 2^56 steps among 128 parties, and the added terms are then small. -/
def Roomy : Prop := ∃ (G : Setup) (N : Setting G Unit), #(G.members N.home) = 128 ∧ Fits N.form 0 0 0 (2 ^ 128 + 4 * 2 ^ 56) (2 ^ 56) ∧ N.Apart ∧
  addedTerm (.counted (2 ^ 128 + 4 * 2 ^ 56)) G (own G (2 ^ 56)) (2 ^ 56) + 1 / 2 ^ 2000 ≤ (1 / 2 ^ 190 : ℝ)
/-- At the same sizes, with 2^128 calls in superposition in 2^32 layers and 2^64 classical calls, the terms are small. -/
def RoomyQuantum : Prop := ∃ (G : Setup) (N : Setting G Unit), #(G.members N.home) = 128 ∧
  Fits N.form 0 0 0 (2 * (2 ^ 128 + 2 ^ 32 + 2 ^ 64) + 4 * 2 ^ 56) (2 ^ 56) ∧ N.Apart ∧
  let v := (Gains.quantum (2 ^ 128) (2 ^ 32) (2 ^ 64)).under (· + 1) (4 * 2 ^ 56)
  rootTerm v G (own G (2 ^ 56)) (2 ^ 56) ≤ (1 / 2 ^ 98 : ℝ) ∧ addedTerm v G (own G (2 ^ 56)) (2 ^ 56) + 1 / 2 ^ 2000 ≤ (1 / 2 ^ 184 : ℝ)
/-- From round 3 on, at each table, a reply drops the process unless the 48 bytes before its list of hashes are the sum of the first 48 bytes of
PRF under each pair key at the label view tag. The process then says nothing. -/
def NeedsSum : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) (o : (z : Octet G) → Octet.Ans G z) (a : Proc G) i keys hedge l armed (y : Bytes),
  let s := taggers a.t a.depth; a.live → a.waits → ¬ ready a.memory → 2 ≤ a.depth → i ∈ G.members N.home → s ⊆ G.members N.home →
  block 48 (y.drop (y.length - 64 * #s - 48)) 0 ≠
    total ((others s i).map fun j k => (o (.inr (.inl (prfIn (keys j) "view tag" [num j, num i, List.ofFn a.th]))) : Stream) ⟨k, k.2.trans (by norm_num)⟩) →
  fixed o (((a.reads i N.form l (.reply y) >>= a.take i N.form l armed).via (Want.real i keys hedge)).via N.oracle) =
    .pure (some (.nothing, { a with live := false }))
/-- For some set-up that starts no batch and some adversary, the chance of a forgery on bytes within the budget is above 0 at each level. -/
def Wins : Prop := ∃ (G : Setup) (N : Setting G Unit) (A : Threshold.Adversary (onBytes N) (Forgery (types G Unit))), G.Ok ∧ N.Apart ∧
  Law.Calls Sessions.startsBatch N.form.driver 0 ∧ ∀ level, 0 < forgeryOnBytes N level A
end MoulinMajority.Sealed.OnBytes
