import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Proof.PostPut
import MoulinHelped.Witness.Runs.ReadyAll
open Common Moulin MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

def spreadRest (t : Task G) (i : Party G) (n : ℕ × ℕ) (more : OutputShares → Vals) (own : ℕ → Vals) : PostCommit G (Vals × Vals) := do
  let g := (ceilDiv n.1 (t.f + 1), ceilDiv n.2 (t.f + 1))
  let c ← fitted t.parties t.f (← listing i t.parties t.parties fun o => cat g (own 0) (more o))
  pure (cut n fun k => c (k % (t.f + 1)) (k / (t.f + 1)), skip g (c 0))

def loadTail (t : Task G) (key : KeyInfo) (word : Vals) (told : ℕ → Option (ℕ → Fp)) (p : Vals × Vals) : PostCommit G ReadyBatch :=
  match p with
  | (d, _) => do
    let A ← ask (.matrix key.rho)
    pure ⟨key, A, fun k => (d k).1, fun τ => (told τ).map fun x => fun k => (word (1536 * τ + k)).2 + Common.image A (rounded t x 0) k⟩

theorem batchQ_shape (t : Task G) (key : KeyInfo) (D₀ : Transcript G) (told : ℕ → Option (ℕ → Fp)) (j : Party G) :
    ∃ F k, batchQ t key D₀ told j = .send F k ∧ F.spread = true ∧
      (∀ o, F.body o = { toCoordinator := cut (2816, 0) (o Output.key - o Output.keyMask), entry := fun j' => if j' ∈ t.parties then codeword t.f (cut (2816, 0) (o Output.key - o Output.keyMask)) (G.point j') else 0 }) ∧
      ∀ r l, k r l = some <$> ((fitted t.parties t.f l >>= spreadRest t j (2816, 0) 0) >>= loadTail t key (D₀.reply 4).word told) := by
  refine ⟨_, _, rfl, rfl, fun o => rfl, fun r l => ?_⟩
  rfl
end MoulinHelped.Witness
