import MoulinHelped.Sealed.Keys.Claims
/-! # Helped Moulin under the sealed layer, with key runs: one identifier gives one public key

The scheme, the budget, the caps and the terms are those of `Keys/Claims`, whose limits hold here too. While each session has a good party and the
caps hold, what honest parties store does not split, but for the terms of the layer: sharings from one key generation carry one public key, also
after resharings, one run gives one public part, and a party holds one share under a public part. No assumption on lattices enters.

The claims do not say that the shares of different parties lie on one polynomial, or that they fit the public key. `Keys/Stored` has this, with the terms of the
game over ideal channels. The stored pair keys are not compared, where Lemma 2 of proofs/resets-moulin-majority.md
says that both ends hold one key. No control shows a run in which the stores split. At 2^128 calls in 2^32 layers each chance up to 2^-94 meets the
quantum bound. -/
noncomputable section
namespace MoulinHelped.Sealed.Keys
open MoulinMajority Classical Common Common.Threshold
variable {G : Setup} {W : Wire G}

/-- Two stored public parts have one number of a key and two public keys, or one number of a run and differ, or an honest party holds two
shares under one public part. -/
def Split (g : Config (layered W)) : Prop :=
  (∃ k k', Stored g.log k ∧ Stored g.log k' ∧ (k'.keyNo = k.keyNo ∧ (k'.rho, k'.t) ≠ (k.rho, k.t) ∨ k'.runNo = k.runNo ∧ k' ≠ k)) ∨
  ∃ i, ¬ g.log.Corrupt i ∧ ∃ y ∈ (g.state i).2.records, ∃ y' ∈ (g.state i).2.records, y'.1 = y.1 ∧ y'.2.1 ≠ y.2.1
/-- The chance of a split, within the budget and the caps. -/
def splitting (W : Wire G) (A : Threshold.Adversary (layered W) Unit) : ℝ :=
  (model W).adv (.random (Oracle.law G)) G.corrupt (fun _ g => pure (Split g ∧ Budget g.log ∧ Capped g.log)) A
/-- Against a classical adversary with n calls. -/
def OneKey : Prop := ∀ (G : Setup) (W : Wire G) n M A, Room G M → M ≤ 2 ^ 64 → (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) →
  Sends Threshold.Move.isOracle A M → splitting W A ≤ addedTerm (.counted n) G (own G M) M
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def OneKeyQuantum : Prop := ∀ (G : Setup) (W : Wire G) n d h M (A : Quantum.Attacker _ (Threshold.Move (layered W)) Threshold.Move.Reply Unit),
  Room G M → M ≤ 2 ^ 64 → A.Caps Threshold.Move.isOracle 1 n d h → Sends Threshold.Move.isOracle A.shadow M → let v := Gains.quantum n d h
  Near (splitting W A.shadow) 0 (rootTerm v G (own G M) M) (addedTerm v G (own G M) M)
end MoulinHelped.Sealed.Keys
