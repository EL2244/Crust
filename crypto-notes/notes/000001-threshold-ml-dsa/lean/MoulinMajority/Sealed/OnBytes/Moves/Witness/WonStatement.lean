import MoulinMajority.Sealed.OnBytes.Moves.Gate.Statement
/-! # The goals on forgery can be won after a move -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Making
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof

/-- The chance of each goal on bytes is above 0, in the game with trust in its goals and in the game under the rule, for a key whose first store for another committee is at a member, in a resharing, after the first five steps of all members of both committees, where a step that drops would count. There is no credit for a
ciphertext with two secrets or for two values under one name. In the proof all machines are honest, H is constant on the path, and the key is 0. -/
def Won : Prop := ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (A : Threshold.Adversary (onBytes T K G) Claim), G.Ok ∧ RealKem.Sized K ∧ Even K ∧ T.Codes G ∧ K.fail = 0 ∧
  let plain : Model (onBytes T K G) := .static fun c => c.T - 1
  ∀ x ∈ [(plain, forged), (plain, forgedHere), (vetting T K G, forgedFree), (vetting T K G, forgedHereFree)], 0 < x.1.adv (.random (Octet.law G)) G.corrupt
    (fun a g => let c := RealKem.plain (asRead g); let key := a.1
      (· ∧ ∃ ρ rid, ρ ≠ key.committee ∧ Handover c.log key ρ rid) <$> (x.2 a c).via (T.oracle (fun _ => []) (fun _ => []) fun _ => [])) A
end MoulinMajority.Sealed.OnBytes.Moves.Making
