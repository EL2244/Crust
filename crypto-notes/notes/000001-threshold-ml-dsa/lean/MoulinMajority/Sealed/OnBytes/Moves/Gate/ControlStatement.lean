import MoulinMajority.Sealed.OnBytes.Moves.Witness.SignsStatement
/-! # Controls for the gate, and for shares under the rule that refuses an untrusted start -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Making
open Common Common.Threshold Shared.Games Moulin.Proof
/-- At chosen tables, a network meets the goals on early stores of both games on one path, with neither of the two events that count as wins. In the proof the KEM hides nothing, the tags are 0, one machine stores in a
key generation, and the set-up does not meet the premises on counts. No control shows an early store in a move. -/
def Early : Prop := ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (o : _) (l : _), G.Ok ∧ RealKem.Sized K ∧ K.fail = 0 ∧ Even K ∧ T.Codes G ∧
  ∃ y ∈ (fixed o ((vetting T K G).play G.corrupt fun _ => telling T K l)).support,
    y ∈ (fixed o ((Model.static fun c => c.T - 1 : Model (onBytes T K G)).play G.corrupt fun _ => telling T K l)).support ∧ ¬ RealKem.Twice K (wire G) (asRead y.2) ∧ ¬ Split y.2 ∧
    ungated () (RealKem.plain (asRead y.2)) = pure True ∧ ungatedFree () (RealKem.plain (asRead y.2)) = pure True
/-- Some adversary names a share with a chance above 0, with no credit for a key or for these two events. -/
def ShareNamed : Prop := ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (A : Threshold.Adversary (onBytes T K G) (Guess G)), G.Ok ∧ RealKem.Sized K ∧ Even K ∧ T.Codes G ∧ K.fail = 0 ∧
  0 < (vetting T K G).adv (.random (Octet.law G)) G.corrupt (fun a g => (· ∧ ¬ a matches .key ..) <$> (exposedFree a (RealKem.plain (asRead g))).via (T.oracle (fun _ => []) (fun _ => []) fun _ => [])) A
end MoulinMajority.Sealed.OnBytes.Moves.Making
