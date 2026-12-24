import Graupel.Proof.LastMessage.MirTop
import Graupel.Proof.LastMessage.NumJoin
import Graupel.Proof.Top.OutAll
import Graupel.Proof.Top.OutMu
import Graupel.Statement.LastMessage.Claim
/-! # Graupel: the count at the last message, from the ending and the quiet caller -/
namespace Graupel.LastMessage
open Finset Common
theorem above {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N) (tn : T ≤ N) (most : N ≤ 128)
    (few : #C < T) : Above F T N C A (forge F T N .answered C A) (advPrf F T N C A .answered + advCollision F T N C A) :=
  fun v M gains sends => by
    have a := outer .answered E F T N C A tn most few
    have b := mus .answered E F T N C A tn most few v M gains sends
    have c := mirrors F T N C A
    linarith
theorem classical_of (en : Ending) (si : Silenced) : UnforgeableAtLastMessage := fun _ F T N C _ A _ _ tn most few pos right b =>
  classical F T N C en si A (forge_le_one F T N C A _) (outer_nonneg F T N C A _) (above F T N C A tn most few) tn most few pos right b
theorem quantum_of (en : Ending) (si : Silenced) : QuantumUnforgeableAtLastMessage :=
  fun _ F T N C _ B _ _ _ _ tn most few pos right caps' sends => quantum F T N C en si B (forge_le_one F T N C _ _)
    (outer_nonneg F T N C _ _) (above F T N C _ tn most few) tn most few pos right caps' sends
end Graupel.LastMessage
