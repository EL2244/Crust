import Sponge.Def
import Processor.Events
import Sponge.FiveDef
import Sponge.Sha
/-! The machine over the permutation against the program in which ML-KEM asks oracles. -/
namespace Threshold.Processor
open Lang Sponge KCode.Ora

def unhash {σ : Type} (t : List (Ev σ)) : List (Ev σ) := t.filter fun | .hash .. => false | _ => true
/-- Calls of SHAKE128 on other than three parts take fewer than 168 bytes. -/
def Few {σ : Type} (t : List (Ev σ)) : Prop := ∀ l n, Ev.hash .shake128 l n ∈ t → l.length ≠ 3 → l.sum < 168
end Threshold.Processor
