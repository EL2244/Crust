import KeyMoves.Proof.SignerJoin
import KeyMoves.Proof.SignerRuled
import KeyMoves.Proof.SignerCoded
import KeyMoves.Proof.SignerBroken
import MoulinTables.Proof.Coin.Tail
import MoulinTables.Proof.Shifts
import MoulinTables.Proof.Known
import MoulinTables.Proof.Verdict
import MoulinTables.Proof.TableBounds

/-! # Frazil on many working keys, and beside the moves -/
namespace KeyMoves
open ManyBooks MoulinTables

theorem unforgeableMany : UnforgeableMany :=
  unforgeableMany_of ruledAll_le codedAll (stepTilt (oneTest tableBounds) shifts) (threeOk (verdict coinTail knownErrors) knownErrors)
theorem unforgeableMoved : UnforgeableMoved := unforgeableMoved_of unforgeableMany
theorem forgerAllCalls : ForgerAllCalls := ⟨fun _ _ Q _ _ _ k => forgerAll_calls Q k, fun _ _ _ _ _ Q _ _ _ k c₁ c₂ =>
  forgerAll_calls Q k (inside_calls (by rintro (x | x) <;> simp) c₁) (inside_calls (by rintro (x | x) <;> simp) c₂)⟩

end KeyMoves
