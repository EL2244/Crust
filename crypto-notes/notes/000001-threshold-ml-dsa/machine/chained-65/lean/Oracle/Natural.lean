import Calls.Pack
import Calls.Num
import Lang.Rel
import Model.PF.FilterB
/-! The length of the encoded public key of a key. -/
namespace Threshold.Orc
open Spec
open Lang (MRel)
open E2E (Y bytesOf)
universe u v
theorem length_keyPk (k : E2E.Key) : k.pk.length = 1952 := by
  have : (E2E.rhoBytes k.ρ).length = 32 := by simp [E2E.rhoBytes, E2E.tab]
  rw [E2E.Key.pk_eq, List.length_append, this,
    Sig.Encode.length_flatMap_const _ _ 320 fun _ => Sig.Encode.length_simpleBitPack 10 _]
  rfl
end Threshold.Orc
