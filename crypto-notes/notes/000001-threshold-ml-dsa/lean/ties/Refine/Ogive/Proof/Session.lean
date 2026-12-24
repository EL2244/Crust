import Refine.Ogive.Proof.Session.List
import Refine.Ogive.Proof.Session.Step
import Refine.Ogive.Proof.Session.Verifies
/-! # The calls on a list at the coordinator -/
namespace Refine.Ogive
theorem session_claims [ogive.Ext] {φ : Fns} (hX : Computes φ) : SessionClaims φ IsDesk IsSession where
  list _ _ pool approvers p ctx msg h hm := Sess.list_spec hX h pool approvers p ctx msg hm
  id _ _ _ h := Sess.id_spec h
  step _ _ _ _ _ replies hs h hτ hf := Sess.step_spec hX hs h hτ hf replies
end Refine.Ogive
