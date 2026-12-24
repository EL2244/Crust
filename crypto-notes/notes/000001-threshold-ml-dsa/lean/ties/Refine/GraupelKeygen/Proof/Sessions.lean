import Refine.GraupelKeygen.Proof.Party
import Refine.GraupelKeygen.Proof.Desk
/-! # The calls of a run, on any engine and program under the laws -/
namespace Refine.GraupelKeygen
theorem sessions (X : graupel_keygen.Ext) : Sessions := fun _ hU _ _ _ _ _ _ _ _ _ hp hr => ⟨party_calls hU hp hr, desk_calls hU hp hr⟩
end Refine.GraupelKeygen
