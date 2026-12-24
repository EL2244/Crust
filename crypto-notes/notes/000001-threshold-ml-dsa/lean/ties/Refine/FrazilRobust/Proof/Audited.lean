import Refine.FrazilRobust.Proof.Audited.Take
import Refine.FrazilRobust.Proof.Audited.Case
import Refine.FrazilRobust.Proof.Ahead.Laws
namespace Refine.FrazilRobust.Proof
open frazil_robust (Ext)
theorem audits_holds [Ext] : Audits := fun _ E h A st v H B =>
  ⟨Ahead.sums_spec E (b := ⟨A, h, st.val⟩) H B v, Ahead.keys_spec E (b := ⟨A, h, st.val⟩) H B v, Ahead.take_spec E.words (b := ⟨A, h, st.val⟩) B st rfl v,
    Ahead.account_spec E (b := ⟨A, h, st.val⟩) H B v, Ahead.question_spec E.words (b := ⟨A, h, st.val⟩) H B v⟩
theorem unmarked_holds : Unmarked := Ahead.unmarked
end Refine.FrazilRobust.Proof
