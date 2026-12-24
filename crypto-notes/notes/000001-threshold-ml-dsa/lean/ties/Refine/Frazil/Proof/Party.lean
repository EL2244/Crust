import Refine.Frazil.Proof.List.Rests
import Refine.Frazil.Proof.Party.Batches
import Refine.Frazil.Proof.Party.Distinct
import Refine.Frazil.Proof.Party.Late
import Refine.Frazil.Proof.Party.Salt
import Refine.Frazil.Proof.Party.Take
/-! # The claims on party.rs -/
namespace Refine.Frazil.Holder
variable [X : frazil.Ext]

theorem starts_holds : Starts := starts_with Proof.signers_holds
theorem signing_holds : Signing := signing_of Proof.starts_holds Proof.steps_holds Proof.waits_holds Proof.rests_holds
theorem showing_holds : Showing := fun P i n key h o ho => by
  have hi : i.val < P.lists.val.length := lists_length P ▸ (List.getElem?_eq_some_iff.1 ho).1
  obtain rfl : opened P.lists.val[i.val] = o := Option.some.inj ((lists_at P hi).symm.trans ho)
  exact Aeneas.Std.WP.spec_mono (show_spec P i n key hi) fun ⟨_, _⟩ t => ⟨t.1, t.2.fit h (close_fit h.memory ..)⟩
theorem late_holds : Late := late_of starts_holds Proof.starts_holds Proof.steps_holds Proof.waits_holds Proof.rests_holds

end Refine.Frazil.Holder
