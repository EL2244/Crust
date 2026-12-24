import Refine.Freshet.Proof.Prepare.Judges.Examine
import Refine.Freshet.Proof.Prepare.Judges.Plan
import Refine.Freshet.Proof.Prepare.Judges.Expose
/-! # The test on spares, and the second decision -/
noncomputable section
namespace Refine.Freshet.Prepare
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare Judges

theorem judges (O : Oracles) (g : Group) : Judges O g := fun _ U =>
  ⟨fun x rs seed hx => ⟨(spec_ok _).2 (by rw [deref_val]; rfl), counted_spares_spec U x rs seed hx⟩,
    fun x hx => ⟨(spec_ok _).2 (vec_len_val _), examine_spec U x hx, fun es =>
      ⟨fun hm => spec_mono (Judges.named_spec U.runs x es hx.1.1.1.2.2.2.2.2.2.1 hm) fun _ h => h.1, fun l hl =>
        disputes_spec x es l (by have := (mem_parties.1 hl).2; have := U.group.setting.ok.2; omega) (mem_parties.1 hl).1
          ((mem_parties.1 hl).2.trans (hx.1.1.1.2.2.1.symm.trans (List.length_map _)).le), settle_spec U x hx es⟩,
      plan_spec U x hx⟩⟩
theorem exposes (O : Oracles) (g : Group) : Exposes O g := fun _ U x hx b =>
  ⟨short_spec U x hx b, fun j rs => expose_spec U x hx j rs b⟩

end Refine.Freshet.Prepare
