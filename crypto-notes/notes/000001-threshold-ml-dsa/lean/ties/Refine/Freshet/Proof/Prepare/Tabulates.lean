import Refine.Freshet.Proof.Prepare.Tabulates.Open
import Refine.Freshet.Proof.Prepare.Tabulates.Entry
import Refine.Freshet.Proof.Prepare.Tabulates.Close
import Refine.Freshet.Proof.Prepare.Tabulates.Card
/-! # Keys, entries, the table and the card -/
noncomputable section
namespace Refine.Freshet.Prepare
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Tabulate

theorem tabulates (O : Oracles) (g : Group) : Tabulates O g := fun _ U rs =>
  ⟨planned_open_spec U rs, fun x hx => ⟨tabling_nonces_spec U.wide U.group x hx, (spec_ok _).2 (by rw [deref_val]; rfl),
    tabling_entry_spec U x hx, tabling_close_spec U x hx rs⟩, card_spec U rs⟩

end Refine.Freshet.Prepare
