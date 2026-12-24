import Refine.Flat203.Proof.Same.Hold
import Refine.Flat203.Proof.Same.Words
import Refine.Flat203.Statement.Calls
/-! # The claims on holding keys and on messages -/
namespace Refine.Flat203
open Aeneas Aeneas.Std Result Aeneas.Std.WP aggregate_flat_verify_203 Refine.Flat203.Code Refine.Flat

theorem Under.streamed [X : Ext] {G T} (h : Under X G T) : Streamed T := fun α w => by
  have := h.2.2 (.inr α) w w.2
  rwa [both, Sum.elim_inr, padded, dif_pos w.2] at this

theorem Under.list [X : Ext] {G T} (h : Under X G T) (l) {d} (hd : Hashes (cells.frame (none, .keys l) 0) d) :
    Refine.Aggregate.fn d = Aggregate.Flat3.cv (G (none, .keys l)) := funext fun j => by
  have := h.2.2 (.inl (none, .keys l)) j j.2
  rw [both, Sum.elim_inl, padded, dif_pos (j.2.trans (by norm_num : 8 < 216))] at this
  refine (hd j j.2).trans (Eq.trans ?_ this.symm)
  simp only [Framing.read, Framing.withStreams, Nat.mod_eq_of_lt j.2, Nat.div_eq_of_lt j.2]

theorem Under.held [X : Ext] {G T pks kept} (h : Under X G T) (hk : HeldIs T pks kept) : IsHeld G T pks kept := by
  obtain ⟨h1, h2, nm, hn, hd⟩ := hk
  have e : Refine.Aggregate.fn nm = nameOf G pks :=
    h.list (none, _) (by simpa only [cells, Framing.named, cut_hashes h1, nameFrame] using hn)
  exact ⟨h1, h2, h.list (some _, _) (by simpa only [cells, Framing.named, cut_keys h1, keysFrame, e] using hd)⟩

theorem holds : Holds := fun G T h R runner r list => spec_mono (hold_spec h.streamed runner r list) fun out ho => by
  rcases out with kept | e
  exacts [h.held ho, ho]

theorem holdsBytes : HoldsBytes := fun G T h R K runner r view f hf list =>
  spec_mono (hold_bytes_spec h.streamed runner r view f hf list) fun out ho => by
    rcases out with kept | e
    exacts [h.held ho, ho]

theorem ownListed : Listed := by
  rintro (m | all) s
  · exact ⟨(spec_ok _).2 rfl, fun _ _ _ => (spec_ok _).2 rfl⟩
  · refine ⟨(spec_ok _).2 (by simp [countOf]), fun i _ hi => ?_⟩
    have hi : i.val < all.val.length := hi _ rfl
    show statement.held.Messages.at (.ByIndex all) i ⦃ _ ⦄
    unfold statement.held.Messages.at
    step*
    simp [textOf, *]

theorem keptParts : Kept := fun _ => ⟨(spec_ok _).2 (Rust.deref_val _), rfl⟩

theorem formats : Formats := fun ctx text h => formatted_spec ctx text fun c => by have := h c; scalar_tac

end Refine.Flat203
