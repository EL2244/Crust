import Refine.GlazeLasting.Proof.Session.Fields
import Refine.GlazeLasting.Proof.Session.Read
/-! # The small calls of a session meet their text -/
namespace Refine.GlazeLasting.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting

theorem small : Small := fun _ => {
  clone := plan_clone
  first := fun _ g h hg => first_spec h g hg
  rows := fun _ h => rows_spec h
  cover := fun _ g e h hg he => cover_spec h g e hg he
  fields := fun m _ s ps h a b c => fields_spec h s a b m ps c
  handOut := fun _ s x h a b => hand_out_spec h s a b x
  scaled := scaled_spec
  others := fun h => others_spec h.pairs
  partners := fun h => partners_spec h.pairs
  ready := fun {s _} h => by
    unfold session.Session.ready
    rw [spec_ok, decide_eq_true_eq, ← h.numbers.2.1]
    exact ⟨fun e => by simp [e, session.READY], fun e => UScalar.eq_of_val_eq (by simp [e, session.READY])⟩
  admitted := fun h hl => admitted_spec h.pairs h.numbers.1 hl
  passed := fun x b h hl hx => passed_spec h.pairs h.numbers.1 hl x b hx
  toward := fun j g h hj hg => spec_mono (toward_spec h.plan h.fine.plan h.fine.size.2 h.residues.2.2.2.2.2 h.fine.lasting.2.2.2.2 j g hj hg) fun _ q => q.1
  held := fun j g h hj hg => spec_mono (held_spec h.plan h.fine.plan h.fine.size.2 h.residues.2.2.2.2.2 h.fine.lasting.2.2.2.2 j g hj hg
    h.residues.2.2.2.2.1 h.fine.lasting.2.2.2.1) fun _ q => q.1
  read := fun step context x size count h a b => read_spec h.pairs step context x size count a b
  slots := fun h => by simpa [session.Session.impl.slots, MoulinUnaided.secret_deref] using h.slots.1
  squares := fun h => by simpa [session.Session.impl.squares, MoulinUnaided.secret_deref] using h.slots.2 }

end Refine.GlazeLasting.Session
