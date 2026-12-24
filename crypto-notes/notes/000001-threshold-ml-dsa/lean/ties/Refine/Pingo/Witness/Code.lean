import Refine.Pingo.Witness.Plays
import Refine.Pingo.Witness.Replies
/-! # Name replies in the world that meets all premises -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
namespace Witness
open List (ofFn)

/-- The premises of CodePlays on key, calls and world hold together, those on the draws if each queue of the rounding ends within 2^56 turns on all seeds, and there name replies on the
encoding of the world's layout. -/
theorem named (hw : Words64) : ∃ (_ : Ext) (Γ : Family) (key : alloc.sync.Arc key.Key) (W : World Γ) (live : _),
    IsKey key.val W.K ∧ MeetsRest key.val W.O live ∧ (Prompt → Meets key.val W.K W.O live) ∧ W.Agree ∧ ∀ fresh, ∃ (x : Slice U8) (p : _) (r : _),
      bytes x.val = request (ofFn W.K.party) W.L.blocks W.L.size ∧ session.Pool.name key x ⟨1#usize, 1#usize⟩ fresh = ok (.Ok (p, r)) := by
  obtain ⟨X, Γ, key, W, live, -, -, -, -, -, -, -, -, -, -, hk, hr, hm, ha, -, -, -, -, -, -, b1, b2⟩ := Plays.agree hw
  refine ⟨X, Γ, ⟨key⟩, W, live, hk, hr, hm, ha, fun fresh => ?_⟩
  have hT := hk.row.1.bounds.T
  have l₀ : ((ofFn W.K.party).flatMap two).length = 2 * Γ.row.T := by
    have := input_length [] (ofFn W.K.party)
    rwa [input, List.nil_append, List.length_nil, Nat.zero_add, List.length_ofFn] at this
  obtain ⟨t, e⟩ : Ends (opens W.K (1, 1) (bytes fresh.val)) (request (ofFn W.K.party) 1 1) (_, (1, 1), .named _ _) := by
    refine .get ?_
    rw [show request (ofFn W.K.party) 1 1 = (ofFn W.K.party).flatMap two ++ (two 1 ++ two 1) from List.append_assoc ..]
    refine (Eats.take l₀).then ((Eats.num (by norm_num)).then ((Eats.num (by norm_num)).done ((Eats.need ?_).then0 (.pure ..))))
    exact ⟨(List.append_assoc ..).symm, by norm_num⟩
  obtain ⟨x, hx⟩ := slice_of (request (ofFn W.K.party) 1 1) (by rw [request_length, List.length_ofFn]; omega)
  have a := name_step (laws hw) hw ⟨key⟩ hk W.O live x ⟨1#usize, 1#usize⟩ fresh
  rw [hx, show (opens W.K ((1#usize).val, (1#usize).val) (bytes fresh.val) _).run = _ from e] at a
  obtain ⟨r | r, e, g⟩ := spec_imp_exists a
  · exact ⟨x, r.1, r.2, by rw [b1, b2]; exact hx, e⟩
  · exact g.elim
end Witness

end Refine.Pingo
