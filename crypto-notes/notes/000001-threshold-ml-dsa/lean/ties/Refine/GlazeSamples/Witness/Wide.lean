import Refine.GlazeSamples.Proof.Wide
import Refine.GlazeSamples.Proof.Quintic
/-! # The readings of residues are met -/
namespace Refine.GlazeSamples.Wide
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_samples
open MoulinUnaided.Ring (big)
open GlazeLasting (IsZ)

/-- **The readings are met**: each residue modulo Q2, P and Q and each element of K has a value of the code. -/
theorem met [A : GlazeLasting.Arith.Laws] : (∀ n < Q2, ∃ x, big x = n) ∧ (∀ u, ∃ x, IsP x u) ∧ (∀ u, ∃ x, IsZ x u) ∧ ∀ v, ∃ x, IsK x v := by
  have any (n : ℕ) (h : n < 2 ^ 176) : ∃ x, big x = n := by
    obtain ⟨x, -, e⟩ := spec_imp_exists (Own.number_spec (.from ((le 22 n).map fun b => ⟨BitVec.ofFin b⟩) (by have := usize_big; simp; omega)) (by simp))
    refine ⟨x, e.trans (congrArg Nat.cast ?_)⟩
    have : bytes ((le 22 n).map fun b => (⟨BitVec.ofFin b⟩ : U8)) = le 22 n := by rw [bytes, List.map_map]; exact List.map_id _
    rw [Slice.from_val, this, List.take_of_length_le (by simp), number_le]; exact Nat.mod_eq_of_lt (h.trans_le (by norm_num))
  have p (u : ZMod onP.p) : ∃ x, IsP x u :=
    ⟨⟨BitVec.ofNat 64 u.val⟩, Nat.mod_eq_of_lt ((ZMod.val_lt (n := 16476570255361) u).trans (by norm_num))⟩
  refine ⟨fun n h => any n (h.trans Own.Q2_lt), p, fun u => ?_, fun v => ?_⟩
  · obtain ⟨x, e⟩ := any u.val ((GlazeLasting.val_lt u).trans (by norm_num [GlazeLasting.Q_eq]))
    obtain ⟨z, -, h⟩ := spec_imp_exists (A.from_big x)
    exact ⟨z, h.congr (by rw [e, Int.cast_natCast, ZMod.natCast_zmod_val])⟩
  · choose f hf using p
    exact ⟨Array.make 5#usize [f (v 0), f (v 1), f (v 2), f (v 3), f (v 4)], fun i => by fin_cases i <;> exact hf _⟩

end Refine.GlazeSamples.Wide
