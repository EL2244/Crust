import Refine.MoulinMajority.Hashes.Proof.Lanes
import Refine.MoulinHelped.Core.Proof.Encode.Math
import Refine.MoulinHelped.Hashes.Proof.Tables
import Refine.MoulinHelped.Proof.Oracles
/-! # The digest binds, and each arm of Clash is a collision -/
noncomputable section
namespace Refine.Helped
open _root_.MoulinHelped Common Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP moulin_core Coordinator Refine.Helped.Code Refine.MoulinMajority.Calls
open Moulin.Engine (nth)

theorem digest_is_code : DigestIsCode := ⟨fun Y y => by
  have named : Labels moulin_majority.suite.MESSAGE "message" := by unfold moulin_majority.suite.MESSAGE; exact names_toStr _ _
  obtain ⟨r, e, hr⟩ := spec_imp_exists (Helped.hash_long_spec (X := Y) (l := moulin_majority.suite.MESSAGE) y)
  rw [e, hr, named.labelled]; rfl, fun _ _ => rfl⟩
theorem digest_binds : DigestBinds := fun Y a b h => by
  by_cases e : outer Y a = outer Y b
  · rw [outer, outer, encode_cons, encode_cons, List.append_cancel_left_eq] at e
    exact (parts_inj Y a b (encode_inj (parts_short _ a) (parts_short _ b) e)).imp_right .inr
  · exact .inr (.inl ⟨e, h⟩)
theorem first_inj {y y' : Bytes} {rest : List Bytes} (h : encode (y :: rest) = encode (y' :: rest)) : y = y' := by
  have l := congrArg List.length h
  simp only [encode_cons, List.length_append, one_length] at l
  have mono {a b : ℕ} (h : a ≤ b) : Code.digits (8 * a) ≤ Code.digits (8 * b) := by
    have := Nat.size_le_size (show 8 * a ≤ 8 * b by omega)
    rw [digits_size, digits_size]; omega
  have e : y.length = y'.length := by
    rcases le_total y.length y'.length with c | c <;> have := mono c <;> omega
  exact (List.cons.inj (encode_inj_of_lengths (by simp [e]) h)).1
theorem read_g (X : Tables) (s y : Bytes) {k : ℕ} (hk : k < 192) : nth (X.call (.g s y)) (0 + k) = X.core.g s y k := by
  have big : k < 2 ^ 25 := hk.trans (by norm_num)
  rw [Nat.zero_add, nth, dif_pos big]
  exact (whole_lt _ _ ⟨k, big⟩).symm
theorem clash_collides : ClashCollides := fun _ X l h w ⟨i, hi, x, hx, c⟩ => ⟨i, hi, x, hx, by
  rcases c with ⟨ne, e⟩ | ⟨-, y, hy, ne, e⟩
  · exact .inl ((digest_binds X.core _ _ e).resolve_left ne)
  · refine .inr ⟨y, hy, fun u => ne (first_inj u), fun k hk => ?_⟩
    rw [← read_g X _ _ hk, ← read_g X _ _ hk]
    exact List.map_inj_left.1 e k (List.mem_range.2 hk)⟩
end Refine.Helped
