import Refine.MoulinHelped.Core.Proof.Field.RootsCodeTable
open Refine.Moulin.Roots Moulin Moulin.Proof
noncomputable section
namespace Refine.Helped.Roots
open Rust moulin_core
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core

theorem roots_euler {x : Fp} (hx : x ≠ 0) (h : Sq (x ^ 125706255)) : IsSquare x := by
  rw [ZMod.euler_criterion P hx, show P / 2 = 125706255 * 2 ^ 16 by norm_num [P], pow_mul]
  exact h

theorem roots_len (table : alloc.vec.Vec (U64 × U64)) (h : Good (tableOf table.val)) : table.val.length = SLOTS := by
  have := h.len; simp only [tableOf, List.length_map] at this; exact this

theorem roots_entry_index (table : alloc.vec.Vec (U64 × U64)) (i : Usize) (found c : U64) (hi : i.val < SLOTS)
    (hT : Good (tableOf table.val)) (h : (found, c) = table.val[i.val]'(by rw [roots_len table hT]; exact hi)) :
    entry (tableOf table.val) i.val = (found.val, c.val) := by
  rw [roots_entry_tableOf _ _ (by rw [roots_len table hT]; exact hi), ← h]

theorem roots_inverse_root_from_spec (x w : field.Fp) (hx : FpOk x) (hw : FpOk w)
    (hwv : fpOf w = fpOf x ^ 62853127) :
    field.Fp.inverse_root_from x w ⦃ r => r.map fpOf =
      (if fpOf x ≠ 0 ∧ IsSquare (fpOf x) then some (sqrtLow (fpOf x))⁻¹ else none) ∧
      ∀ u, r = some u → FpOk u ⦄ := by
  unfold field.Fp.inverse_root_from
  step*
  all_goals have ht : fpOf f1 = fpOf x ^ 125706255 := by rw [f1_post1, f_post1, hwv, ← odd_split]; ring
  all_goals have hd : (alloc.vec.Vec.deref table).val = table.val := by first | rfl | simp [alloc.vec.Vec.deref]
  · rw [hd]; exact roots_len table table_post
  · rw [hd]; exact table_post.gap
  · have := roots_probed_lt i_post; simp only [alloc.vec.Vec.length]; rw [roots_len table table_post]; exact this
  · have hff : found = f1 := ‹found = f1›
    have hnz : (f1 != 0#u64) = true := ‹(f1 != 0#u64) = true›
    rw [hd] at i_post
    have hi := roots_probed_lt i_post
    have he := roots_entry_index table i found c hi table_post found_post
    have hf0 : found.val ≠ 0 := by
      rw [hff]
      have : f1 ≠ 0#u64 := by simpa using hnz
      exact fun h => this (UScalar.eq_of_val_eq (by simpa using h))
    have hs := table_post.sound i.val (by rw [he]; exact hf0)
    rw [he] at hs
    obtain ⟨-, hcP, hsq, hcinv⟩ := hs
    exact hcP
  · have hgt : f2 > i2 := ‹f2 > i2›
    have hff : found = f1 := ‹found = f1›
    have hnz : (f1 != 0#u64) = true := ‹(f1 != 0#u64) = true›
    rw [hd] at i_post
    have hi := roots_probed_lt i_post
    have he := roots_entry_index table i found c hi table_post found_post
    have hf0 : found.val ≠ 0 := by
      rw [hff]
      have : f1 ≠ 0#u64 := by simpa using hnz
      exact fun h => this (UScalar.eq_of_val_eq (by simpa using h))
    have hs := table_post.sound i.val (by rw [he]; exact hf0)
    rw [he] at hs
    obtain ⟨-, hcP, hsq, hcinv⟩ := hs
    have hfx : fpOf found = fpOf x ^ 125706255 := hff ▸ ht
    have hsq' : Sq (fpOf found) := hsq
    have hx0 : fpOf x ≠ 0 := fun h => by
      rw [h, zero_pow (by norm_num)] at hfx; rw [hfx] at hsq'; exact sq_ne_zero hsq' rfl
    have hxs : IsSquare (fpOf x) := roots_euler hx0 (hfx ▸ hsq')
    have hc2 : (fpOf c) ^ 2 * (fpOf x * fpOf w ^ 2) = 1 := by rw [hwv, odd_split, ← hfx]; exact hcinv
    have hu2 : (fpOf u) ^ 2 * fpOf x = 1 := by rw [u_post1]; exact unit_of_c hc2
    have hpick := pick_root hu2
    have hf2 : (fpOf u * fpOf x).val = f2.val := roots_val_of f2_post f2_post1
    refine ⟨?_, fun v hv => (Option.some.inj hv) ▸ u1_post⟩
    rw [if_pos ⟨hx0, hxs⟩, Option.map_some, u1_post1, ← hpick.2]
    unfold pick; rw [if_pos (by rw [hf2]; simp only [P]; scalar_tac)]
  · have hgt : ¬f2 > i2 := ‹¬f2 > i2›
    have hff : found = f1 := ‹found = f1›
    have hnz : (f1 != 0#u64) = true := ‹(f1 != 0#u64) = true›
    rw [hd] at i_post
    have hi := roots_probed_lt i_post
    have he := roots_entry_index table i found c hi table_post found_post
    have hf0 : found.val ≠ 0 := by
      rw [hff]
      have : f1 ≠ 0#u64 := by simpa using hnz
      exact fun h => this (UScalar.eq_of_val_eq (by simpa using h))
    have hs := table_post.sound i.val (by rw [he]; exact hf0)
    rw [he] at hs
    obtain ⟨-, hcP, hsq, hcinv⟩ := hs
    have hfx : fpOf found = fpOf x ^ 125706255 := hff ▸ ht
    have hsq' : Sq (fpOf found) := hsq
    have hx0 : fpOf x ≠ 0 := fun h => by
      rw [h, zero_pow (by norm_num)] at hfx; rw [hfx] at hsq'; exact sq_ne_zero hsq' rfl
    have hxs : IsSquare (fpOf x) := roots_euler hx0 (hfx ▸ hsq')
    have hc2 : (fpOf c) ^ 2 * (fpOf x * fpOf w ^ 2) = 1 := by rw [hwv, odd_split, ← hfx]; exact hcinv
    have hu2 : (fpOf u) ^ 2 * fpOf x = 1 := by rw [u_post1]; exact unit_of_c hc2
    have hpick := pick_root hu2
    have hf2 : (fpOf u * fpOf x).val = f2.val := roots_val_of f2_post f2_post1
    refine ⟨?_, fun v hv => (Option.some.inj hv) ▸ u_post⟩
    rw [if_pos ⟨hx0, hxs⟩, Option.map_some, ← hpick.2]
    unfold pick; rw [if_neg (by rw [hf2]; simp only [P]; scalar_tac)]
  · have h0 : f1.val = 0 := by simpa using ‹¬(f1 != 0#u64) = true›
    have hx0 : fpOf x = 0 := by rw [← odd_eq_zero, ← ht]; simp [fpOf, h0]
    refine ⟨?_, fun v hv => by cases hv⟩
    rw [if_neg (by rintro ⟨h, -⟩; exact h hx0)]; rfl
  · have hne : ¬found = f1 := ‹¬found = f1›
    rw [hd] at i_post
    have hi := roots_probed_lt i_post
    have he := roots_entry_index table i found c hi table_post found_post
    refine ⟨?_, fun v hv => by cases hv⟩
    rw [if_neg]; · rfl
    rintro ⟨hx0, hxs⟩
    have hsq : Sq (fpOf f1) := by rw [ht]; exact sq_of_square hx0 hxs
    have hf0 : f1.val ≠ 0 := fun h => sq_ne_zero hsq (by simp [fpOf, h])
    obtain ⟨j, hij, hpre, hent⟩ := i_post
    rcases hent with h | h
    · rw [he] at h; exact hne (UScalar.eq_of_val_eq h)
    · rw [hij] at h; exact probe_miss_sq table_post hf0 f1_post (fun j' hj' => (hpre j' hj').1) h hsq

theorem roots_inverse_root_spec' (a : field.Fp) (ha : FpOk a) :
    field.Fp.inverse_root a ⦃ r => r.map fpOf =
      (if fpOf a ≠ 0 ∧ IsSquare (fpOf a) then some (sqrtLow (fpOf a))⁻¹ else none) ∧
      ∀ u, r = some u → FpOk u ⦄ := by
  unfold field.Fp.inverse_root field.HALF field.ODD
  step*
  have hi : i.val = 62853127 := by rw [i_post, x_post]
  exact roots_inverse_root_from_spec a f ha f_post (by rw [f_post1, hi])
end Refine.Helped.Roots
