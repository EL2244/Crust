import Refine.GyreHelpedBatch.Proof.Circuit.Consts
/-! # Constants, cells and indexes -/
noncomputable section
namespace Refine.GyreHelpedBatch.Attempt
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open _root_.GyreHelped.Engine.Circuit hiding Natural Tables Prepares Counts Reads Degrees Live Draws
open _root_.GyreHelped.Ahead (BitPlace TritPlace)
open List (ofFn)

open Aeneas.Std.WP
section
variable {T : Type} [Inhabited T]
theorem vget (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ x => x = v.val[i.val]! ⦄ := by
  rw [alloc.vec.Vec.index_slice_index]; exact vec_get v i h
omit [Inhabited T] in
theorem vset (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ _ back => ∀ y, (back y).val = v.val.set i.val y ⦄ := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  exact spec_mono (alloc.vec.Vec.index_mut_usize_spec v i h) fun ⟨_, _⟩ e y => by rw [e.2]; simp
omit [Inhabited T] in
theorem vmut (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    v.index_mut_usize i ⦃ _ back => ∀ y, (back y).val = v.val.set i.val y ⦄ := alloc.vec.Vec.index_mut_slice_index v i ▸ vset v i h
omit [Inhabited T] in
theorem deref_val (v : alloc.vec.Vec T) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
omit [Inhabited T] in
theorem sset (v : Slice T) (i : Usize) (y : T) (h : i.val < v.val.length) : v.update i y ⦃ r => r.val = v.val.set i.val y ⦄ :=
  spec_mono (Slice.update_spec v i y h) fun _ e => by rw [e]; simp
omit [Inhabited T] in
theorem vrange (v : alloc.vec.Vec T) (a b : Usize) (h : a.val ≤ b.val) (h' : b.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) v ⟨a, b⟩ ⦃ s => s.val = (v.val.drop a.val).take (b.val - a.val) ⦄ := by
  step as ⟨s, hs⟩
  rw [hs]; rfl
end
theorem umul [Wide] (a b : Usize) (h : a.val * b.val < 2 ^ 60) : a * b ⦃ r => r.val = a.val * b.val ⦄ := by
  have := Wide.max
  step as ⟨r, hr⟩
  exact hr
theorem uadd [Wide] (a b : Usize) (h : a.val + b.val < 2 ^ 60) : a + b ⦃ r => r.val = a.val + b.val ⦄ := by
  have := Wide.max
  step as ⟨r, hr⟩
  exact hr
theorem umod (a b : Usize) (h : b.val ≠ 0) : a % b ⦃ r => r.val = a.val % b.val ⦄ := by
  step as ⟨r, hr⟩
  exact hr
theorem add_lit (a b c : Usize) (h : a.val + b.val = c.val) : a + b = ok c := by
  obtain ⟨r, e, hr⟩ := spec_imp_exists (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  rw [e, UScalar.eq_of_val_eq (hr.trans h)]
theorem mul_lit (a b c : Usize) (h : a.val * b.val = c.val) : a * b = ok c := by
  obtain ⟨r, e, hr⟩ := spec_imp_exists (UScalar.mul_spec (x := a) (y := b) (by scalar_tac))
  rw [e, UScalar.eq_of_val_eq (hr.trans h)]
theorem xi_cands_eq : circuit.XI_CANDIDATES = ok 1292#usize := by
  rw [circuit.XI_CANDIDATES]; exact add_lit _ _ _ (by simp)
theorem r_cands_eq : circuit.R_CANDIDATES = ok 1550#usize := by
  rw [circuit.R_CANDIDATES]; exact add_lit _ _ _ (by simp)
theorem all_cands : circuit.CANDIDATES = ok 2842#usize := by
  simp only [circuit.CANDIDATES, xi_cands_eq, r_cands_eq, bind_tc_ok]; exact add_lit _ _ _ (by simp)
theorem m_bits_eq : circuit.M_BITS = ok 65366#usize := by
  simp only [circuit.M_BITS, all_cands, bind_tc_ok]; exact mul_lit _ _ _ (by simp [circuit.WIDTH])
theorem u_bits_eq : circuit.U_BITS = ok 73046#usize := by
  simp only [circuit.U_BITS, m_bits_eq, mul_lit _ key.N1 7680#usize (show (6#usize).val * _ = _ by simp), bind_tc_ok]
  exact add_lit _ _ _ (by simp)
theorem p_bits_eq : circuit.P_BITS = ok 79190#usize := by
  simp only [circuit.P_BITS, u_bits_eq, mul_lit _ key.N2 6144#usize (show (4#usize).val * _ = _ by simp), bind_tc_ok]
  exact add_lit _ _ _ (by simp)
theorem test_bits_eq : circuit.TEST_BITS = ok 80726#usize := by
  simp only [circuit.TEST_BITS, p_bits_eq, bind_tc_ok]; exact add_lit _ _ _ (by simp)
theorem all_tests : circuit.TESTS = ok 4608#usize := by
  rw [circuit.TESTS]; exact mul_lit _ _ _ (by simp)
theorem all_bits : circuit.BITS = ok 85334#usize := by
  simp only [circuit.BITS, test_bits_eq, mul_lit _ key.N2 4608#usize (show (3#usize).val * _ = _ by simp), bind_tc_ok]
  exact add_lit _ _ _ (by simp)
theorem all_trits : circuit.TRITS = ok 5632#usize := by
  simp only [circuit.TRITS, mul_lit _ key.N1 2560#usize (show (2#usize).val * _ = _ by simp),
    mul_lit _ key.N2 3072#usize (show (2#usize).val * _ = _ by simp), bind_tc_ok]
  exact add_lit _ _ _ (by simp)

theorem idx_lt {i n s κ : ℕ} (hi : i < n) (hs : s < κ) : i * κ + s < n * κ := by
  have : (i + 1) * κ ≤ n * κ := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul] at this; omega
theorem idx_div {i s κ : ℕ} (hs : s < κ) : (i * κ + s) / κ = i := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hs, Nat.zero_add]
theorem idx_mod {i s κ : ℕ} (hs : s < κ) : (i * κ + s) % κ = s := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
theorem idx_inj {i j s u κ : ℕ} (hs : s < κ) (hu : u < κ) (h : i * κ + s = j * κ + u) : i = j ∧ s = u :=
  ⟨by rw [← idx_div (i := i) hs, h, idx_div hu], by rw [← idx_mod (i := i) hs, h, idx_mod hu]⟩
theorem idx_small {n κ : ℕ} (hn : n ≤ 2 ^ 17) (hκ : κ ≤ 128) : n * κ ≤ 2 ^ 24 := (Nat.mul_le_mul hn hκ).trans (by norm_num)
/-- Each number below `n κ` is a place of a name and a lane. -/
theorem idx_onto {X : Type} {l : List X} {f : X → ℕ} {n κ : ℕ} (h : l.map f = List.range n) {i : ℕ} (hi : i < n * κ) :
    ∃ x, ∃ s : Fin κ, i = f x * κ + s := by
  have hk : 0 < κ := Nat.pos_of_ne_zero fun e => by simp [e] at hi
  obtain ⟨x, -, e⟩ := List.mem_map.1 (h ▸ List.mem_range.2 ((Nat.div_lt_iff_lt_mul hk).2 hi) : i / κ ∈ l.map f)
  exact ⟨x, ⟨i % κ, Nat.mod_lt _ hk⟩, by rw [e]; exact (Nat.div_add_mod' i κ).symm⟩
/-- The row `i` of a table of lanes. -/
theorem holds_row {κ : ℕ} {l : List U32} {i : ℕ} {o : Fin κ → Fq} (hl : (i + 1) * κ ≤ l.length)
    (h : ∀ s : Fin κ, Is l[i * κ + s]! (o s)) : Holds ((l.drop (i * κ)).take ((i + 1) * κ - i * κ)) (ofFn o) := by
  rw [Nat.add_mul, Nat.one_mul] at hl
  rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
  refine holds_ofFn (by simp; omega) fun s => ?_
  have := h s
  rw [getElem!_pos _ _ (by omega)] at this
  rw [getElem!_pos _ _ (by simp; omega)]
  simpa using this
theorem Is.eq_zero {a : U32} {x : Fq} (h : Is a x) : a = 0#u32 ↔ x = 0 := by
  rw [← ZMod.val_eq_zero, ← h]; exact ⟨fun e => by simp [e], fun e => UScalar.eq_of_val_eq (by simpa using e)⟩
theorem is_zero : Is 0#u32 0 := by simp [Is]
end Refine.GyreHelpedBatch.Attempt
