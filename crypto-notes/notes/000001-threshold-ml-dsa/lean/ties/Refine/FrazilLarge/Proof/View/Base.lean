import Refine.FrazilLarge.Statement.View
import Refine.FrazilLarge.Proof.Profile
import Refine.Frazil.Proof.View
import Refine.LargeEngine.Proof.Calls
/-! # Small facts on profiles for the calls of view.rs -/
noncomputable section
namespace Refine.FrazilLarge.View
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.SeedEngine.Proof Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.key (Group)
open large_engine.base (Ring)
open large_engine.points (Terms)
open Common (Bytes Vec)

theorem most (W : Words64) : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, W]
theorem word_val {n : ℕ} (h : n < 2 ^ 32) : (LargeEngine.word n).val = n := usize_mk_val n (by have := usize_big; omega)
theorem rising_length {n : ℕ} {m : List ℕ} (h : Rising n m) : m.length ≤ n := by
  have := List.subperm_of_subset (l₂ := List.range n) (h.1.imp Nat.ne_of_lt) fun j hj => List.mem_range.2 (h.2 j hj)
  simpa using this.length_le
/-- The sizes of a key. -/
theorem listed_sizes {k : Profile} (h : Listed k) : k.terms.n.val ≤ 100 ∧ 2 ≤ k.terms.f.val ∧ k.terms.f.val ≤ 33 ∧ k.terms.f.val < k.t.val ∧
    k.t.val ≤ k.terms.n.val ∧ 2 ≤ k.terms.slots.val ∧ k.terms.slots.val ≤ 17 ∧ k.terms.base = k.terms.slots ∧
    (k.few = false → k.terms.f.val + k.terms.slots.val ≤ k.t.val) := by
  obtain ⟨⟨-, -, s, b, -⟩, x, hx, -, ht⟩ := h
  generalize k.terms.n.val = n at *
  generalize k.terms.f.val = f at *
  unfold table at hx
  split at hx <;> cases hx <;> split at ht <;> simp_all
/-- The sizes of a part. -/
theorem part_sizes {k p : Profile} (hk : Listed k) (h : Part k p) : p.t = k.t ∧ p.terms.f = k.terms.f ∧ p.chain = k.chain ∧ p.digits = k.digits ∧
    p.terms.n.val ≤ k.terms.n.val ∧ 1 ≤ p.terms.slots.val ∧ p.terms.slots.val ≤ k.terms.slots.val := by
  obtain ⟨m, s, h⟩ := h
  have := listed_sizes hk
  unfold among at h
  split at h
  swap; · cases h
  rename_i a
  obtain rfl := Option.some.inj h
  obtain ⟨r, -, h1, h2, -⟩ := a
  have := rising_length r
  simp only [partOf, termsAmong]
  split
  · simp; omega
  · simp only [word_val (show m.length < 2 ^ 32 by omega), word_val (show s < 2 ^ 32 by omega)]; simp; omega
theorem seated_sizes {p : Profile} (h : Seated p) : p.terms.n.val ≤ 100 ∧ p.terms.f.val ≤ 33 ∧ p.terms.f.val < p.t.val ∧ p.t.val ≤ 100 ∧
    1 ≤ p.terms.slots.val ∧ p.terms.slots.val ≤ 17 := by
  obtain ⟨k, hk, h⟩ := h
  have := listed_sizes hk
  obtain ⟨a, b, -, -, c⟩ := part_sizes hk h
  rw [a, b]; omega
theorem seated_valid (W : Words64) {p : Profile} (h : Seated p) : Valid p.terms := by
  obtain ⟨k, hk, h⟩ := h
  exact ((rows_holds W).2.2.2.2 k hk).2 p h
/-- The turns are a power of two, at most 16 and at most the slots. -/
theorem turns_pow {p : Profile} (h : Seated p) : ∃ s ≤ 4, turnsOf p = 2 ^ s ∧ 2 ^ s ≤ p.terms.slots.val := by
  have := seated_sizes h
  refine ⟨_, ?_, rfl, Nat.pow_log_le_self 2 (by omega)⟩
  exact Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (by omega) (by omega))
theorem bundles_le (p : Profile) : bundles p ≤ 1280 := Nat.div_le_self ..
theorem turns_spec (W : Words64) {p : Profile} (h : Seated p) : Profile.turns p ⦃ r => r.val = turnsOf p ⦄ := ((parts_holds W).2.2 p h).2.2.2.2.1
theorem values_spec (W : Words64) {p : Profile} (h : Seated p) : Profile.values p ⦃ r => r.val = valuesOf p ⦄ := ((parts_holds W).2.2 p h).2.2.2.1
theorem bundles_spec (W : Words64) {p : Profile} (h : Seated p) : Profile.bundles p ⦃ r => r.val = bundles p ⦄ :=
  ((parts_holds W).2.2 p h).2.2.2.2.2.1
theorem vat {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (p : Usize) (h : p.val < v.val.length) : v.index_usize p = ok v.val[p.val]! := by
  rw [← alloc.vec.Vec.index_slice_index, LargeEngine.Proof.Gauss.vget v p h]
theorem vlend {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (p : Usize) (h : p.val < v.val.length) :
    v.index_mut_usize p = ok (v.val[p.val]!, v.set p) := by rw [← alloc.vec.Vec.index_mut_slice_index, LargeEngine.Proof.Gauss.vput v p h]
theorem first_part : Array.index_usize profile.PLACES 0#usize = ok 1280#usize := by
  unfold profile.PLACES; rfl

end Refine.FrazilLarge.View
