import Refine.MoulinCore.Proof.Fips.Bits
import Refine.MoulinCore.Proof.Fips.BitsRead
/-! # write_values, read_into and read_values over any field -/
noncomputable section
namespace Refine.Moulin.Bits
open Rust hiding slice_eq array_eq
open moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core
open Common (Bytes)
variable {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m)

@[simp] theorem residues_length (l : List F) : (residues L l).length = l.length := by simp [residues]

/-- A vector appends its values, each in its count of bits. -/
theorem vector_write_values_spec (v : pack.Vector) (out : alloc.vec.Vec U8) (x : Slice F) (good : ∀ a ∈ x.val, L.good a)
    (hb : v.bits.val ≤ 64) (hn : x.val.length = v.count.val) (hx : ∀ y ∈ residues L x.val, y < 2 ^ v.bits.val)
    (fits : v.count.val * v.bits.val ≤ Usize.max) (room : out.val.length + (v.count.val * v.bits.val + 7) / 8 ≤ Usize.max) :
    pack.Vector.write_values I v out x ⦃ r => Rust.bytes r.val = Rust.bytes out.val ++ wrote v.bits.val (residues L x.val) ⦄ := by
  unfold pack.Vector.write_values
  set P := packed v.bits.val (residues L x.val)
  refine spec_bind (writer_new P out) fun w hw => spec_bind (len_spec v fits) fun m hm => ?_
  rw [alloc.vec.Vec.reserve, if_pos (hm ▸ room), bind_tc_ok]
  rw [Nat.mul_comm, ← hn, ← Rust.bytes_length out.val] at room
  refine spec_bind (Pₘ := fun r => r.1 = v ∧ WriterIs P (Rust.bytes out.val) (v.bits.val * x.val.length) r.2.2 r.2.1) ?_ ?_
  · unfold pack.Vector.write_values_loop
    refine loop.spec_decr_nat (fun s => x.val.length - s.2.2.val) (fun s => s.2.2.val ≤ x.val.length ∧
      WriterIs P (Rust.bytes out.val) (v.bits.val * s.2.2.val) s.2.1 s.1) _ _ _ ?_ ⟨by simp, hw⟩
    rintro ⟨o, w, i⟩ ⟨a1, a2⟩
    unfold pack.Vector.write_values_loop.body
    dsimp only at *
    by_cases hi : i < x.len
    · have hi' : i.val < x.val.length := hi
      have hm : v.bits.val * (i.val + 1) ≤ v.bits.val * x.val.length := Nat.mul_le_mul_left _ hi'
      rw [Nat.mul_succ] at hm
      rw [if_pos hi]
      step as ⟨t, ht⟩
      refine spec_bind (L.value t (good t (ht ▸ List.getElem_mem _))) fun y hy => spec_bind (push_spec a2 y v.bits hb ?_ (by omega)) ?_
      · rw [win_packed hx, hy, ht]; simp [residues, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
      · rintro ⟨w', o'⟩ h
        step as ⟨i', e⟩
        exact ⟨by omega, by rw [e, Nat.mul_succ]; exact h, by omega⟩
    · have e : i.val = x.val.length := by scalar_tac
      simp only [hi, if_false, spec_ok]
      exact ⟨trivial, e ▸ a2⟩
  · rintro ⟨v', o, w⟩ ⟨rfl, h⟩
    exact spec_mono (end_spec h (residues_length L x.val ▸ packed_lt hx) _ _ hn fits room) fun r hr => by rw [hr, wrote, residues_length]

variable {b : U32} (hB : I.BITS = ok b) (hb : b.val ≤ 64)
include hB hb
/-- write_values writes each value in the bits of its field. -/
theorem write_values_spec (x : Slice F) (good : ∀ a ∈ x.val, L.good a) (fits : x.val.length * b.val ≤ Usize.max) :
    pack.write_values I x ⦃ r => Rust.bytes r.val = wrote b.val (residues L x.val) ⦄ := by
  have hm := L.bits
  rw [hB, spec_ok] at hm
  have : NeZero m := ⟨(Nat.zero_lt_of_lt hm.1).ne'⟩
  simp only [pack.write_values, pack.Vector.of, hB, bind_tc_ok, bind_assoc]
  refine spec_bind L.modulus fun _ _ => vector_write_values_spec L _ _ x good hb rfl (fun y hy => ?_) fits ?_
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy
    exact (ZMod.val_lt _).trans hm.2
  · have : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
    show 0 + (x.val.length * b.val + 7) / 8 ≤ _
    omega
/-- read_into appends as many values as the bytes hold. -/
theorem read_into_spec (h0 : 0 < b.val) (y : Slice U8) (out : alloc.vec.Vec F) (fits : 8 * y.val.length + 64 ≤ Usize.max)
    (room : out.val.length + 8 * y.val.length / b.val ≤ Usize.max) : pack.read_into I y out ⦃ r => ∃ l, r.val = out.val ++ l ∧
      (∀ a ∈ l, L.good a) ∧ l.map L.val = (taken b.val (8 * y.val.length / b.val) (Rust.bytes y.val)).map Nat.cast ⦄ := by
  unfold pack.read_into
  step as ⟨k, hk⟩
  simp only [hB, bind_tc_ok]
  step as ⟨c, hc⟩
  have ec : c.val = b.val := by scalar_tac
  step as ⟨n, hn⟩
  have en : n.val = 8 * y.val.length / b.val := by rw [hn, hk, ec]; simp
  have top : b.val * n.val ≤ 8 * y.val.length := en ▸ Nat.mul_div_le _ _
  refine spec_bind (reader_new (num (Rust.bytes y.val))) fun r hr => ?_
  rw [alloc.vec.Vec.reserve, if_pos (en ▸ room), bind_tc_ok, ← en]
  rw [← en] at room
  unfold pack.read_into_loop
  refine loop.spec_decr_nat (fun s => n.val - s.2.2.val) (fun s => s.2.2.val ≤ n.val ∧
    ReaderIs (num (Rust.bytes y.val)) (b.val * s.2.2.val) s.2.1 ∧ ∃ l, s.1.val = out.val ++ l ∧ (∀ a ∈ l, L.good a) ∧
      l.map L.val = ((List.range s.2.2.val).map fun i => win (num (Rust.bytes y.val)) (b.val * i) b.val).map Nat.cast) _ _ _ ?_
    ⟨by simp, hr, [], by simp, by simp, rfl⟩
  rintro ⟨x, r, i⟩ ⟨a1, a2, l, a3, a4, a5⟩
  have hl : l.length = i.val := by simpa using congrArg List.length a5
  unfold pack.read_into_loop.body
  dsimp only at *
  by_cases hi : i < n
  · have hi' : i.val < n.val := hi
    have hm : b.val * i.val ≤ b.val * n.val := Nat.mul_le_mul_left _ hi'.le
    rw [if_pos hi, hB, bind_tc_ok]
    refine spec_bind (take_spec y a2 b hb (by omega) (by omega)) ?_
    rintro ⟨z, r'⟩ ⟨h1, h2⟩
    refine spec_bind (L.reduce z) fun t ht => ?_
    have : x.val.length < Usize.max := by rw [a3, List.length_append]; omega
    step as ⟨x', ex⟩
    step as ⟨i', ei⟩
    refine ⟨by omega, by rw [ei, Nat.mul_succ]; exact h2, ⟨l ++ [t], by rw [ex, a3, List.append_assoc], ?_, ?_⟩, by omega⟩
    · simpa [or_imp, forall_and, ht.1] using a4
    · rw [ei, List.range_succ, List.map_append, List.map_append, List.map_append, a5]
      exact congrArg _ (congrArg (· :: []) (ht.2.trans (congrArg _ h1)))
  · have e : i.val = n.val := by scalar_tac
    simp only [hi, if_false, spec_ok]
    refine ⟨l, a3, a4, ?_⟩
    rw [a5, e, taken]
    exact congrArg _ (List.ext_getElem (by simp) fun k _ _ => by simp)
theorem read_values_spec (h0 : 0 < b.val) (y : Slice U8) (fits : 8 * y.val.length + 64 ≤ Usize.max) : pack.read_values I y ⦃ r =>
    (∀ a ∈ r.val, L.good a) ∧ r.val.map L.val = (taken b.val (8 * y.val.length / b.val) (Rust.bytes y.val)).map Nat.cast ⦄ :=
  spec_mono (read_into_spec L hB hb h0 y _ fits (by have := Nat.div_le_self (8 * y.val.length) b.val; show 0 + _ ≤ _; omega))
    fun r ⟨l, e, h⟩ => (show r.val = l from e) ▸ h
end Refine.Moulin.Bits
