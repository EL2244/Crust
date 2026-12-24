import Refine.MoulinCore.Proof.Pack.Fits
/-! # Vectors of values of 65 to 128 bits -/
noncomputable section
namespace Refine.Moulin.Bits
open Rust hiding slice_eq array_eq
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core

/-- write_wide appends the values, each in the vector's count of bits, low bits first. -/
theorem write_wide_spec (v : pack.Vector) (out : alloc.vec.Vec U8) (x : Slice U128) (hl : 64 < v.bits.val) (hb : v.bits.val ≤ 128)
    (hn : x.val.length = v.count.val) (hx : ∀ y ∈ nats x.val, y < 2 ^ v.bits.val) (fits : v.count.val * v.bits.val ≤ Usize.max)
    (room : out.val.length + (v.count.val * v.bits.val + 7) / 8 ≤ Usize.max) :
    v.write_wide out x ⦃ r => Rust.bytes r.val = Rust.bytes out.val ++ wrote v.bits.val (nats x.val) ⦄ := by
  unfold pack.Vector.write_wide
  set P := packed v.bits.val (nats x.val)
  step
  step
  refine spec_bind (writer_new P out) fun w hw => spec_bind (len_spec v fits) fun m hm => ?_
  rw [alloc.vec.Vec.reserve, if_pos (hm ▸ room), bind_tc_ok]
  rw [Nat.mul_comm, ← hn, ← Rust.bytes_length out.val] at room
  refine spec_bind (Pₘ := fun r => WriterIs P (Rust.bytes out.val) (v.bits.val * x.val.length) r.2 r.1) ?_ ?_
  · unfold pack.Vector.write_wide_loop
    refine loop.spec_decr_nat (fun s => x.val.length - s.2.2.val) (fun s => s.2.2.val ≤ x.val.length ∧
      WriterIs P (Rust.bytes out.val) (v.bits.val * s.2.2.val) s.2.1 s.1) _ _ _ ?_ ⟨by simp, hw⟩
    rintro ⟨o, w, i⟩ ⟨a1, a2⟩
    unfold pack.Vector.write_wide_loop.body
    dsimp only at *
    by_cases hi : i < x.len
    · have hi' : i.val < x.val.length := hi
      have hm : v.bits.val * (i.val + 1) ≤ v.bits.val * x.val.length := Nat.mul_le_mul_left _ hi'
      rw [Nat.mul_succ] at hm
      have e : x.val[i.val].val = win P (v.bits.val * i.val) v.bits.val := by
        rw [win_packed hx]; simp [nats, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
      rw [if_pos hi]
      step as ⟨y, hy⟩
      step as ⟨lo, hlo⟩
      refine spec_bind (push_spec a2 lo 64#u32 (by simp) ?_ (by show _ + (_ + 64) / 8 ≤ _; omega)) ?_
      · rw [hlo, UScalar.cast_val_eq, hy, e]; exact win_mod _ _ hl.le
      rintro ⟨w1, o1⟩ h1
      step as ⟨y', hy'⟩
      step as ⟨s, hs, _⟩
      step as ⟨hi64, hhi⟩
      step as ⟨k, hk⟩
      refine spec_bind (push_spec h1 hi64 k (by omega) ?_ (by show _ + (_ + 64 + _) / 8 ≤ _; omega)) ?_
      · rw [hhi, UScalar.cast_val_eq, hs, hy', e, Nat.shiftRight_eq_div_pow, win_div _ _ hl.le, hk]
        exact Nat.mod_eq_of_lt ((win_lt ..).trans_le (Nat.pow_le_pow_right two_pos (by simp [UScalarTy.numBits]; omega)))
      rintro ⟨w2, o2⟩ h2
      step as ⟨i', ei⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ei, Nat.mul_succ]
      convert h2 using 1
      simp; omega
    · have e : i.val = x.val.length := by scalar_tac
      simp only [hi, if_false, spec_ok]
      exact e ▸ a2
  · rintro ⟨o, w⟩ h
    exact spec_mono (end_spec h (nats_length x.val ▸ packed_lt hx) _ _ hn fits room) fun r hr => by rw [hr, wrote, nats_length]

/-- read_wide gives the values that the bytes hold, where the high part of each starts within the bytes. -/
theorem read_wide_spec (v : pack.Vector) (y : Slice U8) (hl : 64 < v.bits.val) (hb : v.bits.val ≤ 128)
    (inside : v.count.val = 0 ∨ (v.bits.val * (v.count.val - 1) + 64) / 8 ≤ y.val.length)
    (fits : v.count.val * v.bits.val + 64 ≤ Usize.max) :
    v.read_wide y ⦃ r => nats r.val = taken v.bits.val v.count.val (Rust.bytes y.val) ⦄ := by
  unfold pack.Vector.read_wide
  step
  step
  refine spec_bind (reader_new (num (Rust.bytes y.val))) fun r hr => ?_
  unfold pack.Vector.read_wide_loop
  refine loop.spec_decr_nat (fun s => v.count.val - s.2.2.val) (fun s => s.2.2.val ≤ v.count.val ∧
    ReaderIs (num (Rust.bytes y.val)) (v.bits.val * s.2.2.val) s.1 ∧
    nats s.2.1.val = (List.range s.2.2.val).map fun i => win (num (Rust.bytes y.val)) (v.bits.val * i) v.bits.val) _ _ _ ?_
    ⟨by simp, hr, rfl⟩
  rintro ⟨r, x, i⟩ ⟨a1, a2, a3⟩
  have hx : x.val.length = i.val := by simpa using congrArg List.length a3
  unfold pack.Vector.read_wide_loop.body
  dsimp only at *
  by_cases hi : i < v.count
  · have hi' : i.val < v.count.val := hi
    have hm : v.bits.val * i.val ≤ v.bits.val * (v.count.val - 1) := Nat.mul_le_mul_left _ (by omega)
    have hm' : v.bits.val * (i.val + 1) ≤ v.count.val * v.bits.val := by rw [Nat.mul_comm v.count.val]; exact Nat.mul_le_mul_left _ hi'
    rw [Nat.mul_succ] at hm'
    rw [if_pos hi]
    refine spec_bind (take_spec y a2 64#u32 (by simp) (by omega) (by omega)) ?_
    rintro ⟨lo, r1⟩ ⟨h1, h2⟩
    step as ⟨k, hk⟩
    refine spec_bind (take_spec y h2 k (by omega) (by simp; omega) (by simp; omega)) ?_
    rintro ⟨hi64, r2⟩ ⟨h3, h4⟩
    dsimp only at h1 h3 h4
    step as ⟨a, ha⟩
    step as ⟨b, hb'⟩
    step as ⟨c, hc, _⟩
    step as ⟨d, hd, _⟩
    step as ⟨x', ex⟩
    step as ⟨i', ei⟩
    have ed : d.val = win (num (Rust.bytes y.val)) (v.bits.val * i.val) v.bits.val := by
      have eb : b.val = hi64.val := by scalar_tac
      have ea : a.val = lo.val := by scalar_tac
      have lt := hi64.hBounds
      rw [hd, UScalar.val_or, hc, ea, eb, Nat.mod_eq_of_lt, h1, h3]
      · have := win_or (num (Rust.bytes y.val)) (v.bits.val * i.val) 64 k.val
        rw [show 64 + k.val = v.bits.val by omega] at this
        exact this
      · simp only [Nat.shiftLeft_eq, U128.size, U128.numBits, UScalarTy.numBits] at lt ⊢
        omega
    refine ⟨by omega, ?_, ?_, by omega⟩
    · rw [ei, Nat.mul_succ]
      convert h4 using 1
      simp; omega
    · rw [ei, ex, List.range_succ, List.map_append, nats_append, a3]
      exact congrArg _ (congrArg (· :: []) ed)
  · have e : i.val = v.count.val := by scalar_tac
    simp only [hi, if_false, spec_ok]
    rw [a3, e, taken_range]
end Refine.Moulin.Bits
