import Refine.SeedEngine.Proof.Dot.Base
/-! # Entries and runs of bits -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Dots
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof Finset
open seed_engine.program hiding Ring Unit
open Terms

theorem isize_bounds (W : Words64) : Isize.min = -2 ^ 63 ∧ Isize.max = 2 ^ 63 - 1 := by
  constructor
  · rw [Isize.min, Isize.numBits, IScalarTy.numBits, W]
  · rw [Isize.max, Isize.numBits, IScalarTy.numBits, W]
theorem signed_spec (W : Words64) (x : Usize) (h : x.val < 2 ^ 62) : lift (UScalar.hcast .Isize x) ⦃ r => r.val = x.val ⦄ := by
  simp only [lift, spec_ok]
  rw [UScalar.hcast_val_eq, IScalarTy.numBits, W]
  exact Int.bmod_eq_of_le (by omega) (by omega)
theorem unsigned_spec (W : Words64) (x : Isize) (h0 : 0 ≤ x.val) (h : x.val < 2 ^ 62) :
    lift (IScalar.hcast .Usize x) ⦃ r => r.val = x.val.toNat ⦄ := by
  simp only [lift, spec_ok]
  have := IScalar.hcast_val_eq .Usize x
  rw [UScalarTy.numBits, W] at this
  omega
theorem times_le {a : ℕ} {b : ℤ} (ha : a ≤ 2 ^ 20) (hb : |b| ≤ 2 ^ 20) : -2 ^ 40 ≤ a * b ∧ a * b ≤ 2 ^ 40 := by
  have : |(a : ℤ) * b| ≤ 2 ^ 20 * 2 ^ 20 := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul (by exact_mod_cast ha) hb (abs_nonneg _) (by norm_num)
  have := abs_le.1 this
  omega

theorem entry_spec (W : Words64) (v : View) (i b count : Usize) (hv : ViewOk v) (hi : i.val ≤ 2 ^ 20) (hb : b.val ≤ 2 ^ 20)
    (hc : count.val < 2 ^ 62) : View.entry v i b count ⦃ r => r.map (·.val) = entryOf v count.val i.val b.val ⦄ := by
  obtain ⟨lo, hi'⟩ := isize_bounds W
  obtain ⟨h1, h2, h3⟩ := hv
  have t1 := times_le hi h2
  have t2 := times_le hb h3
  have t0 := abs_le.1 h1
  unfold View.entry entryOf
  refine spec_bind (signed_spec W i (by omega)) fun x1 e1 => ?_
  rw [← e1] at t1
  step as ⟨x2, e2⟩
  step as ⟨x3, e3⟩
  refine spec_bind (signed_spec W b (by omega)) fun x4 e4 => ?_
  rw [← e4] at t2
  step as ⟨x5, e5⟩
  step as ⟨a, ea⟩
  have e : v.start.val + i.val * v.row.val + b.val * v.step.val = a.val := by rw [ea, e3, e2, e5, e1, e4]
  simp only [e]
  split
  · have c0 : 0 ≤ a.val := by scalar_tac
    refine spec_bind (signed_spec W count hc) fun x6 e6 => ?_
    split
    · have c1 : a.val < count.val := by rw [← e6]; scalar_tac
      refine spec_bind (unsigned_spec W a c0 (by omega)) fun x7 e7 => ?_
      rw [spec_ok, if_pos ⟨c0, c1⟩, ← e7]; rfl
    · have c1 : ¬ a.val < count.val := by rw [← e6]; scalar_tac
      rw [spec_ok, if_neg fun h => c1 h.2]; rfl
  · have c0 : ¬ 0 ≤ a.val := by scalar_tac
    rw [spec_ok, if_neg fun h => c0 h.1]; rfl
theorem entryOf_lt {v : View} {count i b e : ℕ} (h : entryOf v count i b = some e) : e < count := by
  unfold entryOf at h
  simp only at h
  split at h
  · cases h; omega
  · cases h
theorem checked_spec (W : Words64) (d : Dot) (g : Usize) (hd : d.cols.val ≤ 2 ^ 20) :
    Dot.checked d g ⦃ d' own => own.wire = d'.left.wire ∧ own.start.val = 0 ∧
      open Classical in if Swaps d g.val then d' = swapped d ∧ own.row.val = d.cols.val ∧ own.step.val = 1
      else d' = d ∧ own.row.val = 1 ∧ own.step.val = d.cols.val ⦄ := by
  have z : (0#isize).val = 0 := by simp
  have o : (1#isize).val = 1 := by simp
  unfold Dot.checked
  refine spec_bind (signed_spec W d.cols (by omega)) fun c e => ?_
  split
  · split
    · have s : Swaps d g.val := ⟨by scalar_tac, by scalar_tac⟩
      exact (spec_ok _).2 ⟨rfl, z, by rw [if_pos s]; exact ⟨rfl, e, o⟩⟩
    · have s : ¬ Swaps d g.val := fun s => by have := s.2; scalar_tac
      exact (spec_ok _).2 ⟨rfl, z, by rw [if_neg s]; exact ⟨rfl, o, e⟩⟩
  · have s : ¬ Swaps d g.val := fun s => by have := s.1; scalar_tac
    exact (spec_ok _).2 ⟨rfl, z, by rw [if_neg s]; exact ⟨rfl, o, e⟩⟩
theorem take_spec (W : Words64) (plane : Slice U64) (a len : Usize) (h1 : 1 ≤ len.val) (h2 : len.val ≤ 64)
    (h3 : a.val + len.val ≤ 64 * plane.val.length) :
    terms.dot.take plane a len ⦃ r => ∀ i, r.val.testBit i = (i < len.val && bit plane.val (a.val + i)) ⦄ := by
  have M := umax W
  unfold terms.dot.take
  step as ⟨k, hk⟩
  step as ⟨s, hs⟩
  step as ⟨w, hw⟩
  step as ⟨x, hx⟩
  step as ⟨i1, hi1⟩
  have xb : ∀ j, a.val % 64 + j < 64 → x.val.testBit j = bit plane.val (a.val + j) := fun j hj => by
    rw [hx, Nat.testBit_shiftRight, hw, Copy.bit_at _ _ _ _ (by omega)]; congr 1; omega
  refine spec_bind (Pₘ := fun (x1 : U64) => ∀ j < len.val, x1.val.testBit j = bit plane.val (a.val + j)) ?_ fun x1 hx1 => ?_
  · split
    · rename_i c1
      have c1 : 64 < i1.val := by scalar_tac
      step as ⟨i2, hi2⟩
      step as ⟨w1, hw1⟩
      step as ⟨i4, hi4⟩
      step as ⟨y, hy⟩
      intro j hj
      rw [UScalar.val_or, Nat.testBit_or, Copy.shl_bit hy j (by omega)]
      by_cases c2 : a.val % 64 + j < 64
      · rw [xb j c2, decide_eq_false (by omega)]; simp
      · have : w.val < 2 ^ 64 := w.hBounds
        rw [hx, Nat.testBit_shiftRight, Nat.testBit_lt_two_pow (this.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))),
          decide_eq_true (by omega), hw1, Copy.bit_at _ _ _ _ (by omega), Bool.false_or, Bool.true_and]
        congr 1; omega
    · rename_i c1
      have c1 : i1.val ≤ 64 := by scalar_tac
      rw [spec_ok]
      exact fun j hj => xb j (by omega)
  step as ⟨i2, hi2⟩
  step as ⟨u, hu⟩
  intro j
  have top : U64.rMax = 2 ^ 64 - 1 := by simp [U64.rMax]
  rw [UScalar.val_and, Nat.testBit_and, hu, Nat.testBit_shiftRight, top, Nat.testBit_two_pow_sub_one]
  by_cases c : j < len.val
  · rw [hx1 j c, decide_eq_true (by omega), decide_eq_true c, Bool.and_true, Bool.true_and]
  · rw [decide_eq_false (by omega), decide_eq_false c, Bool.and_false, Bool.false_and]

theorem entries_holds : Entries := fun W => ⟨entry_spec W, checked_spec W⟩

end Refine.SeedEngine.Batch.Proof.Dots
