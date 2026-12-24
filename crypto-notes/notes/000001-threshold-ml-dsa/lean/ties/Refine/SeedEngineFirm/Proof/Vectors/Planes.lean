import Refine.SeedEngineFirm.Proof.Vectors.Loads
import Refine.SeedEngine.Proof.Bundle.Cover
import Refine.SeedEngine.Proof.Terms.Products
/-! # Planes of bits from bytes -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Vectors
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Finset (range Ico)

theorem words_of_bytes (W : Words64) (b : Slice U8) (all : alloc.vec.Vec U64) (hl : b.val.length < 2 ^ 56)
    (ha : all.val = List.replicate ((b.val.length + 7) / 8) 0#u64) :
    bundle.firm.planes_loop0 ⟨0#usize, b.len⟩ b all ⦃ r => r.val.length = (b.val.length + 7) / 8 ∧
      ∀ p < 8 * b.val.length, bit r.val p = (number (bytes b.val)).testBit p ⦄ := by
  have M := umax W
  unfold bundle.firm.planes_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec U64) => r.val.length = (b.val.length + 7) / 8 ∧
    ∀ p, bit r.val p = (decide (p < 8 * k) && (number (bytes b.val)).testBit p)) _ _ _ _ (by simp)
    ⟨by simp [ha], fun p => by rw [bit_all_zero fun x hx => List.eq_of_mem_replicate (ha ▸ hx)]; simp⟩ ?_ ?_
  · rintro i it it' v hi e ⟨h1, h2⟩
    have hi : i.val < b.val.length := by simpa using hi
    simp only [bundle.firm.planes_loop0.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    step as ⟨y1, hy1⟩
    step as ⟨r, hr⟩
    step as ⟨sh, hsh⟩
    step as ⟨y2, hy2⟩
    step as ⟨j, hj⟩
    step as ⟨x, back, hx, hb⟩
    step as ⟨x1, hx1⟩
    refine ⟨_, rfl, by simp [hb, h1], fun p => ?_⟩
    have ey : y1.val = y.val := by rw [hy1]; simp
    rw [hb, alloc.vec.Vec.set_val_eq, Take.bit_set _ _ _ (by omega)]
    have old := h2 p
    split
    · rename_i cc
      rw [bit_eq, cc, getElem!_pos _ _ (by omega), ← hx] at old
      rw [hx1, UScalar.val_or, Nat.testBit_or, old, Copy.shl_bit hy2 _ (by omega), ey]
      by_cases c1 : p < 8 * i.val
      · simp [c1, show p < 8 * (i.val + 1) by omega, show ¬ sh.val ≤ p % 64 by omega]
      · by_cases c2 : p < 8 * (i.val + 1)
        · rw [hy, number_bit _ _ _ _ (by omega), show 8 * i.val + (p % 64 - sh.val) = p by omega]
          simp [c1, c2, show sh.val ≤ p % 64 by omega]
        · have : y.val < 2 ^ 8 := y.hBounds
          rw [Nat.testBit_lt_two_pow (this.trans_le (Nat.pow_le_pow_right two_pos (by omega)))]
          simp [c1, c2]
    · rw [old]
      congr 1
      exact decide_eq_decide.2 (by omega)
  · rintro it it' v e ⟨h1, h2⟩
    simp only [bundle.firm.planes_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, h1, fun p hp => by rw [h2, decide_eq_true (by simpa using hp), Bool.true_and]⟩

theorem planes_spec (W : Words64) (m : Usize) (b : Slice U8) (count : Usize) (hm : m.val ≤ 8) (hc : count.val < 2 ^ 40)
    (hb : m.val * count.val ≤ 8 * b.val.length) (hl : b.val.length < 2 ^ 56) :
    bundle.firm.planes m b count ⦃ r => Planes m.val m.val count.val r.val ((List.range count.val).map fun i =>
      ∑ c ∈ range m.val, bitK ((number (bytes b.val)).testBit (c * count.val + i)) * zeta m.val ^ c) ⦄ := by
  have M := umax W
  unfold bundle.firm.planes
  step as ⟨w, hw⟩
  have hw : w.val = (count.val + 63) / 64 := hw
  step as ⟨n, hn⟩
  have hn : n.val = (b.val.length + 7) / 8 := by simpa using hn
  step with fromElem_spec core.clone.CloneU64 0#u64 rfl as ⟨all, ha⟩
  have w8 : m.val * w.val ≤ 8 * w.val := Nat.mul_le_mul_right _ hm
  step as ⟨i2, e2⟩
  step with fromElem_spec core.clone.CloneU64 0#u64 rfl as ⟨out, ho⟩
  step with words_of_bytes W b all hl (hn ▸ ha) as ⟨a, a1, a2⟩
  refine spec_bind (show _ ⦃ (r : alloc.vec.Vec U64) => r.val.length = m.val * w.val ∧ ∀ e < m.val, ∀ i < 64 * w.val,
    bit r.val (64 * (e * w.val) + i) = (decide (i < count.val) && (number (bytes b.val)).testBit (e * count.val + i)) ⦄ from ?_) ?_
  · unfold bundle.firm.planes_loop1
    refine index_loop _ (fun k (r : alloc.vec.Vec U64) => r.val.length = m.val * w.val ∧ ∀ e, ∀ i < 64 * w.val,
      bit r.val (64 * (e * w.val) + i) = (decide (e < k ∧ i < count.val) && (number (bytes b.val)).testBit (e * count.val + i))) _ _ _ _
      (by simp) ⟨by simp [ho, e2], fun e i _ => by rw [bit_all_zero fun x hx => List.eq_of_mem_replicate (ho ▸ hx)]; simp⟩ ?_ ?_
    · rintro c it it' v hc' e ⟨g1, g2⟩
      have c1 : (c.val + 1) * w.val ≤ m.val * w.val := Nat.mul_le_mul_right _ hc'
      have c2 : (c.val + 1) * count.val ≤ m.val * count.val := Nat.mul_le_mul_right _ hc'
      have c3 : (c.val + 1) * w.val = c.val * w.val + w.val := by rw [Nat.add_mul, one_mul]
      rw [Nat.add_mul, one_mul] at c2
      simp only [bundle.firm.planes_loop1.body, e, bind_tc_ok]
      step as ⟨i, ei⟩
      step as ⟨i1, ei1⟩
      have : i1.val * w.val = (c.val + 1) * w.val := by rw [ei1]
      step as ⟨i2, ei2⟩
      step as ⟨s, back, s1, s2, s3⟩
      have s2 : s.val.length = w.val := by have : s.val.length = i2.val - i.val := s2; omega
      step as ⟨i3, ei3⟩
      have old : ∀ i < 64 * w.val, bit s.val i = false := fun j hj => by
        rw [s1, bit_slice _ (by omega), ei, g2 _ j hj, decide_eq_false (by omega), Bool.false_and]
      step with copy_bits_spec W s a.deref 0#usize i3 count (by omega) (by simp; omega) (by simp; omega) (by simp; omega)
        (fun j hj => old _ (by simp; omega)) as ⟨y, y1, y2⟩
      have eb : (back y).val = v.val.setSlice! (c.val * w.val) y.val := by rw [s3, ei]; simp [alloc.vec.Vec.setSlice!]; rfl
      refine ⟨_, rfl, by rw [eb, List.length_setSlice!, g1], fun d j hj => ?_⟩
      rw [eb, Terms.bit_setSlice (by omega)]
      by_cases q : d = c.val
      · subst q
        rw [if_pos (by omega), Nat.add_sub_cancel_left, y2]
        by_cases z : j < count.val
        · rw [if_pos (by simpa using z), deref_val, a2 _ (by simp; omega), ei3]; simp [z]
        · rw [if_neg (by simpa using z), old j hj]; simp [z]
      · have : ¬ (64 * (c.val * w.val) ≤ 64 * (d * w.val) + j ∧ 64 * (d * w.val) + j < 64 * (c.val * w.val + y.val.length)) := fun z =>
          plane_ne (w := 64 * w.val) (i := j) (j := 64 * (d * w.val) + j - 64 * (c.val * w.val)) q hj (by omega) (by
            rw [Nat.mul_left_comm, Nat.mul_left_comm c.val]; omega)
        rw [if_neg this, g2 d j hj]
        congr 1
        exact decide_eq_decide.2 (by omega)
    · rintro it it' v e ⟨g1, g2⟩
      simp only [bundle.firm.planes_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨v, rfl, g1, fun d hd j hj => by rw [g2 d j hj]; simp [hd]⟩
  · rintro r ⟨r1, r2⟩
    refine spec_bind (Cover.wipe_words a) fun _ _ => (spec_ok _).2 ⟨hw ▸ r1, fun c hc' i h1 h2 => ?_, List.map_congr_left fun i hi => ?_⟩
    · rw [← hw] at h2 ⊢
      rw [r2 c hc' i h2, decide_eq_false (by omega), Bool.false_and]
    · have hi := List.mem_range.1 hi
      refine Finset.sum_congr rfl fun c hc' => ?_
      rw [← hw, r2 c (Finset.mem_range.1 hc') i (by omega), decide_eq_true hi, Bool.true_and]

end Refine.SeedEngineFirm.Proof.Vectors
