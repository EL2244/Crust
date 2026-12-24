import Refine.SeedEngine.Proof.Dot.Turn
import Refine.SeedEngine.Proof.Dot.Entry
/-! # Dots of bits with short entries -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Dots
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof Finset
open seed_engine.program hiding Ring Unit
open Terms

/-- The place of lane t in a word, for terms at a stride that divides 64. -/
theorem place {s : ℕ} (hs : ∃ k ≤ 6, s = 2 ^ k) (b t : ℕ) : b * s % 64 + s ≤ 64 ∧
    (t / s = b ↔ t / 64 = b * s / 64 ∧ b * s % 64 ≤ t % 64 ∧ t % 64 - b * s % 64 < s) ∧ (t / s = b → t % s = t % 64 - b * s % 64) := by
  obtain ⟨k, hk, rfl⟩ := hs
  interval_cases k <;> omega

theorem lay_plane_spec (W : Words64) (plane : Slice U64) (v : View) (i entries s : Usize) (d : Dot) (into : Slice U64)
    (hw : plane.val.length < 2 ^ 32) (hv : ViewOk v) (hi : i.val ≤ 2 ^ 20) (hb : Size d.inner) (ho : Size d.outer) (short : d.outer.val ≤ 64)
    (he : entries.val = 64 * plane.val.length / d.outer.val) (hs : s.val = stride d.outer.val) (hl : into.val.length = width d)
    (hz : ∀ t, bit into.val t = false) : terms.dot.lay_plane plane v i entries s d into ⦃ r => r.val.length = width d ∧ ∀ t,
      bit r.val t = (t / s.val < d.inner.val && t % s.val < d.outer.val &&
        (entryOf v entries.val i.val (t / s.val)).elim false fun e => bit plane.val (e * d.outer.val + t % s.val)) ⦄ := by
  unfold terms.dot.lay_plane terms.dot.lay_plane_loop
  have big := umax W
  obtain ⟨s1, s2⟩ := stride_cases short
  have s3 := stride_le short
  rw [← hs] at s1 s2 s3
  have wd : width d = (d.inner.val * s.val + 63) / 64 := by rw [width, if_neg (by omega), hs]
  have small : entries.val ≤ 64 * plane.val.length := he ▸ Nat.div_le_self _ _
  obtain ⟨b1, b2⟩ := hb
  obtain ⟨o1, -⟩ := ho
  refine index_loop _ (fun k (r : Slice U64) => r.val.length = width d ∧ ∀ t, bit r.val t = (t / s.val < k && t % s.val < d.outer.val &&
    (entryOf v entries.val i.val (t / s.val)).elim false fun e => bit plane.val (e * d.outer.val + t % s.val))) _ _ _ into (by simp)
    ⟨hl, by simpa using hz⟩ ?_ ?_
  · rintro b it it' x hb e ⟨lx, p⟩
    simp only [terms.dot.lay_plane_loop.body, e, bind_tc_ok]
    refine spec_bind (entry_spec W v i b entries hv hi (by omega) (by omega)) fun o ho => ?_
    cases o with
    | none =>
      refine spec_ok _ |>.2 ⟨_, rfl, lx, fun t => ?_⟩
      rw [p]
      by_cases c : t / s.val = b.val
      · rw [c, ← ho]; simp
      · congr 2; simp only [decide_eq_decide]; omega
    | some e =>
      have lt := entryOf_lt ho.symm
      have fits : e.val * d.outer.val + d.outer.val ≤ 64 * plane.val.length :=
        (plane_le lt).trans (he ▸ Nat.div_mul_le_self _ _)
      have at' := plane_le (w := s.val) hb
      have := Nat.mul_le_mul b2 s3.2
      step as ⟨i2, e2⟩
      refine spec_bind (take_spec W plane i2 d.outer o1 short (by omega)) fun y hy => ?_
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      have := Nat.mod_lt i4.val (show 0 < 64 by norm_num)
      step as ⟨i6, e6⟩
      step as ⟨i7, e7⟩
      step as ⟨i8, e8⟩
      step as ⟨i9, e9⟩
      step as ⟨z, hz⟩
      step as ⟨x', hx⟩
      refine ⟨_, rfl, by simp [hx, lx], fun t => ?_⟩
      obtain ⟨q1, q2, q3⟩ := place s2 b.val t
      have old := p t
      have m64 := Nat.mod_lt t (show 0 < 64 by norm_num)
      rw [← e4] at q1 q2 q3
      have j : i8.val = i4.val / 64 := by rw [e8, e7, e4]
      have inside : i8.val < x.val.length := by omega
      rw [bit_eq] at old ⊢
      rw [hx, Slice.set_val_eq]
      by_cases c : t / 64 = i8.val
      · rw [c] at old
        rw [c, List.getElem!_eq_getElem?_getD, List.getElem?_set_self inside, Option.getD_some, hz, UScalar.val_or, Nat.testBit_or, e9,
          ← getElem!_pos x.val _ inside, old, e6, U64.size_eq, show (18446744073709551616 : ℕ) = 2 ^ 64 by norm_num,
          Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, hy, e5, e2]
        by_cases g : t / s.val = b.val
        · rw [← q3 g, g, ← ho]
          have := q2.1 g
          simp [m64, this.2.1]
        · have : (decide (t % 64 ≥ i4.val % 64) && decide (t % 64 - i4.val % 64 < d.outer.val)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
          rw [← Bool.and_assoc (decide (t % 64 ≥ _)), this, Bool.false_and, Bool.and_false, Bool.or_false]
          congr 2; simp only [decide_eq_decide]; omega
      · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c), ← List.getElem!_eq_getElem?_getD, old]
        congr 2; simp only [decide_eq_decide]; omega
  · rintro it it' s e h
    simp only [terms.dot.lay_plane_loop.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, h⟩

theorem lay_rows_spec (W : Words64) (planes : Slice U64) (m : Usize) (v : View) (count : Usize) (d : Dot) (words : Slice U64) (w : ℕ)
    (h1 : 1 ≤ m.val) (h8 : m.val ≤ 8) (hp : planes.val.length = m.val * w) (hw : w < 2 ^ 32) (hv : ViewOk v) (hc : count.val ≤ 2 ^ 20)
    (hi : Size d.inner) (ho : Size d.outer) (short : d.outer.val ≤ 64) (hl : words.val.length = count.val * m.val * width d)
    (hz : ∀ t, bit words.val t = false) : terms.dot.lay_rows planes m v count d words ⦃ r =>
      ShortLaid m.val count.val d r.val (sideBit planes.val w v d.outer.val) ⦄ := by
  unfold terms.dot.lay_rows terms.dot.lay_rows_loop
  have big := umax W
  have o1 := ho.1
  have cm := Nat.mul_le_mul hc h8
  have room : words.val.length ≤ Usize.max := words.property
  have room' : planes.val.length ≤ Usize.max := planes.property
  step as ⟨w', hw'⟩
  have hw' : w'.val = w := by rw [hw', Slice.len_val, Slice.length, hp, Nat.mul_div_cancel_left _ h1]
  refine spec_bind (width_spec W d hi ho) fun len hlen => ?_
  step as ⟨i1, e1⟩
  step as ⟨entries, he⟩
  refine spec_bind (stride_spec W _ short) fun s hs => ?_
  step as ⟨n, hn⟩
  refine spec_mono (run_loop _ n (width d) words (fun i t =>
    if t / stride d.outer.val < d.inner.val ∧ t % stride d.outer.val < d.outer.val then
      sideBit planes.val w v d.outer.val (i / m.val) (t / stride d.outer.val) (i % m.val) (t % stride d.outer.val) else 0)
    (by rw [hl, hn]) hz ?_ ?_) ?_
  · rintro i it it' x hi' e lx zx
    have le := plane_le (w := width d) hi'
    have ma := Nat.mod_lt i.val h1
    have le2 := plane_le (w := w) ma
    have hk : i.val / m.val < count.val := (Nat.div_lt_iff_lt_mul h1).2 (hn ▸ hi')
    rw [hn, ← hl] at le lx
    simp only [terms.dot.lay_rows_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    have : a.val * w'.val ≤ Usize.max := by rw [ha, hw']; omega
    step as ⟨f, hf⟩
    rw [ha, hw'] at hf
    have : i.val * len.val ≤ Usize.max := by rw [hlen]; omega
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    have : i7.val * len.val = i.val * width d + width d := by rw [e7, hlen, Nat.add_mul, one_mul]
    step as ⟨i8, e8⟩
    rw [hlen] at e6
    step as ⟨into, back, g3, g4, g5⟩
    step as ⟨i9, e9⟩
    step as ⟨src, g1, g2⟩
    step as ⟨row, hrow⟩
    have li : into.val.length = width d := by have : into.val.length = _ := g4; omega
    have ls : src.val.length = w := by have : src.val.length = _ := g2; omega
    refine spec_bind (lay_plane_spec W src v row entries s d into (by omega) hv (by omega) hi ho short (by rw [he, e1, hw', ls]) hs li
      fun t => by rw [g3, e6, e8, this, zx]) fun r ⟨p1, p2⟩ => ?_
    refine spec_ok _ |>.2 ⟨_, r.val, rfl, by rw [g5, e6]; simp, p1, fun t ht => ?_⟩
    rw [p2, hs, sideBit, he, e1, hw', hrow]
    split
    · rename_i c
      rw [decide_eq_true c.1, decide_eq_true c.2, Bool.true_and, Bool.true_and]
      cases q : entryOf v (64 * w / d.outer.val) (i.val / m.val) (t / stride d.outer.val) with
      | none => simp
      | some e =>
        have fits := (plane_le (w := d.outer.val) (entryOf_lt q)).trans (Nat.div_mul_le_self _ _)
        simp only [Option.elim]
        rw [g1, bit_slice (by omega) (by omega), hf]
    · rename_i c
      rw [show (decide (t / stride d.outer.val < d.inner.val) && decide (t % stride d.outer.val < d.outer.val)) = false by simpa using c]
      simp
  · rintro it it' s e
    simp [terms.dot.lay_rows_loop.body, e]
  · rintro r ⟨p1, p2⟩
    refine ⟨by rw [p1, hn], fun k hk a ha t ht => ?_⟩
    have := plane_le (w := m.val) hk
    rw [p2 _ (by omega) t ht, Nat.add_comm (k * m.val) a, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha,
      Nat.add_mul_div_right _ _ h1, Nat.div_eq_of_lt ha, Nat.zero_add]

theorem lay_short_spec (W : Words64) (planes : Slice U64) (m : Usize) (v : View) (count : Usize) (d : Dot) (w : ℕ)
    (h1 : 1 ≤ m.val) (h8 : m.val ≤ 8) (hp : planes.val.length = m.val * w) (hw : w < 2 ^ 32) (hv : ViewOk v) (hc : count.val ≤ 2 ^ 20)
    (hi : Size d.inner) (ho : Size d.outer) (short : d.outer.val ≤ 64) : terms.dot.lay planes m v count d ⦃ r =>
      ShortLaid m.val count.val d r.words.val.val (sideBit planes.val w v d.outer.val) ⦄ := by
  unfold terms.dot.lay
  have big := umax W
  have cm := Nat.mul_le_mul hc h8
  have := Nat.mul_le_mul cm (width_le hi ho).2
  have s : terms.dot.SHORT.val = 64 := by simp [terms.dot.SHORT]
  refine spec_bind (width_spec W d hi ho) fun len hlen => ?_
  rw [if_pos (by scalar_tac)]
  step as ⟨i, e⟩
  have : i.val * len.val ≤ Usize.max := by rw [e, hlen]; omega
  step as ⟨i1, e1⟩
  refine spec_bind (fromElem_spec _ _ rfl _) fun z hz => ?_
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  refine spec_bind (lay_rows_spec W planes m v count d _ w h1 h8 hp hw hv hc hi ho short
    (by show z.val.length = _; rw [hz, List.length_replicate, e1, e, hlen]) fun i => ?_) fun r hr => spec_ok _ |>.2 hr
  show bit z.val i = false
  rw [hz, bit_zeros]

end Refine.SeedEngine.Batch.Proof.Dots
