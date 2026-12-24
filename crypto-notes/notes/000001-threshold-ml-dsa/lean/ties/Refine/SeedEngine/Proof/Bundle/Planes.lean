import Refine.SeedEngine.Proof.Bundle.Code
/-! # Sums of planes, and the reduction of a table of planes -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Product
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof
variable {m w : ℕ}

theorem xor_into_spec (a x : Slice U64) (h : a.val.length ≤ x.val.length) :
    bundle.xor_into a x ⦃ r => r.val.length = a.val.length ∧ ∀ i < a.val.length, r.val[i]! = a.val[i]! ^^^ x.val[i]! ⦄ := by
  unfold bundle.xor_into bundle.xor_into_loop
  have hn : (Slice.len a).val = a.val.length := by simp
  refine index_loop _ (fun k r => r.val.length = a.val.length ∧ (∀ t < k, r.val[t]! = a.val[t]! ^^^ x.val[t]!) ∧
    ∀ t, k ≤ t → r.val[t]! = a.val[t]!) _ _ _ a (by simp) ⟨rfl, by simp, by simp⟩ ?_ ?_
  · rintro i it it' s hi e ⟨l, p, q⟩
    rw [hn] at hi
    simp only [bundle.xor_into_loop.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    step as ⟨u, hu⟩
    step as ⟨z, hz⟩
    step as ⟨s', hs⟩
    have hz' : z = a.val[i.val]! ^^^ x.val[i.val]! := by
      rw [← q i.val le_rfl, getElem!_pos s.val _ (by omega), getElem!_pos x.val _ (by omega), ← hu, ← hv]
      exact UScalar.eq_of_val_eq hz
    refine ⟨_, rfl, by simp [hs, l], fun t ht => ?_, fun t ht => ?_⟩
    · by_cases c : t = i.val
      · subst c; rw [hs, ← hz']; simp_lists
      · rw [← p t (by omega), hs]; simp_lists
    · rw [← q t (by omega), hs]; simp_lists
  · rintro it it' s e ⟨l, p, -⟩
    simp only [bundle.xor_into_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, l, hn ▸ p⟩
theorem and_into_spec (a x y : Slice U64) (h : a.val.length ≤ x.val.length) (h' : a.val.length ≤ y.val.length) :
    bundle.and_into a x y ⦃ r => r.val.length = a.val.length ∧
      ∀ i < a.val.length, r.val[i]! = a.val[i]! ^^^ (x.val[i]! &&& y.val[i]!) ⦄ := by
  unfold bundle.and_into bundle.and_into_loop
  have hn : (Slice.len a).val = a.val.length := by simp
  refine index_loop _ (fun k r => r.val.length = a.val.length ∧ (∀ t < k, r.val[t]! = a.val[t]! ^^^ (x.val[t]! &&& y.val[t]!)) ∧
    ∀ t, k ≤ t → r.val[t]! = a.val[t]!) _ _ _ a (by simp) ⟨rfl, by simp, by simp⟩ ?_ ?_
  · rintro i it it' s hi e ⟨l, p, q⟩
    rw [hn] at hi
    simp only [bundle.and_into_loop.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    step as ⟨v', hv'⟩
    step as ⟨c, hc⟩
    step as ⟨u, hu⟩
    step as ⟨z, hz⟩
    step as ⟨s', hs⟩
    have hz' : z = a.val[i.val]! ^^^ (x.val[i.val]! &&& y.val[i.val]!) := by
      rw [← q i.val le_rfl, getElem!_pos s.val _ (by omega), getElem!_pos x.val _ (by omega), getElem!_pos y.val _ (by omega),
        ← hu, ← hv, ← hv', ← (UScalar.eq_of_val_eq hc : c = v &&& v')]
      exact UScalar.eq_of_val_eq hz
    refine ⟨_, rfl, by simp [hs, l], fun t ht => ?_, fun t ht => ?_⟩
    · by_cases c : t = i.val
      · subst c; rw [hs, ← hz']; simp_lists
      · rw [← p t (by omega), hs]; simp_lists
    · rw [← q t (by omega), hs]; simp_lists
  · rintro it it' s e ⟨l, p, -⟩
    simp only [bundle.and_into_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, l, hn ▸ p⟩

/-- Bit β of a word, in K. -/
def bitAt (u : U64) (β : ℕ) : K := ((u.val.testBit β).toNat : K)
theorem bitAt_xor (u v : U64) (β : ℕ) : bitAt (u ^^^ v) β = bitAt u β + bitAt v β := by
  rw [bitAt, UScalar.val_xor, Nat.testBit_xor, castK_xor]; rfl
theorem bitAt_and (u v : U64) (β : ℕ) : bitAt (u &&& v) β = bitAt u β * bitAt v β := by
  simp only [bitAt, UScalar.val_and, Nat.testBit_and]
  cases u.val.testBit β <;> cases v.val.testBit β <;> simp
theorem lane_words (l : List U64) (i : ℕ) : lane m w l i = ∑ c ∈ Finset.range m, bitAt l[c * w + i / 64]! (i % 64) * zeta m ^ c :=
  Finset.sum_congr rfl fun c _ => by rw [bit_eq, Nat.mul_add_div (by norm_num), Nat.mul_add_mod]; rfl
theorem place_lt {c t : ℕ} (hc : c < m) (ht : t < w) : c * w + t < m * w := by
  have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hc)
  rw [Nat.succ_mul] at this; omega
theorem xor_lanes_spec (a x : Slice U64) (ha : a.val.length = m * w) (hx : x.val.length = m * w) :
    bundle.xor_into a x ⦃ r => r.val.length = m * w ∧ ∀ i < 64 * w, lane m w r.val i = lane m w a.val i + lane m w x.val i ⦄ := by
  refine spec_mono (xor_into_spec a x (by omega)) fun r ⟨h1, h2⟩ => ⟨h1.trans ha, fun i hi => ?_⟩
  rw [lane_words, lane_words, lane_words, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [h2 _ (ha ▸ place_lt (Finset.mem_range.1 hc) (by omega)), bitAt_xor, add_mul]

abbrev Table := Array (Array U64 16#usize) 15#usize
/-- The sum over the first n planes of a table, at bit β of word t. -/
def tableAt (m : ℕ) (p : Table) (n t β : ℕ) : K := ∑ c ∈ Finset.range n, bitAt ((p.val[c]!).val[t]!) β * zeta m ^ c
theorem tableAt_set (p : Table) (i : Usize) (a : Array U64 16#usize) {n t β : ℕ} {d : K} (hi : i.val < n) (hn : n ≤ 15)
    (h : bitAt a.val[t]! β = bitAt (p.val[i.val]!).val[t]! β + d) :
    tableAt m (p.set i a) n t β = tableAt m p n t β + d * zeta m ^ i.val := by
  have : ∀ c ∈ Finset.range n, bitAt (((p.set i a).val[c]!).val[t]!) β * zeta m ^ c =
      bitAt ((p.val[c]!).val[t]!) β * zeta m ^ c + if c = i.val then d * zeta m ^ i.val else 0 := fun c _ => by
    split
    · rename_i e; subst e
      rw [Residue.set_same _ _ _ (by simp; omega), h, add_mul]
    · rename_i e
      rw [Residue.set_other _ _ _ (Ne.symm e), add_zero]
  rw [tableAt, Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_range.2 hi)]
  rfl

theorem add_low_spec (e : small.Small) (p : Table) (top : Array U64 16#usize) (a : Usize) (n : ℕ) (h : IsSmall e m)
    (ha : a.val + m ≤ n) (hn : n ≤ 15) :
    bundle.add_low e p top a ⦃ r => ∀ t < 16, ∀ β, tableAt m r n t β = tableAt m p n t β + bitAt top.val[t]! β * zeta m ^ (a.val + m) ⦄ := by
  unfold bundle.add_low bundle.add_low_loop
  obtain ⟨hd, hm, hl⟩ := h
  obtain ⟨-, h8, hlow⟩ := hd.bounds
  refine index_loop _ (fun k r => ∀ t < 16, ∀ β, tableAt m r n t β = tableAt m p n t β + bitAt top.val[t]! β * zeta m ^ a.val *
    ∑ c ∈ Finset.range k, ((e.low.val.testBit c).toNat : K) * zeta m ^ c) _ _ _ p (by simp) (by simp) ?_ ?_
  · rintro c it it' s hc nx hI
    simp only [bundle.add_low_loop.body, nx, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have hb : i2 = 1#u8 ↔ e.low.val.testBit c.val := by
      rw [UScalar.eq_equiv, e2, UScalar.val_and, e1, show (1#u8 : U8).val = 1 from rfl, shr_and_one]
    split
    · step as ⟨i3, e3⟩
      step as ⟨u, back, g1, g2⟩
      simp only [lift, bind_tc_ok, Array.to_slice_mut]
      refine spec_bind (xor_into_spec u.to_slice top.to_slice (by simp)) fun s2 ⟨l2, h2⟩ => (spec_ok _).2 ⟨_, rfl, fun t ht β => ?_⟩
      have l2' : s2.val.length = (16#usize : Usize).val := by simpa using l2
      have := h2 t (by simpa using ht)
      rw [g2, tableAt_set s i3 _ (d := bitAt top.val[t]! β) (by omega) hn, hI t ht, Finset.sum_range_succ, hb.1 ‹_›, e3, pow_add]
      · simp only [Bool.toNat_true, Nat.cast_one]; ring
      · rw [Array.from_slice_val _ _ l2', this, bitAt_xor, to_slice_val, to_slice_val, g1, getElem!_pos s.val i3.val]
    · have : e.low.val.testBit c.val = false := by simpa [hb] using ‹¬ i2 = 1#u8›
      refine (spec_ok _).2 ⟨_, rfl, fun t ht β => ?_⟩
      rw [hI t ht, Finset.sum_range_succ, this]; simp
  · rintro it it' s nx hI
    simp only [bundle.add_low_loop.body, nx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun t ht β => ?_⟩
    rw [hI t ht, hm, hl, ← digits_eq _ hlow, pow_add, zeta_root hd, mul_assoc]; rfl
theorem lower_spec (e : small.Small) (p : Table) (h : IsSmall e m) :
    bundle.lower e p ⦃ r => ∀ t < 16, ∀ β, tableAt m r m t β = tableAt m p (2 * m - 1) t β ⦄ := by
  unfold bundle.lower bundle.lower_loop
  have hm := h.2.1
  obtain ⟨h2, h8, -⟩ := h.1.bounds
  step as ⟨n, hn⟩
  refine index_loop _ (fun k r => ∀ t < 16, ∀ β, tableAt m r (2 * m - 1 - k) t β = tableAt m p (2 * m - 1) t β) _ _ _ p (by simp)
    (by simp) ?_ ?_
  · rintro k it it' s hk nx hI
    simp only [bundle.lower_loop.body, nx, bind_tc_ok]
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨top, ht⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    refine spec_bind (add_low_spec e s top i6 i4.val h (by omega) (by omega)) fun r hr => (spec_ok _).2 ⟨_, rfl, fun t h16 β => ?_⟩
    rw [← hI t h16, show 2 * m - 1 - (k.val + 1) = i4.val by omega, show 2 * m - 1 - k.val = i4.val + 1 by omega, hr t h16,
      show i6.val + m = i4.val by omega, ht, tableAt, tableAt, Finset.sum_range_succ, getElem!_pos s.val i4.val]
  · rintro it it' s nx hI
    simp only [bundle.lower_loop.body, nx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun t ht β => ?_⟩
    rw [← hI t ht, show 2 * m - 1 - n.val = m by omega]

end Refine.SeedEngine.Batch.Proof.Product
