import Refine.MoulinLines.Proof.Roots
import Refine.MoulinLines.Proof.Calls
/-! # The tables of roots -/
noncomputable section
namespace Refine.MoulinLines
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset moulin_lines MoulinTracked.Lines MoulinTracked.Rejection Refine.Moulin
open _root_.Moulin (P Fp sign)

open transform
/-- The inner loop appends the m values of the table times s. -/
theorem double_spec (out : alloc.vec.Vec U64) (s : U64) (m : Usize) (f : ℕ → Fp) (b : Fp) (hs : Fp1 s b)
    (h : Fps out.val m.val f) (hm : m.val ≤ 2 ^ 16) : table_loop0_loop0 { start := 0#usize, «end» := m } out s ⦃ r =>
      Fps r.val (m.val + m.val) fun i => if i < m.val then f i else f (i - m.val) * b ⦄ := by
  unfold table_loop0_loop0
  refine Circ.span_loop _ (fun k (v : alloc.vec.Vec U64) =>
    Fps v.val (m.val + k) fun i => if i < m.val then f i else f (i - m.val) * b) _ _ _ _
    (by simp) (h.congr fun _ hi => (if_pos hi).symm) ?_ ?_
  · intro i it it' v _ hi e hv
    have len := hv.1
    unfold table_loop0_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨u, hu⟩
    have fu : Fp1 u (f i.val) := by simpa [hu, hi] using hv.get (i := i.val) (by omega)
    step with Circ.mul_spec _ _ _ _ fu hs as ⟨w, hw⟩
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hv']
    refine (fps_push hv hw).congr fun j _ => ?_
    by_cases c : j = m.val + i.val
    · rw [if_pos c, if_neg (by omega), c, add_tsub_cancel_left]
    · rw [if_neg c]
  · intro it it' v e hv
    unfold table_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hv⟩
theorem doubled {t i : ℕ} (b : Fp) (hi : i < 2 ^ t + 2 ^ t) :
    (if i < 2 ^ t then (b ^ 2) ^ reversed t i else (b ^ 2) ^ reversed t (i - 2 ^ t) * b) = b ^ reversed (t + 1) i := by
  split
  · next c => rw [reversed_add 1 c, pow_one, pow_mul]
  · obtain ⟨j, rfl⟩ : ∃ j, i = 2 ^ t + j := ⟨i - 2 ^ t, by omega⟩
    rw [reversed_top (by omega), add_tsub_cancel_left, pow_succ b (2 * _), pow_mul]
theorem table_spec (g : U64) (a : Fp) (hg : Fp1 g a) (count : Usize) (k : ℕ) (hk : k ≤ 16) (hc : count.val = 2 ^ k) :
    table g count ⦃ r => Fps r.val (2 ^ k) fun i => (a ^ ((P - 1) / 2 ^ (k + 1))) ^ reversed k i ⦄ := by
  unfold table table_loop0
  step as ⟨out, ho⟩
  · simp [alloc.vec.Vec.with_capacity]; scalar_tac
  refine loop.spec_decr_nat (fun x : alloc.vec.Vec U64 × Usize => count.val - x.2.val)
    (fun x : alloc.vec.Vec U64 × Usize => ∃ t ≤ k, x.2.val = 2 ^ t ∧
    Fps x.1.val (2 ^ t) fun i => (a ^ ((P - 1) / 2 ^ (t + 1))) ^ reversed t i) _ _ _ ?_ ⟨0, k.zero_le, rfl, ?_⟩
  · rintro ⟨v, m⟩ ⟨t, ht, hm, hv⟩
    dsimp only at hm hv
    have m0 : 0 < 2 ^ t := by positivity
    unfold table_loop0.body
    dsimp only
    split
    · next c =>
      have lt : t < k := (Nat.pow_lt_pow_iff_right one_lt_two).1 (by rw [← hm, ← hc]; exact c)
      have le : 2 ^ t ≤ 2 ^ 16 := Nat.pow_le_pow_right two_pos (by omega)
      step as ⟨p, hp⟩
      step as ⟨p1, hp1⟩
      step as ⟨m1, hm1⟩
      have em : m1.val = 2 ^ t := by rw [hm1, ← hm]; exact UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by simp)
      step as ⟨d, hd⟩
      step as ⟨q, hq⟩
      have eq : q.val = (P - 1) / 2 ^ (t + 1 + 1) := by
        rw [hq, hp1, hp, hd, em, pow_succ, pow_succ, mul_assoc, mul_comm]; rfl
      step with pow_spec _ _ _ hg as ⟨s, hs⟩
      step with double_spec v s m _ _ hs (hm ▸ hv) (by omega) as ⟨v', hv'⟩
      step as ⟨m2, hm2⟩
      refine ⟨⟨t + 1, lt, by rw [hm2, hm, pow_succ], ?_⟩, by have : m.val < count.val := c; omega⟩
      rw [hm, eq, ← half_exponent (n := t + 1) (by omega), pow_mul] at hv'
      rw [pow_succ 2 t, mul_two]
      exact hv'.congr fun i hi => doubled _ hi
    · next c =>
      obtain rfl : t = k := le_antisymm ht ((Nat.pow_le_pow_iff_right one_lt_two).1 (by rw [← hm, ← hc]; exact not_lt.1 c))
      exact spec_ok _ |>.2 hv
  · refine ⟨by simp [ho, alloc.vec.Vec.with_capacity], fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    simpa [ho, alloc.vec.Vec.with_capacity, reversed] using Circ.one_fp
theorem longest_spec : LONGEST ⦃ r => r.val = 2 ^ 17 ⦄ := by
  unfold LONGEST
  rcases System.Platform.numBits_eq with e | e <;> step as ⟨r, hr⟩ <;> simp [hr, Usize.size, Usize.numBits, e]
theorem new_spec (len : Usize) {n : ℕ} (h1 : 1 ≤ n) (h17 : n ≤ 17) (hl : len.val = 2 ^ n) :
    Transform.new len ⦃ t => Tabled t n ⦄ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have le : 2 ^ (k + 1) ≤ 2 ^ 17 := Nat.pow_le_pow_right two_pos h17
  have k0 : 0 < 2 ^ k := by positivity
  have half : len.val / 2 = 2 ^ k := by rw [hl, pow_succ]; omega
  unfold Transform.new
  step
  step with longest_spec as ⟨top, ht⟩
  step
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have z : i2 = 0#usize := UScalar.eq_of_val_eq (by
    rw [hi2, UScalar.val_and, hi1, hl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]; rfl)
  step
  step as ⟨seven, h7⟩
  replace h7 : Fp1 seven 7 := by simpa using h7
  step as ⟨i3, hi3⟩
  step with table_spec seven 7 h7 i3 k (by omega) (hi3.trans half) as ⟨v, hv⟩
  step with Circ.inv_spec _ _ h7 as ⟨f, hf⟩
  step as ⟨i4, hi4⟩
  step with table_spec f 7⁻¹ hf i4 k (by omega) (hi4.trans half) as ⟨w, hw⟩
  exact ⟨h1, h17, hv, hw.congr fun i _ => by rw [inv_pow]; rfl⟩
theorem length_spec {t : Transform} {n : ℕ} (h : Tabled t n) : Transform.length t ⦃ r => r.val = 2 ^ n ⦄ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := h.one; omega⟩
  have le : 2 ^ k ≤ 2 ^ 16 := Nat.pow_le_pow_right two_pos (by have := h.le; omega)
  have len : t.roots.val.length = 2 ^ k := h.roots.1
  unfold Transform.length
  step as ⟨r, hr⟩
  rw [hr, pow_succ']; simp [len]
theorem new_stops (len : Usize) (t : Transform) (h : Transform.new len = ok t) : ∃ n, 1 ≤ n ∧ n ≤ 17 ∧ len.val = 2 ^ n := by
  unfold Transform.new at h
  obtain ⟨h2, h⟩ := of_assert h
  obtain ⟨top, ht, h⟩ := of_bind h
  obtain ⟨h3, h⟩ := of_assert h
  obtain ⟨i1, hi1, h⟩ := of_bind h
  obtain ⟨i2, hi2, h⟩ := of_bind h
  obtain ⟨h4, -⟩ := of_assert h
  have h2 : 2 ≤ len.val := h2
  have h3 : len.val ≤ 2 ^ 17 := of_spec longest_spec ht ▸ h3
  have e1 : i1.val = len.val - 1 := (of_spec (Usize.sub_spec (x := len) (y := 1#usize) (by simp; omega)) hi1).1
  have e2 : i2 = len &&& i1 := by simpa [lift] using hi2.symm
  obtain ⟨n, hn⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (n := len.val) (by omega)).1 (by
    rw [← e1, ← UScalar.val_and, ← e2, h4]; rfl)
  refine ⟨n, Nat.pos_of_ne_zero fun e => ?_, (Nat.pow_le_pow_iff_right one_lt_two).1 (hn ▸ h3), hn⟩
  rw [e] at hn; omega
end Refine.MoulinLines
