import Refine.MoulinLines.Proof.Table
import Refine.MoulinLines.Proof.Blocks
/-! # The backward transform -/
noncomputable section
namespace Refine.MoulinLines
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset moulin_lines MoulinTracked.Lines MoulinTracked.Rejection Refine.Moulin
open _root_.Moulin (P Fp sign)

open transform
theorem backward_join (x : Slice U64) (m : Usize) (w : U64) {f : ℕ → Fp} {a : Fp} (hx : Fps x.val (2 * m.val) f) (hw : Fp1 w a) :
    transform.join x m w ⦃ r => Fps r.val (2 * m.val) fun g =>
      if g < m.val then f g + f (m.val + g) else a * (f (g - m.val) - f g) ⦄ := by
  unfold transform.join transform.join_loop
  refine Circ.span_loop _ (fun k (s : Slice U64) => Fps s.val (2 * m.val) fun g => if g < k then f g + f (m.val + g) else
    if m.val ≤ g ∧ g < m.val + k then a * (f (g - m.val) - f g) else f g) _ _ _ _ (by simp)
    (hx.congr fun _ _ => by rw [if_neg (by simp), if_neg (by simp)]) ?_ ?_
  · intro j it it' s _ hj e hs
    have len := hs.1
    unfold transform.join_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨i, hi⟩
    step as ⟨v, hv⟩
    have fu : Fp1 u (f j.val) := by
      have := hs.get (i := j.val) (by omega)
      rwa [← hu, if_neg (by omega), if_neg (by omega)] at this
    have fv : Fp1 v (f (m.val + j.val)) := by
      have := hs.get (i := i.val) (by omega)
      rwa [← hv, if_neg (by omega), if_neg (by omega), hi] at this
    step with Circ.add_spec _ _ _ _ fu fv as ⟨c, hc⟩
    step as ⟨x1, hx1⟩
    step with Circ.sub_spec _ _ _ _ fu fv as ⟨d, hd⟩
    step with Circ.mul_spec _ _ _ _ hw hd as ⟨t, ht⟩
    step as ⟨i1, hi1⟩
    have len1 : x1.val.length = 2 * m.val := by rw [hx1]; simpa using len
    step as ⟨s', hs'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hs', hx1, Slice.set_val_eq, Slice.set_val_eq]
    refine ((hs.set j.val hc).set i1.val ht).congr fun k _ => ?_
    by_cases c1 : k = i1.val
    · rw [if_pos c1, if_neg (by omega), if_pos (by omega), show k = m.val + j.val by omega, add_tsub_cancel_left]
    by_cases c0 : k = j.val
    · rw [if_neg c1, if_pos c0, if_pos (by omega), c0]
    · rw [if_neg c1, if_neg c0]
      simp only [show k < j.val + 1 ↔ k < j.val by omega,
        show (m.val ≤ k ∧ k < m.val + (j.val + 1)) ↔ (m.val ≤ k ∧ k < m.val + j.val) by omega]
  · intro it it' s e hs
    unfold transform.join_loop.body
    simp only [e, bind_tc_ok]
    refine spec_ok _ |>.2 ⟨_, rfl, hs.congr fun g hg => ?_⟩
    by_cases c : g < m.val
    · rw [if_pos c, if_pos c]
    · rw [if_neg c, if_neg c, if_pos (by omega)]

theorem backward_layer {t : Transform} {n e : ℕ} (h : Tabled t n) (he : e < n) (x : Slice U64) (m blocks : Usize)
    (hm : m.val = 2 ^ e) (hb : blocks.val = 2 ^ (n - 1 - e)) {f : ℕ → Fp} (hx : Fps x.val (2 ^ n) (gatherIn n f m.val)) :
    Transform.backward_loop0_loop0 ⟨0#usize, blocks⟩ t x m ⦃ r => r.1 = t ∧ Fps r.2.val (2 ^ n) (gatherIn n f (2 * m.val)) ⦄ := by
  have all : 2 * m.val * blocks.val = 2 ^ n := by
    rw [hm, hb, ← pow_succ', ← pow_add]; congr 1; omega
  have cap : 2 ^ n ≤ 2 ^ 17 := Nat.pow_le_pow_right (by decide) h.le
  have half : blocks.val ≤ 2 ^ (n - 1) := hb ▸ Nat.pow_le_pow_right (by decide) (by omega)
  have lenI := h.inverses.1
  unfold Transform.backward_loop0_loop0
  refine Circ.span_loop _ (fun k (s : Slice U64) => Fps s.val (2 ^ n) fun g =>
    if g < 2 * m.val * k then gatherIn n f (2 * m.val) g else gatherIn n f m.val g) _ _ _ _ (by simp)
    (hx.congr fun _ _ => by simp) ?_ ?_
  · intro i it it' s _ hi q hs
    have len := hs.1
    have le : 2 * m.val * (i.val + 1) ≤ 2 ^ n := all ▸ Nat.mul_le_mul_left _ hi
    have ex : 2 * m.val * (i.val + 1) = 2 * m.val * i.val + 2 * m.val := by ring
    unfold Transform.backward_loop0_loop0.body
    simp only [q, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    rw [h1] at h2
    rw [h3, h4] at h5
    step as ⟨y, back, hy, hl, hback⟩
    step as ⟨w, hw⟩
    have fw : Fp1 w ((root n)⁻¹ ^ reversed (n - 1) i.val) := hw ▸ h.inverses.get _
    have fy : Fps y.val (2 * m.val) fun g => gatherIn n f m.val (2 * m.val * i.val + g) := by
      have := fps_slice hs (a := i2.val) (b := i5.val) (by omega)
      rw [← hy, show i5.val - i2.val = 2 * m.val by omega, h2] at this
      exact this.congr fun g _ => if_neg (by omega)
    step with backward_join y m w fy fw as ⟨z, hz⟩
    refine ⟨_, rfl, ?_⟩
    rw [hback, Slice.setSlice!_val, h2]
    refine (fps_setSlice hs hz (by omega)).congr fun g _ => ?_
    split
    · next c =>
      obtain ⟨j, rfl⟩ : ∃ j, g = 2 * m.val * i.val + j := ⟨g - 2 * m.val * i.val, by omega⟩
      rw [if_pos (show _ < 2 * m.val * (i.val + 1) by omega), add_tsub_cancel_left]
      split
      · next d => exact (gatherIn_low f d).symm
      · obtain ⟨k, rfl⟩ : ∃ k, j = m.val + k := ⟨j - m.val, by omega⟩
        rw [add_tsub_cancel_left, gatherIn_high f h.le he hm (hb ▸ hi) (by omega)]
    · simp only [show g < 2 * m.val * (i.val + 1) ↔ g < 2 * m.val * i.val by omega]
  · intro it it' s q hs
    unfold Transform.backward_loop0_loop0.body
    simp only [q, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, rfl, hs.congr fun g hg => if_pos (by omega)⟩

theorem backward_spec {t : Transform} {n : ℕ} (h : Tabled t n) (x : Slice U64) {f : ℕ → Fp} (hx : Fps x.val (2 ^ n) f) :
    Transform.backward t x ⦃ r => Fps r.val (2 ^ n) (gather n f) ⦄ := by
  have len := hx.1
  have cap : 2 ^ n ≤ 2 ^ 17 := Nat.pow_le_pow_right (by decide) h.le
  unfold Transform.backward Transform.backward_loop0
  step with length_spec h as ⟨l, hl⟩
  step
  step as ⟨b, hb⟩
  refine loop.spec_decr_nat (fun y => y.2.2.2.val) (fun y => y.1 = t ∧ ∃ e ≤ n, y.2.2.1.val = 2 ^ e ∧
    y.2.2.2.val = 2 ^ (n - e) / 2 ∧ Fps y.2.1.val (2 ^ n) (gatherIn n f (2 ^ e))) _ _ _ ?_
    ⟨rfl, 0, n.zero_le, rfl, by simp [hb, len], hx.congr fun g _ => (gatherIn_one f g).symm⟩
  rintro ⟨t', s, m, blocks⟩ ⟨rfl, e, he, hm, hb, hs⟩
  dsimp only at hm hb hs ⊢
  unfold Transform.backward_loop0.body
  rcases he.eq_or_lt with rfl | he
  · rw [Nat.sub_self] at hb
    rw [if_neg (by scalar_tac)]
    exact spec_ok _ |>.2 (hs.congr fun g hg => gatherIn_all f hg)
  · have two : 2 ^ (n - e) = 2 * 2 ^ (n - 1 - e) := by rw [← pow_succ']; congr 1; omega
    have next : n - (e + 1) = n - 1 - e := by omega
    have pos : 0 < 2 ^ (n - 1 - e) := by positivity
    have small : 2 ^ e ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) he.le
    rw [if_pos (by scalar_tac)]
    step with backward_layer h he s m blocks hm (by omega) (hm ▸ hs) as ⟨t1, s1, ht, hs1⟩
    step as ⟨m1, hm1⟩
    step as ⟨b1, hb1⟩
    refine ⟨ht, ⟨e + 1, he, by rw [hm1, hm, pow_succ], by rw [next]; omega, ?_⟩, by omega⟩
    rwa [pow_succ', ← hm]
end Refine.MoulinLines
