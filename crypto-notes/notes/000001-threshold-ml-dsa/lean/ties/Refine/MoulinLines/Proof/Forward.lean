import Refine.MoulinLines.Proof.Table
import Refine.MoulinLines.Proof.Stages
/-! # The forward transform -/
noncomputable section
namespace Refine.MoulinLines
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset moulin_lines MoulinTracked.Lines MoulinTracked.Rejection Refine.Moulin
open _root_.Moulin (P Fp sign)

open transform
namespace Forward
/-- One block is split at its root. -/
theorem split_spec (x : Slice U64) (m : Usize) (w : U64) {f : ℕ → Fp} {a : Fp} (h : Fps x.val (2 * m.val) f) (hw : Fp1 w a) :
    split x m w ⦃ r => Fps r.val (2 * m.val) fun g =>
      if g < m.val then f g + a * f (m.val + g) else f (g - m.val) - a * f g ⦄ := by
  unfold split split_loop
  refine Circ.span_loop _ (fun k (s : Slice U64) => Fps s.val (2 * m.val) fun g => if g < k then f g + a * f (m.val + g) else
    if m.val ≤ g ∧ g < m.val + k then f (g - m.val) - a * f g else f g) _ _ _ _
    (by simp) (h.congr fun _ _ => by rw [if_neg (by simp), if_neg (by simp)]) ?_ ?_
  · intro j it it' s _ hj e hs
    have len := hs.1
    have cap : 2 * m.val ≤ Usize.max := by scalar_tac
    unfold split_loop.body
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
    step with Circ.mul_spec _ _ _ _ hw fv as ⟨t, ht⟩
    step with Circ.add_spec _ _ _ _ fu ht as ⟨p, hp⟩
    step as ⟨x1, hx1⟩
    step with Circ.sub_spec _ _ _ _ fu ht as ⟨q, hq⟩
    step as ⟨i1, hi1⟩
    have len1 : x1.val.length = 2 * m.val := by rw [hx1]; simpa using len
    step as ⟨s', hs'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hs', hx1, Slice.set_val_eq, Slice.set_val_eq]
    refine ((hs.set j.val hp).set i1.val hq).congr fun k _ => ?_
    by_cases c1 : k = i1.val
    · rw [if_pos c1, if_neg (by omega), if_pos (by omega), c1, hi1, add_tsub_cancel_left]
    by_cases c : k = j.val
    · rw [if_neg c1, if_pos c, if_pos (by omega), c]
    · rw [if_neg c1, if_neg c]
      simp only [show k < j.val + 1 ↔ k < j.val by omega,
        show (m.val ≤ k ∧ k < m.val + (j.val + 1)) ↔ (m.val ≤ k ∧ k < m.val + j.val) by omega]
  · intro it it' s e hs
    unfold split_loop.body
    simp only [e, bind_tc_ok]
    refine spec_ok _ |>.2 ⟨_, rfl, hs.congr fun g hg => ?_⟩
    split
    · rfl
    · exact if_pos (by omega)

/-- One layer splits each block at its root. -/
theorem forward_layer {t : Transform} {n d : ℕ} (h : Tabled t n) (hd : d < n) (x : Slice U64) (m blocks : Usize)
    (hb : blocks.val = 2 ^ d) (hm : 2 * m.val * 2 ^ d = 2 ^ n) {f : ℕ → Fp} (hx : Fps x.val (2 ^ n) (stage (2 * m.val) d f)) :
    Transform.forward_loop0_loop0 ⟨0#usize, blocks⟩ t x m ⦃ r => r.1 = t ∧ Fps r.2.val (2 ^ n) (stage m.val (d + 1) f) ⦄ := by
  have h17 := h.le
  have half : 2 ^ d ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  unfold Transform.forward_loop0_loop0
  refine Circ.span_loop _ (fun k (s : Slice U64) => Fps s.val (2 ^ n) fun g =>
    if g < 2 * m.val * k then stage m.val (d + 1) f g else stage (2 * m.val) d f g) _ _ _ _
    (by simp) (hx.congr fun _ _ => by simp) ?_ ?_
  · intro i it it' s _ hi e hs
    have len := hs.1
    have lr := h.roots.1
    have cap : 2 ^ n ≤ Usize.max := by scalar_tac
    have le : 2 * m.val * (i.val + 1) ≤ 2 ^ n := hm ▸ Nat.mul_le_mul_left _ (by omega)
    have next : 2 * m.val * (i.val + 1) = 2 * m.val * i.val + 2 * m.val := by ring
    unfold Transform.forward_loop0_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨i1, h1⟩
    have m1 : i1.val * i.val = 2 * m.val * i.val := by rw [h1]
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    have m2 : i3.val * i4.val = 2 * m.val * (i.val + 1) := by rw [h3, h4]
    step as ⟨i5, h5⟩
    rw [m1] at h2
    rw [m2] at h5
    step as ⟨u, back, hu, _, hback⟩
    step as ⟨w, hw⟩
    have fw : Fp1 w (node (d + 1) (2 * i.val)) := by
      rw [← table_node h17 hd (hb ▸ hi), hw]; exact h.roots.get _
    have fu : Fps u.val (2 * m.val) fun g => stage (2 * m.val) d f (2 * m.val * i.val + g) := by
      have := fps_slice hs (a := 2 * m.val * i.val) le
      rw [show 2 * m.val * (i.val + 1) - 2 * m.val * i.val = 2 * m.val by omega] at this
      rw [hu, h2, h5]
      exact this.congr fun g _ => if_neg (by omega)
    step with split_spec u m w fu fw as ⟨r, hr⟩
    refine ⟨_, rfl, ?_⟩
    rw [hback, Slice.setSlice!_val, h2]
    refine (fps_setSlice hs hr (by omega)).congr fun g _ => ?_
    split
    · obtain ⟨k, rfl⟩ : ∃ k, g = 2 * m.val * i.val + k := ⟨g - 2 * m.val * i.val, by omega⟩
      rw [add_tsub_cancel_left, if_pos (show 2 * m.val * i.val + k < _ by omega)]
      split
      · simpa using (stage_succ (i := i.val) (by omega) ‹_› zero_lt_two f).symm
      · obtain ⟨j, rfl⟩ : ∃ j, k = m.val + j := ⟨k - m.val, by omega⟩
        have := stage_succ (d := d) (i := i.val) (by omega) (show j < m.val by omega) one_lt_two f
        rw [mul_one, node_odd (by omega)] at this
        rw [this, add_tsub_cancel_left]; ring
    · simp only [show g < 2 * m.val * (i.val + 1) ↔ g < 2 * m.val * i.val by omega]
  · intro it it' s e hs
    unfold Transform.forward_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, rfl, hs.congr fun g hg => if_pos (by rw [hb, hm]; exact hg)⟩
end Forward

open Forward in
theorem forward_spec {t : Transform} {n : ℕ} (h : Tabled t n) (x : Slice U64) {f : ℕ → Fp} (hx : Fps x.val (2 ^ n) f) :
    Transform.forward t x ⦃ r => Fps r.val (2 ^ n) (spread n f) ⦄ := by
  have len := hx.1
  have cap : 2 ^ n ≤ Usize.max := by scalar_tac
  unfold Transform.forward Transform.forward_loop0
  step with length_spec h as ⟨l, hl⟩
  step
  step as ⟨m, hm⟩
  refine loop.spec_decr_nat (fun s => s.2.2.1.val) (fun s => s.1 = t ∧ ∃ d e, d + e = n ∧ s.2.2.2.val = 2 ^ d ∧
    s.2.2.1.val = 2 ^ e / 2 ∧ Fps s.2.1.val (2 ^ n) (stage (2 ^ e) d f)) _ _ _ ?_
    ⟨rfl, 0, n, by simp, rfl, by simpa [len] using hm, hx.congr fun g hg => by simp [stage, Nat.mod_eq_of_lt hg]⟩
  rintro ⟨_, y, m, blocks⟩ ⟨rfl, d, e, rfl, hb, hm, hy⟩
  dsimp only at hb hm hy ⊢
  unfold Transform.forward_loop0.body
  obtain _ | e := e
  · rw [if_neg (by scalar_tac)]
    exact spec_ok _ |>.2 (hy.congr fun g _ => by simp [stage, spread, node, Nat.mod_one, pow_mul])
  · have pos : 0 < 2 ^ e := by positivity
    have hm : m.val = 2 ^ e := by rw [hm, pow_succ]; omega
    have two : 2 ^ (e + 1) = 2 * m.val := by rw [hm, pow_succ']
    have le : 2 ^ (d + 1) ≤ 2 ^ (d + (e + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [if_pos (show m > 0#usize from (UScalar.lt_equiv _ _).2 (by simp [hm]))]
    step with forward_layer h (by omega) y m blocks hb (by rw [← two]; ring) (two ▸ hy) as ⟨t', y', ht, hy'⟩
    step as ⟨m', hm'⟩
    rw [pow_succ] at le
    step as ⟨b', hb'⟩
    exact ⟨ht, ⟨d + 1, e, by omega, by rw [hb', hb, pow_succ], by rw [hm', hm], hm ▸ hy'⟩, by omega⟩
end Refine.MoulinLines
