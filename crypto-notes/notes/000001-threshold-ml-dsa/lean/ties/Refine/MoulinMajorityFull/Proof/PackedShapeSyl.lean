import Refine.MoulinMajorityFull.Proof.MixerLayer
open moulin_majority_full.hadamard
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof
open Refine.MoulinMajorityFull.Circ
variable {f : ℕ → ℤ}

theorem syl_layer256_spec (x : Slice I64) (len : Usize) (h0 : 0 < len.val) (hd : 2 * len.val ∣ 256) (h : Ints x.val 256 f)
    (hb : ∀ i < 256, |f i| < 2 ^ 62) :
    layer x len ⦃ r => Ints r.val 256 (Slots.layer len.val (fun _ a b => a + b) (fun _ a b => a - b) f) ⦄ := by
  have le := Nat.le_of_dvd (by decide) hd
  unfold layer layer_loop
  step as ⟨o, ho⟩
  step as ⟨q, hq⟩
  have full : 2 * len.val * q.val = 256 := by rw [hq, ho, Slice.len_val, show x.length = 256 from h.1]; exact Nat.mul_div_cancel' hd
  refine span_loop _ (fun b s => Ints s.val 256 fun i => if i < 2 * len.val * b then
    Slots.layer len.val (fun _ a b => a + b) (fun _ a b => a - b) f i else f i) _ _ _ _ (by simp) (by simpa) ?_ ?_
  · intro b it it' s _ hb' hn h1
    have := h1.1
    have top : 2 * len.val * (b.val + 1) ≤ 256 := full ▸ Nat.mul_le_mul_left _ hb'
    have top' := top
    rw [mul_add, mul_one] at top'
    have : b.val ≤ 256 := by nlinarith
    simp only [layer_loop.body, hn, bind_tc_ok]
    step as ⟨i0, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    rw [e0] at e1
    rw [e2, e3, mul_add, mul_one] at e4
    step as ⟨w, back, w1, w2, w3⟩
    have hw : Ints w.val (len.val + len.val) fun i => f (2 * len.val * b.val + i) := by
      rw [w1, e1, e4]
      exact (h1.slice top' (by omega)).congr fun i _ => if_neg (by omega)
    have := hw.1
    step as ⟨lo, hi', back', p1, p2, p3, p4, p5⟩
    step with mixer_butterflies_spec lo hi' (p3 ▸ hw.take (by omega)) (p4 ▸ hw.drop) (fun i hi => ⟨hb _ (by omega), hb _ (by omega)⟩)
      as ⟨r1, r2, q1, q2⟩
    refine ⟨_, rfl, ?_⟩
    rw [w3, Slice.setSlice!_val, (p5 r1 r2 q1.1 (by have := q2.1; scalar_tac)).1, e1]
    refine (h1.put (q1.append q2) (by omega)).congr fun i _ => ?_
    rw [mul_add, mul_one]
    split
    · obtain ⟨j, rfl⟩ : ∃ j, i = 2 * len.val * b.val + j := ⟨i - 2 * len.val * b.val, by omega⟩
      rw [if_pos (show 2 * len.val * b.val + j < 2 * len.val * b.val + 2 * len.val by omega), layer_at _ _ (by omega), add_tsub_cancel_left]
      split
      · rfl
      · rw [show len.val + (j - len.val) = j by omega]
    · split_ifs <;> first | rfl | omega
  · intro it it' s hn h1
    simp only [layer_loop.body, hn, bind_tc_ok]
    exact ⟨_, rfl, h1.congr fun i hi => if_pos (by omega)⟩

theorem sylvester256_spec (x : Slice I64) (h : Ints x.val 256 f) (hb : ∀ i < 256, |f i| ≤ 2 ^ 43) :
    sylvester x ⦃ r => Ints r.val 256 (Mixer.stage f 256) ⦄ := by
  have := sylvester_val
  unfold sylvester sylvester_loop
  refine loop.spec_decr_nat (fun z => 256 - z.2.val) (fun z => ∃ t ≤ 8, z.2.val = 2 ^ t ∧ Ints z.1.val 256 (Mixer.stage f (2 ^ t))) _ _ _ ?_
    ⟨0, by simp, by simp, h.congr fun i _ => by rw [pow_zero, Mixer.stage_one]⟩
  rintro ⟨s, len⟩ ⟨t, h1, h2, h3⟩
  dsimp only at h2 h3 ⊢
  unfold sylvester_loop.body
  have facts : ∀ t ≤ 8, 0 < 2 ^ t ∧ 2 ^ t ≤ 256 ∧ 2 ^ t * (256 / 2 ^ t) = 256 ∧ (2 ^ t < 256 → t < 8 ∧ 2 * 2 ^ t ∣ 256) ∧
    (¬ 2 ^ t < 256 → t = 8) := by decide
  obtain ⟨f1, f2, f3, f4, f5⟩ := facts t h1
  split
  · obtain ⟨f4, f6⟩ := f4 (by scalar_tac)
    step with syl_layer256_spec (f := Mixer.stage f (2 ^ t)) as ⟨r, hr⟩
    · intro i hi
      refine (Mixer.stage_le (B := 2 ^ 43) (n := 256 / 2 ^ t) (f3.symm ▸ hb) (f3.symm ▸ hi)).trans_lt ?_
      have : ((2 ^ t : ℕ) : ℤ) ≤ 256 := by exact_mod_cast f2
      nlinarith
    step as ⟨c, hc⟩
    refine ⟨⟨t + 1, f4, by rw [hc, h2, pow_succ], hr.congr fun i _ => ?_⟩, by scalar_tac⟩
    rw [h2, pow_succ', Mixer.stage_step f f4]
  · obtain rfl := f5 (by scalar_tac)
    simp only [spec_ok]
    rwa [show 2 ^ 8 = 256 from rfl] at h3
end Refine.MoulinMajorityFull.Packed
