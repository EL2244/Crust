import Refine.MoulinCore.Proof.Hadamard.Math
import Refine.MoulinCore.Proof.Hadamard.Pal
namespace Refine.Moulin.Circ
open Rust moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core Moulin.Proof
variable {l l' : List I64} {n k : ℕ} {f g : ℕ → ℤ}

theorem Ints.slice (h : Ints l n f) {a c : ℕ} (hc : c ≤ n) (e : c - a = k) : Ints (l.slice a c) k fun i => f (a + i) :=
  ⟨by simp [List.slice, h.1]; omega, fun i hi => by
    have := h.2 (a + i) (by omega)
    rwa [List.getElem!_slice _ _ _ _ (by rw [h.1]; omega)]⟩
theorem Ints.put (h : Ints l n f) (h' : Ints l' k g) {a : ℕ} (ha : a + k ≤ n) :
    Ints (l.setSlice! a l') n fun i => if a ≤ i ∧ i < a + k then g (i - a) else f i := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  dsimp only
  split
  · rw [List.getElem!_setSlice!_middle _ _ _ _ (by rw [h'.1, h.1]; omega)]; exact h'.2 _ (by omega)
  · rw [List.getElem!_setSlice!_same _ _ _ _ (by rw [h'.1]; omega)]; exact h.2 i hi
theorem Ints.append (h : Ints l n f) (h' : Ints l' k g) : Ints (l ++ l') (n + k) fun i => if i < n then f i else g (i - n) := by
  refine ⟨by simp [h.1, h'.1], fun i hi => ?_⟩
  dsimp only
  split
  · next c => rw [← h.2 i c]; simp [List.getElem?_append_left (h.1 ▸ c)]
  · next c => rw [← h'.2 _ (by omega), ← h.1]; simp [List.getElem?_append_right (h.1 ▸ not_lt.1 c)]
theorem Ints.take (h : Ints l n f) (e : k ≤ n) : Ints (l.take k) k f :=
  ⟨by simp [h.1, e], fun i hi => by rw [← h.2 i (by omega)]; simp [hi]⟩
theorem Ints.drop (h : Ints l (k + n) f) : Ints (l.drop k) n fun i => f (k + i) :=
  ⟨by simp [h.1], fun i hi => by dsimp only; rw [← h.2 _ (by omega)]; simp⟩
theorem exact_word {z : ℤ} (h : |z| < 2 ^ 63) : z.bmod (2 ^ 64) = z := by
  rw [abs_lt] at h
  exact Int.bmod_eq_of_le (by omega) (by omega)
theorem wadd (x y : I64) (h : |x.val + y.val| < 2 ^ 63) : (core.num.I64.wrapping_add x y).val = x.val + y.val := by
  rw [core.num.I64.wrapping_add_val_eq]; exact exact_word h
theorem wsub (x y : I64) (h : |x.val - y.val| < 2 ^ 63) : (core.num.I64.wrapping_sub x y).val = x.val - y.val := by
  rw [core.num.I64.wrapping_sub_val_eq]; exact exact_word h
theorem wmul (x y : I64) (h : |x.val * y.val| < 2 ^ 63) : (core.num.I64.wrapping_mul x y).val = x.val * y.val := by
  rw [core.num.I64.wrapping_mul_val_eq]; exact exact_word h

theorem mixer_butterflies_spec (low high : Slice I64) (hl : Ints low.val n f) (hh : Ints high.val n g)
    (hb : ∀ i < n, |f i| < 2 ^ 62 ∧ |g i| < 2 ^ 62) :
    hadamard.butterflies low high ⦃ r => Ints r.1.val n (fun i => f i + g i) ∧ Ints r.2.val n fun i => f i - g i ⦄ := by
  unfold hadamard.butterflies hadamard.butterflies_loop
  have e : low.len.val = n := by simpa using hl.1
  refine span_loop _ (fun j s => Ints s.1.val n (fun i => if i < j then f i + g i else f i) ∧
    Ints s.2.val n fun i => if i < j then f i - g i else g i) _ _ _ _ (by simp) ⟨by simpa, by simpa⟩ ?_ ?_
  · rintro j it it' ⟨x, y⟩ - hj hn ⟨h1, h2⟩
    have := h1.1; have := h2.1
    simp only [hadamard.butterflies_loop.body, hn, bind_tc_ok] at *
    step as ⟨a, ha⟩
    step as ⟨b, hb'⟩
    have ea : a.val = f j.val := by simpa [ha] using h1.get (i := j.val) (by omega)
    have eb : b.val = g j.val := by simpa [hb'] using h2.get (i := j.val) (by omega)
    have hb := hb j.val (by omega)
    rw [abs_lt, abs_lt] at hb
    simp only [lift, bind_tc_ok]
    step as ⟨s, hs⟩
    step as ⟨t, ht⟩
    refine ⟨_, rfl, ?_, ?_⟩ <;> simp only [hs, ht, Slice.set_val_eq]
    · refine h1.set (by rw [wadd _ _ (by rw [ea, eb, abs_lt]; omega), ea, eb]; simp) fun i _ c => ?_
      split_ifs <;> first | rfl | omega
    · refine h2.set (by rw [wsub _ _ (by rw [ea, eb, abs_lt]; omega), ea, eb]; simp) fun i _ c => ?_
      split_ifs <;> first | rfl | omega
  · rintro it it' ⟨x, y⟩ hn ⟨h1, h2⟩
    simp only [hadamard.butterflies_loop.body, hn, bind_tc_ok]
    exact ⟨_, rfl, h1.congr fun i hi => if_pos (by omega), h2.congr fun i hi => if_pos (by omega)⟩

theorem layer_at {m b j : ℕ} (u v : ℕ → ℤ → ℤ → ℤ) (hj : j < 2 * m) : Slots.layer m u v f (2 * m * b + j) =
    if j < m then u j (f (2 * m * b + j)) (f (2 * m * b + (m + j))) else v (j - m) (f (2 * m * b + (j - m))) (f (2 * m * b + j)) := by
  rw [Slots.layer, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  split
  · next c => rw [show 2 * m * b + j = m * (2 * b) + j by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt c]; congr 2; ring
  · next c =>
    obtain ⟨x, rfl⟩ : ∃ x, j = m + x := ⟨j - m, by omega⟩
    rw [show 2 * m * b + (m + x) - m = 2 * m * b + (m + x - m) by omega, add_tsub_cancel_left]
    congr 1
    rw [show 2 * m * b + (m + x) = m * (2 * b + 1) + x by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
theorem mixer_layer_spec_of (x : Slice I64) (len : Usize) {N : ℕ} (hN : 0 < N) (h0 : 0 < len.val) (hd : 2 * len.val ∣ N)
    (h : Ints x.val N f) (hb : ∀ i < N, |f i| < 2 ^ 62) :
    hadamard.layer x len ⦃ r => Ints r.val N (Slots.layer len.val (fun _ a b => a + b) (fun _ a b => a - b) f) ⦄ := by
  have le := Nat.le_of_dvd hN hd
  have hxl : x.val.length = N := h.1
  have hxb : N ≤ Usize.max := by rw [← hxl]; scalar_tac
  unfold hadamard.layer hadamard.layer_loop
  step as ⟨o, ho⟩
  step as ⟨q, hq⟩
  have full : 2 * len.val * q.val = N := by
    rw [hq, ho]; simp only [Slice.len_val, hxl]; exact Nat.mul_div_cancel' hd
  refine span_loop _ (fun b s => Ints s.val N fun i => if i < 2 * len.val * b then
    Slots.layer len.val (fun _ a b => a + b) (fun _ a b => a - b) f i else f i) _ _ _ _ (by simp) (by simpa) ?_ ?_
  · intro b it it' s _ hb' hn h1
    have := h1.1
    have top : 2 * len.val * (b.val + 1) ≤ N := full ▸ Nat.mul_le_mul_left _ hb'
    have top' := top
    rw [mul_add, mul_one] at top'
    have : b.val ≤ N := by nlinarith
    simp only [hadamard.layer_loop.body, hn, bind_tc_ok]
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
    simp only [hadamard.layer_loop.body, hn, bind_tc_ok]
    exact ⟨_, rfl, h1.congr fun i hi => if_pos (by omega)⟩
theorem mixer_layer_spec (x : Slice I64) (len : Usize) (h0 : 0 < len.val) (hd : 2 * len.val ∣ 11264) (h : Ints x.val 11264 f)
    (hb : ∀ i < 11264, |f i| < 2 ^ 62) :
    hadamard.layer x len ⦃ r => Ints r.val 11264 (Slots.layer len.val (fun _ a b => a + b) (fun _ a b => a - b) f) ⦄ :=
  mixer_layer_spec_of x len (by norm_num) h0 hd h hb

theorem sylvester_spec_of (x : Slice I64) {N : ℕ} (hN : 0 < N) (h256 : 256 ∣ N) (h : Ints x.val N f)
    (hb : ∀ i < N, |f i| ≤ 2 ^ 43) :
    hadamard.sylvester x ⦃ r => Ints r.val N (Mixer.stage f 256) ⦄ := by
  have := sylvester_val
  unfold hadamard.sylvester hadamard.sylvester_loop
  refine loop.spec_decr_nat (fun z => 256 - z.2.val) (fun z => ∃ t ≤ 8, z.2.val = 2 ^ t ∧ Ints z.1.val N (Mixer.stage f (2 ^ t))) _ _ _ ?_
    ⟨0, by simp, by simp, h.congr fun i _ => by rw [pow_zero, Mixer.stage_one]⟩
  rintro ⟨s, len⟩ ⟨t, h1, h2, h3⟩
  dsimp only at h2 h3 ⊢
  unfold hadamard.sylvester_loop.body
  have facts : ∀ t ≤ 8, 0 < 2 ^ t ∧ 2 ^ t ≤ 256 ∧ 2 ^ t * (N / 2 ^ t) = N ∧ (2 ^ t < 256 → t < 8 ∧ 2 * 2 ^ t ∣ N) ∧
      (¬ 2 ^ t < 256 → t = 8) := by
    intro t ht
    have base : 0 < 2 ^ t ∧ 2 ^ t ≤ 256 ∧ (2 ^ t < 256 → t < 8 ∧ 2 * 2 ^ t ∣ 256) ∧ (¬ 2 ^ t < 256 → t = 8) := by
      interval_cases t <;> decide
    have hd : 2 ^ t ∣ N := (Nat.pow_dvd_pow 2 ht).trans h256
    exact ⟨base.1, base.2.1, Nat.mul_div_cancel' hd, fun hl => ⟨(base.2.2.1 hl).1, (base.2.2.1 hl).2.trans h256⟩, base.2.2.2⟩
  obtain ⟨f1, f2, f3, f4, f5⟩ := facts t h1
  split
  · obtain ⟨f4, f6⟩ := f4 (by scalar_tac)
    step with mixer_layer_spec_of (f := Mixer.stage f (2 ^ t)) (N := N) as ⟨r, hr⟩
    · intro i hi
      refine (Mixer.stage_le (B := 2 ^ 43) (n := N / 2 ^ t) (f3.symm ▸ hb) (f3.symm ▸ hi)).trans_lt ?_
      have : ((2 ^ t : ℕ) : ℤ) ≤ 256 := by exact_mod_cast f2
      nlinarith
    step as ⟨c, hc⟩
    refine ⟨⟨t + 1, f4, by rw [hc, h2, pow_succ], hr.congr fun i _ => ?_⟩, by scalar_tac⟩
    rw [h2, pow_succ', Mixer.stage_step f f4]
  · obtain rfl := f5 (by scalar_tac)
    simp only [spec_ok]
    rwa [show 2 ^ 8 = 256 from rfl] at h3
theorem sylvester_spec (x : Slice I64) (h : Ints x.val 11264 f) (hb : ∀ i < 11264, |f i| ≤ 2 ^ 43) :
    hadamard.sylvester x ⦃ r => Ints r.val 11264 (Mixer.stage f 256) ⦄ :=
  sylvester_spec_of x (by norm_num) (by norm_num) h hb
end Refine.Moulin.Circ
