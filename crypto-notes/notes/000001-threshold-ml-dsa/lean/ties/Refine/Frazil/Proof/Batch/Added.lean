import Refine.Frazil.Proof.Batch.Words
import Refine.Frazil.Proof.Batch.Lifted
/-! # Public bits, constants and known bits on the planes of a part -/
noncomputable section
namespace Refine.Frazil.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.batch (Lift)
open seed_engine.run (Run)
open Refine.SeedEngine.Proof (two_pow_G)
open Refine.SeedEngine.Proof.Gr (nats_at add64 mul64 sub64 each_loop bit_val)
open Refine.SeedEngine.Proof.Roots (sget)
variable {m count : ℕ}

/-- The words y are the words x plus d, in each ring in which 2^64 is zero. -/
def Plus (x y : List U64) (d : ℕ → ℕ) : Prop := y.length = x.length ∧
  ∀ (R : Type) [CommRing R], (2 : R) ^ 64 = 0 → ∀ j < x.length, ((y[j]!).val : R) = (x[j]!).val + (d j : R)
theorem Plus.lane {x y : List U64} {d} (h : Plus x y d) (hx : x.length = m * count) {n : ℕ} (hn : n ≤ 64) {i : ℕ} (hi : i < count) :
    laneG m n count y i = laneG m n count x i + ∑ c ∈ Finset.range m, (d (c * count + i) : GR m n) * genG m n ^ c := by
  simp only [laneG, along, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [nats_at, nats_at, h.2 _ (two_pow_G m hn) _ (hx ▸ place_lt (Finset.mem_range.1 hc) hi), add_mul]
/-- A change of plane 0 alone. -/
theorem Plus.first {x y : List U64} {d : ℕ → ℕ} (h : Plus x y fun j => if j < count then d j else 0) (hx : x.length = m * count) (hm : 0 < m) {n : ℕ}
    (hn : n ≤ 64) {i : ℕ} (hi : i < count) : laneG m n count y i = laneG m n count x i + (d i : GR m n) := by
  rw [h.lane hx hn hi, Finset.sum_eq_single 0 (fun c _ h0 => ?_) (by simp; omega)]
  · simp [hi]
  · rw [if_neg, Nat.cast_zero, zero_mul]
    have := Nat.le_mul_of_pos_left count (Nat.pos_of_ne_zero h0)
    omega
/-- The words from a to b change, and the others stay. -/
theorem Plus.inside {x : List U64} {s : List U64} {a b : ℕ} {d} (hb : a ≤ b ∧ b ≤ x.length) (h : Plus (List.slice a b x) s d) :
    Plus x (x.setSlice! a s) fun j => if a ≤ j ∧ j < b then d (j - a) else 0 := by
  have l : (List.slice a b x).length = b - a := by rw [List.slice, List.length_take, List.length_drop]; omega
  refine ⟨List.length_setSlice! .., fun R _ two j hj => ?_⟩
  beta_reduce
  by_cases c : j < a
  · rw [List.getElem!_setSlice!_prefix _ _ _ _ c, if_neg (by omega), Nat.cast_zero, add_zero]
  by_cases e : j < b
  · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by rw [h.1, l]; omega, hj⟩, if_pos (by omega), h.2 R two _ (by omega), List.slice,
      getElem!_pos _ _ (by rw [← List.slice, l]; omega), List.getElem_take, List.getElem_drop, getElem!_pos x j hj]
    simp only [show a + (j - a) = j by omega]
  · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by rw [h.1, l]; omega), if_neg (by omega), Nat.cast_zero, add_zero]
theorem Plus.trans {x y z : List U64} {d e f} (h : Plus x y d) (k : Plus y z e) (s : ∀ j < x.length, d j + e j = f j) :
    Plus x z f := ⟨k.1.trans h.1, fun R _ two j hj => by rw [k.2 R two j (h.1 ▸ hj), h.2 R two j hj, add_assoc, ← Nat.cast_add, s j hj]⟩
theorem Plus.refl (x : List U64) {f} (s : ∀ j < x.length, f j = 0) : Plus x x f := ⟨rfl, fun R _ _ j hj => by rw [s j hj, Nat.cast_zero, add_zero]⟩

theorem add_word_spec (x : Slice U64) (word w : U64) (h : x.val.length = 64) :
    batch.levers.add_word x word w ⦃ y => Plus x.val y.val fun j => (word.val.testBit j).toNat * w.val ⦄ := by
  unfold batch.levers.add_word batch.levers.add_word_loop
  refine spec_mono (each_loop _ (fun j (v : U64) => ∀ (R : Type) [CommRing R], (2 : R) ^ 64 = 0 →
    (v.val : R) = (x.val[j]!).val + ((word.val.testBit j).toNat * w.val : ℕ)) _ _ (by simp [h]) ?_ ?_) fun r ⟨l, p, _⟩ => ⟨l, fun R _ two j hj => p j (by simpa [h] using hj) R two⟩
  · rintro i it it' y hi nx l e
    have hi : i.val < 64 := by simpa using hi
    simp only [batch.levers.add_word_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget y i (by omega), lift]
    step as ⟨s, hs⟩
    step as ⟨t, et⟩
    refine ⟨_, fun R _ two => ?_, by rw [et]⟩
    rw [add64 two, mul64 two, e, UScalar.val_and, hs, show (1#u64 : U64).val = 1 from rfl, bit_val, Nat.cast_mul]
  · rintro it it' y nx
    simp only [batch.levers.add_word_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
theorem add_bits_spec (x bits : Slice U64) (w : U64) (h : x.val.length % 64 = 0) (hb : x.val.length ≤ 64 * bits.val.length) :
    batch.levers.add_bits x bits w ⦃ y => Plus x.val y.val fun j => (bit bits.val j).toNat * w.val ⦄ := by
  have := x.property
  unfold batch.levers.add_bits batch.levers.add_bits_loop
  refine spec_bind (show core.num.Usize.is_multiple_of x.len 64#usize ⦃ b => b = true ⦄ by
    simp [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, h]) ?_
  rintro _ rfl
  simp only [massert, if_true, bind_tc_ok]
  step as ⟨n, hn⟩
  have hn : n.val = x.val.length / 64 := by simpa using hn
  refine index_loop _ (fun k (y : Slice U64) => Plus x.val y.val fun j => if j < 64 * k then (bit bits.val j).toNat * w.val else 0) _ _ _ _
    (by simp) (.refl _ (by simp)) ?_ ?_
  · intro k it it' y hk nx e
    have ly := e.1
    simp only [batch.levers.add_bits_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨a, ha⟩
    step as ⟨a', ha'⟩
    step as ⟨b, hb'⟩
    step as ⟨s, back, hs, ls, hback⟩
    simp only [sget bits k (by omega), bind_tc_ok]
    step with add_word_spec s _ w (by simp only [Slice.length] at ls; omega) as ⟨u, hu⟩
    have ins := Plus.inside (a := a.val) (b := b.val) (by omega) (hs ▸ hu)
    rw [← Slice.setSlice!_val, ← hback] at ins
    refine ⟨_, rfl, e.trans ins fun j hj => ?_⟩
    by_cases c : j < 64 * k.val
    · rw [if_pos c, if_neg (by omega), if_pos (by omega), add_zero]
    · by_cases d : j < 64 * (k.val + 1)
      · rw [if_neg c, if_pos (by omega), if_pos d, zero_add, SeedEngine.Proof.bit_eq, show j / 64 = k.val by omega, show j % 64 = j - a.val by omega]
      · rw [if_neg c, if_neg (by omega), if_neg d, add_zero]
  · intro it it' y nx e
    simp only [batch.levers.add_bits_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, e.trans (.refl _ fun _ _ => rfl) fun j hj => by rw [if_pos (by omega), Nat.add_zero]⟩
theorem add_fixed_spec (x : Slice U64) (v : U64) : batch.levers.add_fixed x v ⦃ y => Plus x.val y.val fun _ => v.val ⦄ := by
  unfold batch.levers.add_fixed batch.levers.add_fixed_loop
  refine spec_mono (each_loop _ (fun j (u : U64) => u = core.num.U64.wrapping_add x.val[j]! v) _ _ (by simp) ?_ ?_)
    fun r ⟨l, p, _⟩ => ⟨l, fun R _ two j hj => by rw [p j (by simpa using hj), add64 two]⟩
  · rintro i it it' y hi nx l e
    have hi : i.val < x.val.length := by simpa using hi
    simp only [batch.levers.add_fixed_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget y i (by omega), lift]
    step as ⟨t, et⟩
    rw [et, e]
  · rintro it it' y nx
    simp only [batch.levers.add_fixed_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
theorem add_planes_spec (x bits : Slice U64) (k : Usize) (g : Array U64 8#usize) (f : U64) (hk : k.val = m ∧ 0 < m ∧ m ≤ 8) (hx : x.val.length = m * count)
    (hc : count % 64 = 0) (hb : count ≤ 64 * bits.val.length) : batch.levers.add_planes x bits k g f ⦃ y => y.val.length = m * count ∧
      ∀ n ≤ 64, ∀ i < count, laneG m n count y.val i = laneG m n count x.val i + elG m n g * f.val * ((bit bits.val i).toNat : ℕ) ⦄ := by
  have := x.property
  unfold batch.levers.add_planes batch.levers.add_planes_loop
  step as ⟨t, ht⟩
  have ht : t.val = count := by rw [ht, hk.1]; simp [hx, Nat.mul_div_cancel_left _ hk.2.1]
  refine index_loop _ (fun c (y : Slice U64) => Plus x.val y.val fun j => if j < count * c then
    (bit bits.val (j % count)).toNat * (core.num.U64.wrapping_mul g.val[j / count]! f).val else 0) _ _ _ _ (by simp) (.refl _ (by simp)) ?_ ?_
  · intro c it it' y hc' nx e
    have ly := e.1
    have le : count * (c.val + 1) ≤ m * count := by rw [Nat.mul_comm m]; exact Nat.mul_le_mul_left _ (by omega)
    have le' : count * (c.val + 1) = count * c.val + count := Nat.mul_succ ..
    simp only [batch.levers.add_planes_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Usize.mul_spec (x := t) (y := c) (by rw [ht]; omega)) fun a ha => ?_
    step as ⟨c', hc''⟩
    refine spec_bind (Usize.mul_spec (x := t) (y := c') (by rw [ht, hc'']; omega)) fun b hb' => ?_
    rw [ht] at ha
    rw [ht, hc''] at hb'
    step as ⟨s, back, hs, ls, hback⟩
    have ls : s.val.length = count := by simp only [Slice.length] at ls; omega
    simp only [SeedEngine.Proof.Gr.aget g c (by simp; omega), lift, bind_tc_ok]
    step with add_bits_spec s bits _ (ls ▸ hc) (ls ▸ hb) as ⟨u, hu⟩
    have ins := Plus.inside (a := a.val) (b := b.val) (by omega) (hs ▸ hu)
    rw [← Slice.setSlice!_val, ← hback] at ins
    refine ⟨_, rfl, e.trans ins fun j hj => ?_⟩
    by_cases d : j < count * c.val
    · rw [if_pos d, if_neg (by omega), if_pos (by omega), add_zero]
    · by_cases d' : j < count * (c.val + 1)
      · have q : j / count = c.val := Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega) (by rw [Nat.mul_comm]; omega)
        have r : j % count = j - a.val := by have := Nat.div_add_mod j count; rw [q] at this; omega
        rw [if_neg d, if_pos (by omega), if_pos d', zero_add, q, r]
      · rw [if_neg d, if_neg (by omega), if_neg d', add_zero]
  · intro it it' y nx e
    simp only [batch.levers.add_planes_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, e.1.trans hx, fun n hn i hi => ?_⟩
    rw [e.lane hx hn hi, elG, along, Finset.sum_mul, Finset.sum_mul]
    refine congrArg _ (Finset.sum_congr rfl fun c hc => ?_)
    rw [if_pos (by rw [hk.1, Nat.mul_comm count]; exact place_lt (Finset.mem_range.1 hc) hi), Nat.mul_add_mod_of_lt hi,
      show (c * count + i) / count = c by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, Nat.zero_add], nats_at,
      Nat.cast_mul, mul64 (two_pow_G m hn)]
    ring
theorem by_group_spec (x : Slice U64) (k : Usize) (hk : k.val = m ∧ 0 < m) (hx : x.val.length = m * count) (hc : count % 64 = 0) :
    batch.levers.by_group x k ⦃ y => y.val.length = m * count ∧ ∀ n, ∀ i < count,
      laneG m n count y.val i = laneG m n count x.val (count / 64 * (i % 64) + i / 64) ⦄ := by
  have := x.property
  have g : tables.levers.GROUP.val = 64 := by unfold tables.levers.GROUP; rfl
  have within : ∀ i < count, count / 64 * (i % 64) + i / 64 < count := fun i hi => by
    have : count / 64 * (i % 64) ≤ count / 64 * 63 := Nat.mul_le_mul_left _ (by omega)
    omega
  unfold batch.levers.by_group batch.levers.by_group_loop
  step as ⟨t, ht⟩
  have ht : t.val = count := by rw [ht, hk.1]; simp [hx, Nat.mul_div_cancel_left _ hk.2]
  step as ⟨z, hz, lz⟩
  refine spec_mono (SeedEngine.Proof.Roots.rewrite_loop _ (fun j (v : U64) => v = x.val[j / count * count + (count / 64 * (j % count % 64) + j % count / 64)]!)
    _ _ (by simpa using lz) ?_ ?_) fun r ⟨l, p⟩ => ⟨by simpa [hx] using l, fun n i hi => ?_⟩
  · rintro j it it' y hj nx l -
    have hj : j.val < m * count := by simpa [hx] using hj
    have l : y.val.length = m * count := by simpa [hx] using l
    have c0 : 0 < count := Nat.pos_of_ne_zero fun e => by simp [e] at hj
    have lt := within _ (Nat.mod_lt j.val c0)
    have pl : j.val / count * count + count ≤ m * count := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj))
    simp only [batch.levers.by_group_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    rw [ht] at ha hb
    refine spec_bind (Usize.mul_spec (x := t) (y := a) (by rw [ht, ha, Nat.mul_comm]; omega)) fun i hi => ?_
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    rw [ht, ha, Nat.mul_comm] at hi
    rw [ht, g] at h1
    rw [hb, g] at h2
    refine spec_bind (Usize.mul_spec (x := i1) (y := i2) (by rw [h1, h2]; omega)) fun i3 h3 => ?_
    rw [h1, h2] at h3
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    rw [hb, g] at h5
    step as ⟨i6, h6⟩
    simp only [sget x i6 (by omega), bind_tc_ok, SeedEngine.Proof.Roots.vmut' y j (by omega), Std.uncurry_apply_pair, spec_ok]
    rw [h6, h4, hi, h3, h5, Nat.add_assoc]
  · rintro it it' y nx
    simp only [batch.levers.by_group_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · simp only [laneG, along]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [nats_at, nats_at, p _ (by simpa [hx] using place_lt (Finset.mem_range.1 hc) hi), Nat.mul_add_mod_of_lt hi,
      show (c * count + i) / count = c by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, Nat.zero_add]]

end Refine.Frazil.Batch
