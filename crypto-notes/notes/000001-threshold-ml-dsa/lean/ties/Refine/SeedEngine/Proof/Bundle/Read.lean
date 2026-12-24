import Refine.SeedEngine.Proof.Bundle.Code
/-! # Planes from bytes and to bytes -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof
variable {m : ℕ}

theorem bit_all_zero {l : List U64} (h : ∀ x ∈ l, x = 0#u64) (i : ℕ) : bit l i = false := by
  rw [bit_eq]
  by_cases c : i / 64 < l.length
  · rw [getElem!_pos l _ c, h _ (List.getElem_mem c)]; simp
  · rw [getElem!_neg l _ c]; simp
theorem bit_drop (l : List U64) (k j : ℕ) : bit (l.drop k) j = bit l (64 * k + j) := by
  rw [bit_eq, bit_eq, show (64 * k + j) / 64 = k + j / 64 by omega, show (64 * k + j) % 64 = j % 64 by omega]
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
theorem bit_slice (l : List U64) {a z j : ℕ} (h : j < 64 * (z - a)) : bit (l.slice a z) j = bit l (64 * a + j) := by
  rw [← bit_drop, bit_eq, bit_eq, List.slice]
  simp [List.getElem!_eq_getElem?_getD, show j / 64 < z - a by omega]
theorem le_of_bits {n a b : ℕ} (h : ∀ i < 8 * n, a.testBit i = b.testBit i) : le n a = le n b := by
  refine Put.le_congr fun i hi => Nat.eq_of_testBit_eq fun t => ?_
  rw [show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    Nat.testBit_div_two_pow]
  by_cases ht : t < 8
  · rw [h _ (by omega)]
  · simp [ht]
theorem ofDigits_bit (l : List Bool) (i : ℕ) : (Nat.ofDigits (2 ^ 1) (l.map Bool.toNat)).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, Nat.ofDigits_cons, add_comm, Nat.testBit_two_pow_mul_add _ (by cases x <;> simp)]
    cases i with
    | zero => cases x <;> simp
    | succ i => simpa using ih i
theorem coords_lane (hd : Degree m) (w : ℕ) (l : List U64) (i : ℕ) {c : ℕ} (hc : c < m) :
    (coords m (lane m w l i)).testBit c = bit l (64 * (c * w) + i) := by
  have e : lane m w l i = inE m (Nat.ofBits fun c : Fin m => bit l (64 * (c * w) + i)) := by
    rw [inE, digits_eq _ (Nat.ofBits_lt_two_pow _)]
    exact Finset.sum_congr rfl fun c hc => by rw [Nat.testBit_ofBits_lt _ _ (Finset.mem_range.1 hc)]
  rw [e, coords_inE hd (Nat.ofBits_lt_two_pow _), Nat.testBit_ofBits_lt _ _ hc]
/-- The bytes that put_bits writes for plane c of some words are those of coefficient c of their points. -/
theorem plane_bytes (hd : Degree m) {n c : ℕ} (h8 : 8 ∣ n) (hc : c < m) (l : List U64) (_hl : l.length = m * ((n + 63) / 64)) :
    le ((n + 7) / 8) (wide (l.slice (c * ((n + 63) / 64)) ((c + 1) * ((n + 63) / 64)))) =
      pack 1 (((List.range n).map (lane m ((n + 63) / 64) l)).map fun y => ((coords m y).testBit c).toNat) := by
  have e : (((List.range n).map (lane m ((n + 63) / 64) l)).map fun y => ((coords m y).testBit c).toNat) =
      ((List.range n).map fun i => bit l (64 * (c * ((n + 63) / 64)) + i)).map Bool.toNat := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun i _ => congrArg Bool.toNat (coords_lane hd _ l i hc)
  rw [e, pack, List.length_map, List.length_map, List.length_range, mul_one]
  refine le_of_bits fun i hi => ?_
  have hi : i < n := by omega
  rw [ofDigits_bit]
  refine (bit_slice l (by rw [Nat.add_mul, one_mul]; omega)).trans ?_
  simp [List.getD_eq_getElem?_getD, hi]
theorem planeBytes_length {n : ℕ} (h8 : 8 ∣ n) (l : List K) (hl : l.length = n) : (planeBytes m l).length = m * n / 8 := by
  obtain ⟨k, rfl⟩ := h8
  have : (k * 8 + 7) / 8 = k := by omega
  simp [planeBytes, List.length_flatMap, pack, hl, mul_comm 8 k, ← mul_assoc, this]

theorem number_bit (l : List U8) (j t : ℕ) (h : j < l.length) (ht : t < 8) :
    l[j].val.testBit t = (number (bytes l)).testBit (8 * j + t) := by
  rw [Take.byte_digit l j h, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true ht, Bool.true_and, add_comm]
/-- Places in different planes differ. -/
theorem plane_ne {w e c i j : ℕ} (h : e ≠ c) (hi : i < w) (hj : j < w) : e * w + i ≠ c * w + j := by
  rcases Nat.lt_or_gt_of_ne h with d | d
  · have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt d)
    rw [Nat.succ_mul] at this; omega
  · have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt d)
    rw [Nat.succ_mul] at this; omega
/-- The planes under c and the first k bytes of plane c are read. -/
def ReadTo (m n : ℕ) (b : List U8) (c k : ℕ) (r : List U64) : Prop :=
  r.length = m * ((n + 63) / 64) ∧ ∀ e < m, ∀ i < 64 * ((n + 63) / 64), bit r (64 * (e * ((n + 63) / 64)) + i) =
    (decide ((e < c ∧ i < n) ∨ (e = c ∧ i < 8 * k)) && (number (bytes b)).testBit (e * n + i))
theorem read_plane (W : Words64) (b : Slice U8) (planes : Slice U64) (w each c : Usize) {n : ℕ} (hn : n = 8 * each.val)
    (hw : w.val = (n + 63) / 64) (hm : m ≤ 8) (hp : n < 2 ^ 40) (hc : c.val < m) (hb : b.val.length = m * each.val)
    (h : ReadTo m n b.val c.val 0 planes.val) :
    bundle.read_loop0_loop0 ⟨0#usize, each⟩ b planes w each c ⦃ r => ReadTo m n b.val (c.val + 1) 0 r.val ⦄ := by
  have M := Take.usize_max W
  have c1 : (c.val + 1) * each.val ≤ m * each.val := Nat.mul_le_mul_right _ hc
  have c2 : (c.val + 1) * w.val ≤ m * w.val := Nat.mul_le_mul_right _ hc
  have c3 : m * each.val ≤ 8 * each.val := Nat.mul_le_mul_right _ hm
  have c4 : m * w.val ≤ 8 * w.val := Nat.mul_le_mul_right _ hm
  rw [Nat.add_mul, one_mul] at c1 c2
  unfold bundle.read_loop0_loop0
  refine index_loop _ (fun k (r : Slice U64) => ReadTo m n b.val c.val k r.val) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · rintro i it it' v hi e ⟨h1, h2⟩
    rw [← hw] at h1 h2
    simp only [bundle.read_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨y, hy⟩
    step as ⟨y1, hy1⟩
    step as ⟨r, hr⟩
    step as ⟨sh, hsh⟩
    step as ⟨y2, hy2⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨j, hj⟩
    step as ⟨x, hx⟩
    step as ⟨x1, hx1⟩
    step as ⟨s, hs⟩
    have es : s.val = v.val.set j.val x1 := by rw [hs]; simp
    refine ⟨_, rfl, ?_⟩
    rw [ReadTo, ← hw]
    refine ⟨by rw [es, List.length_set, h1], fun d hd p hp => ?_⟩
    have ey : y1.val = y.val := by rw [hy1]; simp
    rw [es, Take.bit_set _ _ _ (by omega), show (64 * (d * w.val) + p) / 64 = d * w.val + p / 64 by omega,
      show (64 * (d * w.val) + p) % 64 = p % 64 by omega]
    have old := h2 d hd p hp
    split
    · rename_i cc
      have hdc : d = c.val := by
        by_contra ne
        exact plane_ne (w := w.val) (i := p / 64) (j := i.val / 8) ne (by omega) (by omega) (by omega)
      subst hdc
      rw [bit_eq, show (64 * (c.val * w.val) + p) / 64 = j.val by omega, show (64 * (c.val * w.val) + p) % 64 = p % 64 by omega,
        getElem!_pos _ _ (by omega), ← hx] at old
      rw [hx1, UScalar.val_or, Nat.testBit_or, old, Copy.shl_bit hy2 _ (by omega), ey]
      by_cases c1 : p < 8 * i.val
      · simp [c1, show p < 8 * (i.val + 1) by omega, show ¬ sh.val ≤ p % 64 by omega]
      · by_cases c2 : p < 8 * (i.val + 1)
        · rw [hy, number_bit _ _ _ _ (by omega), show 8 * i2.val + (p % 64 - sh.val) = c.val * n + p by
            rw [e2, e1, hn, Nat.mul_left_comm c.val 8]; omega]
          simp [c1, c2, show sh.val ≤ p % 64 by omega]
        · have : y.val < 2 ^ 8 := y.hBounds
          rw [Nat.testBit_lt_two_pow (this.trans_le (Nat.pow_le_pow_right two_pos (by omega)))]
          simp [c1, c2]
    · rename_i cc
      rw [old]
      congr 1
      refine decide_eq_decide.2 (or_congr_right (and_congr_right fun hdc => ?_))
      subst hdc
      omega
  · rintro it it' v e ⟨h1, h2⟩
    simp only [bundle.read_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨v, rfl, h1, fun d hd p hp => ?_⟩
    rw [h2 d hd p hp]
    congr 1
    exact decide_eq_decide.2 (by omega)
/-- read on m planes of bytes, bit by bit. -/
theorem read_bits_spec (W : Words64) (b : Slice U8) (points : Usize) (planes : Slice U64) (h8 : 8 ∣ points.val) (hm : m ≤ 8)
    (hp : points.val < 2 ^ 40) (hb : b.val.length = m * points.val / 8) (hl : planes.val.length = m * ((points.val + 63) / 64)) :
    bundle.read b points planes ⦃ r => r.val.length = m * ((points.val + 63) / 64) ∧ ∀ c < m, ∀ i < 64 * ((points.val + 63) / 64),
      bit r.val (64 * (c * ((points.val + 63) / 64)) + i) = (decide (i < points.val) && (number (bytes b.val)).testBit (c * points.val + i)) ⦄ := by
  unfold bundle.read
  step as ⟨w, hw⟩
  have hw : w.val = (points.val + 63) / 64 := hw
  step as ⟨each, he⟩
  have hn : points.val = 8 * each.val := by omega
  have hb : b.val.length = m * each.val := by rw [hb, hn, Nat.mul_left_comm, Nat.mul_div_cancel_left _ (by norm_num)]
  refine spec_bind (core.slice.Slice.fill.spec _ planes 0#u64 (by simp [core.clone.impls.CloneU64.clone])) fun z ⟨z1, z2⟩ => ?_
  have z1 : z.val.length = m * ((points.val + 63) / 64) := z1.trans hl
  apply WP.spec_bind (Pₘ := fun (k : Usize) => k.val = max w.val 1)
  · split
    · rename_i c
      have c : 0 < w.val := c
      rw [WP.spec_ok]; omega
    · rename_i c
      have c : ¬ 0 < w.val := c
      rw [WP.spec_ok]; show 1 = _; omega
  intro w1 h1
  step as ⟨top, ht⟩
  have ht : top.val = m ∨ (top.val = 0 ∧ w.val = 0) := by
    rw [ht, h1, show z.len.val = m * w.val by rw [hw, ← z1]; simp]
    rcases Nat.eq_zero_or_pos w.val with c | c
    · simp [c]
    · rw [max_eq_left c, Nat.mul_div_cancel _ c]; simp
  unfold bundle.read_loop0
  refine index_loop _ (fun c (r : Slice U64) => ReadTo m points.val b.val c 0 r.val) _ _ _ _ (by simp)
    ⟨z1, fun e _ i _ => by rw [bit_all_zero fun x hx => List.eq_of_mem_replicate (z2 ▸ hx)]; simp⟩ ?_ ?_
  · rintro c it it' v hc n h
    simp only [bundle.read_loop0.body, n, bind_tc_ok]
    exact spec_bind (read_plane W b v w each c hn hw hm hp (by omega) hb h) fun r hr => (spec_ok _).2 ⟨r, rfl, hr⟩
  · rintro it it' v n ⟨h1, h2⟩
    simp only [bundle.read_loop0.body, n, bind_tc_ok]
    refine (spec_ok _).2 ⟨v, rfl, h1, fun c hc i hi => ?_⟩
    rw [h2 c hc i hi]
    congr 1
    exact decide_eq_decide.2 (by omega)
theorem readPlanes_spec (W : Words64) (b : Slice U8) (points : Usize) (planes : Slice U64) (h8 : 8 ∣ points.val) (hm : m ≤ 8)
    (hp : points.val < 2 ^ 40) (hb : b.val.length = m * points.val / 8) (hl : planes.val.length = m * ((points.val + 63) / 64)) :
    bundle.read b points planes ⦃ r => r.val.length = m * ((points.val + 63) / 64) ∧ ∀ i < 64 * ((points.val + 63) / 64),
      lane m ((points.val + 63) / 64) r.val i = if i < points.val then planePoint m points.val (bytes b.val) i else 0 ⦄ := by
  refine spec_mono (read_bits_spec W b points planes h8 hm hp hb hl) fun r ⟨h1, h2⟩ => ⟨h1, fun i hi => ?_⟩
  rw [lane, Finset.sum_congr rfl fun c hc => by rw [h2 c (Finset.mem_range.1 hc) i hi]]
  split <;> simp [planePoint, *]

end Refine.SeedEngine.Batch.Proof
