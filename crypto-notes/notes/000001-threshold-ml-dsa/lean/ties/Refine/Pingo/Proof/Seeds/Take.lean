import Refine.Pingo.Proof.Seeds.Numbers
/-! # Bits, counts and limbs of four lanes -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
namespace Sd
open Finset

theorem lanes_val' : stream.LANES.val = 4 := by simp [stream.LANES]
theorem unbang {α : Type} [Inhabited α] (l : List α) (i : ℕ) (h : i < l.length) : l[i] = l[i]! := (getElem!_pos l i h).symm

theorem size64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
theorem one_shl {n : ℕ} (h : n < 64) : 1 <<< n % U64.size = 2 ^ n := by
  rw [size64, Nat.shiftLeft_eq, one_mul]; exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (a := 2) (by norm_num) h)

theorem set_twice {T : Type} {N : Usize} (x : Std.Array T N) (i : Usize) (a b : T) : (x.set i a).set i b = x.set i b :=
  Std.Array.ext _ _ (by simp [List.set_set])
theorem slice_get {α : Type} [Inhabited α] (l s : List α) (i j : ℕ) (h : i + s.length ≤ l.length) :
    (l.setSlice! i s)[j]! = if i ≤ j ∧ j < i + s.length then s[j - i]! else l[j]! := by
  split
  · simp_lists
  · by_cases j < i <;> simp_lists
theorem set_get {α : Type} [Inhabited α] (l : List α) (i j : ℕ) (x : α) (h : i < l.length) : (l.set i x)[j]! = if j = i then x else l[j]! := by
  split
  · subst_vars; simp_lists
  · simp_lists

theorem take_run (w : Slice Lanes) {st c} (h : Bits w.val st c) (bit : Usize) (n : U32) (h0 : 0 < n.val) (hn : n.val < 64)
    (hb : bit.val + n.val ≤ 64 * c) (hc : c < w.length) :
    seeds.take w bit n ⦃ r => ∀ l < 4, (r.val[l]!).val = Masks.number (st l) bit.val n.val ⦄ := by
  unfold seeds.take
  have hc' : c < w.val.length := hc
  step as ⟨i, hi⟩
  step as ⟨low, hlow⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨high, hhigh⟩
  step as ⟨i3, hi3⟩
  step as ⟨s, hs⟩
  have vs : s.val = bit.val % 64 := by rw [hs, UScalar.cast_val_eq, hi3]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)
  unfold seeds.take_loop
  refine spec_mono (fill_loop _ (fun l v => v.val = Masks.number (st l) bit.val n.val) _ _ _ (by simp) (by simp [lanes_val']) ?_ ?_)
    fun r hr l hl => hr.1 l (by simp) (by simpa [lanes_val'] using hl)
  · intro l it it' x _ hl e _ _
    rw [lanes_val'] at hl
    simp only [seeds.take_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨a1, ha1, _⟩
    step as ⟨b, hb'⟩
    step as ⟨b1, hb1, _⟩
    step as ⟨k, hk⟩
    step as ⟨b2, hb2, _⟩
    step as ⟨o, ho⟩
    step as ⟨p, hp, _⟩
    have vp : p.val = 2 ^ n.val := by rw [hp, one_shl hn]
    have := Nat.one_le_two_pow (n := n.val)
    step as ⟨p1, hp1⟩
    step as ⟨q, hq⟩
    step as ⟨y, hy⟩
    refine ⟨q, ?_, by rw [hy]⟩
    have e0 : bit.val = 64 * i.val + s.val := by omega
    rw [hq, UScalar.val_and, ho, UScalar.val_or, ha1, hp1, vp, e0]
    refine window _ (hi := b.val) (by omega) hn a.hBounds (fun j hj => ?_) (fun d j hj => ?_) fun j hj => ?_
    · rw [ha, hlow, unbang, unbang]; exact h.2 _ hl _ (by omega) j hj
    · rw [hb', hhigh, unbang, unbang, show i2.val = i.val + 1 by omega]; exact h.2 _ hl _ (by omega) j hj
    · rw [hb2, size64, shl_bit _ _ _ (by omega), hb1, size64]
      by_cases d : 64 ≤ s.val + j
      · rw [if_pos (by omega), shl_bit _ _ _ (by omega), if_pos (by omega), if_pos d]; congr 1; omega
      · rw [if_neg d]; split
        · rw [shl_bit _ _ _ (by omega), if_neg (by omega)]
        · rfl
  · intro it it' x e
    simp [seeds.take_loop.body, e]

theorem take_at_spec {L : Usize} (w : Std.Array Lanes L) {st c} (h : Bits w.val st c) (bit : Usize) (n : U32) (h0 : 0 < n.val)
    (hn : n.val < 64) (hb : bit.val + n.val ≤ 64 * c) :
    seeds.take_at bit n w ⦃ r => ∀ l < 4, (r.val[l]!).val = Masks.number (st l) bit.val n.val ⦄ := by
  unfold seeds.take_at
  have hc : c ≤ L.val := by simpa using h.1
  step as ⟨i3, hi3⟩
  step as ⟨s, hs⟩
  have vs : s.val = bit.val % 64 := by rw [hs, UScalar.cast_val_eq, hi3]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)
  unfold seeds.take_at_loop
  refine spec_mono (fill_loop _ (fun l v => v.val = Masks.number (st l) bit.val n.val) _ _ _ (by simp) (by simp [lanes_val']) ?_ ?_)
    fun r hr l hl => hr.1 l (by simp) (by simpa [lanes_val'] using hl)
  · intro l it it' x _ hl e _ _
    rw [lanes_val'] at hl
    simp only [seeds.take_at_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨low, hlow⟩
    step as ⟨a, ha⟩
    step as ⟨z, back, hz, hback⟩
    step as ⟨a1, ha1, _⟩
    step as ⟨t, ht⟩
    have e0 : bit.val = 64 * i.val + s.val := by omega
    have lo : ∀ j < 64, a.val.testBit j = st l.val (64 * i.val + j) := fun j hj => by
      rw [ha, hlow, unbang, unbang]; exact h.2 _ hl _ (by omega) j hj
    have hx : l.val < x.val.length := by simpa using hl
    refine spec_bind (Pₘ := fun y => ∃ v : U64, y = x.set l v ∧ v.val &&& (2 ^ n.val - 1) = Masks.number (st l.val) bit.val n.val) ?_ ?_
    · split
      · rename_i d
        have d : 64 < s.val + n.val := ht ▸ (nums.1 _ _).1 d
        step as ⟨i4, hi4⟩
        step as ⟨i5, hi5⟩
        step as ⟨high, hhigh⟩
        step as ⟨b, hb'⟩
        step as ⟨k, hk⟩
        step as ⟨b2, hb2, _⟩
        step as ⟨u, hu⟩
        step as ⟨o, ho⟩
        step as ⟨y, hy⟩
        have vu : u = a1 := by rw [hu]; simp [hback]
        refine ⟨o, by rw [hy, hback, set_twice], ?_⟩
        rw [ho, UScalar.val_or, vu, ha1, e0]
        refine window _ (hi := b.val) (by omega) hn a.hBounds lo (fun _ j hj => ?_) fun j hj => ?_
        · rw [hb', hhigh, unbang, unbang, show i5.val = i.val + 1 by omega]; exact h.2 _ hl _ (by omega) j hj
        · rw [hb2, size64, shl_bit _ _ _ (by omega)]
          by_cases d : 64 ≤ s.val + j
          · rw [if_pos (by omega), if_pos d]; congr 1; omega
          · rw [if_neg d, if_neg (by omega)]
      · rename_i d
        have d : s.val + n.val ≤ 64 := ht ▸ Nat.le_of_not_lt fun c => d ((nums.1 _ _).2 c)
        refine (spec_ok _).2 ⟨a1, by rw [hback], ?_⟩
        rw [ha1, e0, ← Nat.or_zero (a.val >>> s.val)]
        exact window _ (hi := 0) (by omega) hn a.hBounds lo (fun _ => by omega) fun j hj => by simp
    · rintro _ ⟨v, rfl, hv⟩
      step as ⟨p, hp, _⟩
      have vp : p.val = 2 ^ n.val := by rw [hp, one_shl hn]
      have := Nat.one_le_two_pow (n := n.val)
      step as ⟨p1, hp1⟩
      step as ⟨u, hu⟩
      step as ⟨q, hq⟩
      step as ⟨y, hy⟩
      have vu : u = v := by rw [hu]; simp
      exact ⟨q, by rw [hq, UScalar.val_and, vu, hp1, vp, hv], by rw [hy, set_twice]⟩
  · intro it it' x e
    simp [seeds.take_at_loop.body, e]

theorem counted_spec (x : Lanes) {st : ℕ → Masks.Stream} {o : ℕ} (h : ∀ l < 4, (x.val[l]!).val = Masks.number (st l) o 32) :
    seeds.counted x ⦃ r => ∀ l < 4, ((r.val[l]!).val : ℤ) % 2 ^ 64 = ((Masks.ones (st l) o 32 : ℤ) - 17) % 2 ^ 64 ⦄ := by
  unfold seeds.counted seeds.counted_loop
  refine spec_mono (fill_loop _ (fun l v => (v.val : ℤ) % 2 ^ 64 = ((Masks.ones (st l) o 32 : ℤ) - 17) % 2 ^ 64) _ _ _ (by simp)
    (by simp [lanes_val']) ?_ ?_) fun r hr l hl => hr.1 l (by simp) (by simpa [lanes_val'] using hl)
  · intro l it it' y _ hl e _ _
    rw [lanes_val'] at hl
    simp only [seeds.counted_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨k, hk⟩
    step as ⟨k1, hk1⟩
    step as ⟨d, hd⟩
    step as ⟨z, hz⟩
    refine ⟨d, ?_, by rw [hz]⟩
    rw [ha, unbang, h _ hl, filter_ones _ _ _ _ (by norm_num)] at hk
    have v1 : k1.val = k.val := by rw [hk1]; simp
    have := ones_le (st l.val) o 32
    rw [hd, core.num.U64.wrapping_sub_val_eq, Scalar.size_eq, v1, hk]
    show (((_ + (2 ^ 64 - 17)) % 2 ^ 64 : ℕ) : ℤ) % 2 ^ 64 = _
    omega
  · intro it it' y e
    simp [seeds.counted_loop.body, e]

theorem limb_spec (s a b : Lanes) (w : U32) (one : U64) (hw : w.val < 64) {v : ℕ → ℤ}
    (h : ∀ l < 4, ((s.val[l]!).val : ℤ) % 2 ^ 64 = v l % 2 ^ 64) : seeds.limb s w a b one ⦃ r => ∀ l < 4,
      ((r.val[l]!).val : ℤ) % 2 ^ 64 = (2 ^ w.val * v l + (a.val[l]!).val + (b.val[l]!).val + one.val) % 2 ^ 64 ⦄ := by
  unfold seeds.limb seeds.limb_loop
  refine spec_mono (fill_loop _ (fun l x => (x.val : ℤ) % 2 ^ 64 = (2 ^ w.val * v l + (a.val[l]!).val + (b.val[l]!).val + one.val) % 2 ^ 64)
    _ _ _ (by simp) (by simp [lanes_val']) ?_ ?_) fun r hr l hl => hr.1 l (by simp) (by simpa [lanes_val'] using hl)
  · intro l it it' y _ hl e _ _
    rw [lanes_val'] at hl
    simp only [seeds.limb_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨x1, hx1, _⟩
    step as ⟨p, hp⟩
    step as ⟨x2, hx2⟩
    step as ⟨q, hq⟩
    step as ⟨x3, hx3⟩
    step as ⟨x4, hx4⟩
    step as ⟨z, hz⟩
    refine ⟨x4, ?_, by rw [hz]⟩
    have h1 : (x1.val : ℤ) % 2 ^ 64 = 2 ^ w.val * v l.val % 2 ^ 64 := by
      rw [hx1, size64, Nat.shiftLeft_eq, hx, unbang]
      push_cast
      rw [Int.emod_emod_of_dvd _ (dvd_refl _), mul_comm]
      exact Int.ModEq.mul_left _ (h _ hl)
    rw [← unbang _ _ (by simpa using hl), ← unbang _ _ (by simpa using hl), ← hp, ← hq, hx4, hx3, hx2]
    simp only [core.num.U64.wrapping_add_val_eq, Scalar.size_eq]
    show ((((x1.val + p.val) % 2 ^ 64 + q.val) % 2 ^ 64 + one.val) % 2 ^ 64 : ℕ) % (2 : ℤ) ^ 64 = _
    generalize 2 ^ w.val * v l.val = y at h1 ⊢
    omega
  · intro it it' y e
    simp [seeds.limb_loop.body, e]

/-- A limb of step 2^w with two parts of w bits. -/
theorem sw_limb {x : U64} {w k a b c : ℕ} (hw : w ≤ 58) (hk : k ≤ 32) (ha : a < 2 ^ w) (hb : b < 2 ^ w) (hc : c ≤ 1)
    (h : (x.val : ℤ) % 2 ^ 64 = (2 ^ w * ((k : ℤ) - 17) + a + b + c) % 2 ^ 64) : sw x = 2 ^ w * ((k : ℤ) - 17) + a + b + c := by
  refine sw_of h ?_
  have p : (2 : ℤ) ^ w ≤ 2 ^ 58 := pow_le_pow_right₀ (by norm_num) hw
  have ha : (a : ℤ) < 2 ^ w := by exact_mod_cast ha
  have hb : (b : ℤ) < 2 ^ w := by exact_mod_cast hb
  have q : (0 : ℤ) < 2 ^ w := by positivity
  have hk : (k : ℤ) ≤ 32 := by exact_mod_cast hk
  have k0 : (0 : ℤ) ≤ k := by positivity
  have l1 : 2 ^ w * ((k : ℤ) - 17) ≤ 2 ^ w * 15 := mul_le_mul_of_nonneg_left (by omega) q.le
  have l2 : 2 ^ w * (-17 : ℤ) ≤ 2 ^ w * ((k : ℤ) - 17) := mul_le_mul_of_nonneg_left (by omega) q.le
  rw [abs_lt]; constructor <;> omega

theorem step_bits : params.STEP_BITS.val = 43 := by simp [params.STEP_BITS]
@[step] theorem even_step_spec : seeds.EVEN_STEP ⦃ r => r.val = 52 ⦄ := by
  unfold seeds.EVEN_STEP
  have := step_bits
  step as ⟨i, hi⟩
  have : i.val = 9 := by rw [hi]; simp [seeds.EVEN]
  step*

theorem even_spec (block : Std.Array Lanes 17#usize) {st} (h : Bits block.val st 17) (A B C : Usize) (e : ℕ) (he : e < 8)
    (hA : A.val = 136 * e) (hB : B.val = A.val + 32) (hC : C.val = B.val + 52) :
    seeds.even A B C block ⦃ r => ∀ l < 4, sw r.val[l]! = Masks.read 52 (st l) (136 * e) ⦄ := by
  unfold seeds.even
  step as ⟨i, hi⟩
  have vi : i.val = 32 := by rw [hi]; simp [seeds.COUNTED]
  step as ⟨i1, hi1⟩
  step
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have v3 : i3.val = 52 := by rw [hi3]; simp [hi2]
  step as ⟨i4, hi4⟩
  step
  step as ⟨b, hb⟩
  step
  step with take_at_spec block h A 32#u32 (by simp) (by simp) (by simp; omega) as ⟨a, ha⟩
  step with counted_spec a (st := st) (o := A.val) ha as ⟨s, hs⟩
  step with take_at_spec block h B 52#u32 (by simp) (by simp) (by simp; omega) as ⟨a1, h1⟩
  step with take_at_spec block h C 52#u32 (by simp) (by simp) (by simp; omega) as ⟨a2, h2⟩
  step as ⟨w, hw⟩
  refine spec_mono (limb_spec s a1 a2 w 1#u64 (by omega) hs) fun r hr l hl => ?_
  have := hr l hl
  rw [hw, h1 l hl, h2 l hl] at this
  rw [sw_limb (c := 1) (by norm_num) (ones_le _ _ _) (num_lt _ _ _) (num_lt _ _ _) le_rfl this, Masks.read, hC, hB, hA]
  rfl

end Sd
end Refine.Pingo
