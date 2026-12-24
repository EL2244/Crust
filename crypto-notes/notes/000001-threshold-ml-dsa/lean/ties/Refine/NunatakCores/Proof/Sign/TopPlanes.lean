import Refine.NunatakCores.Proof.Sign.Base
/-! # The planes of the top -/
noncomputable section
namespace Refine.NunatakCores.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Fips204
open Refine.SeedEngine.Batch (listed)
open Common (Bytes)
open Refine.Mldsa (read rq Gives AllRed vq)

/-- y is an element of E. -/
def Of (m : ℕ) (y : K) : Prop := ∃ a < 2 ^ m, inE m a = y
theorem Of.add {m x y} (hx : Of m x) (hy : Of m y) : Of m (x + y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a ^^^ b, Nat.xor_lt_two_pow ha hb, digits_xor _ a b⟩
theorem pr_of {m a} (h : Degree m) (ha : a < 2 ^ m) : pr m (inE m a) = a.testBit 0 := by rw [pr, coords_inE h ha]
theorem pr_add {m x y} (h : Degree m) (hx : Of m x) (hy : Of m y) : pr m (x + y) = (pr m x ^^ pr m y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  rw [show inE m a + inE m b = inE m (a ^^^ b) from (digits_xor _ a b).symm, pr_of h (Nat.xor_lt_two_pow ha hb), pr_of h ha, pr_of h hb,
    Nat.testBit_xor]
theorem of_zero (m : ℕ) : Of m 0 := ⟨0, Nat.two_pow_pos m, digits_zero _⟩
theorem pr_zero {m} (h : Degree m) : pr m 0 = false := by
  have := pr_of h (Nat.two_pow_pos m)
  rwa [show inE m 0 = 0 from digits_zero _, Nat.zero_testBit] at this

/-- Bit p of plane c of the digit that holds lane p. -/
def wbit (a : items.Attempt) (c p : ℕ) : Bool := bit (a.w.val[p / 1536]!).val (64 * (c * 24) + p % 1536)

theorem plane_spec {m : ℕ} (hm : m ≤ 8) (words mask : Slice U64) (a : items.Attempt) (w c d : Usize) (hw : w.val = 24) (hc : c.val < m)
    (hd : d.val < 4) (h1 : words.val.length = 96) (h2 : mask.val.length = 24)
    (ha : a.w.val.length = 4 ∧ ∀ v ∈ a.w.val, v.val.length = m * 24) :
    sign.add_planes_loop0_loop0_loop0 ⟨0#usize, w⟩ words a mask w c d ⦃ r a' => a' = a ∧ r.val.length = 96 ∧
      ∀ p, bit r.val p = if p / 1536 = d.val then (bit words.val p ^^ (wbit a c.val p && bit mask.val (p % 1536))) else bit words.val p ⦄ := by
  unfold sign.add_planes_loop0_loop0_loop0
  have hd' : d.val < a.w.val.length := by omega
  have hv := ha.2 _ (List.getElem_mem hd')
  refine index_loop _ (fun k (r : Slice U64) => r.val.length = 96 ∧ ∀ p, bit r.val p = if p / 1536 = d.val ∧ p % 1536 < 64 * k then
    (bit words.val p ^^ (wbit a c.val p && bit mask.val (p % 1536))) else bit words.val p) _ _ _ words (by simp) ⟨h1, by simp⟩ ?_ ?_
  · rintro i it it' s hi e ⟨l, q⟩
    simp only [sign.add_planes_loop0_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨v, ev⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have : i2.val < v.val.length := by rw [ev, hv, e2, e1, hw]; omega
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    have b7 : i7.val = d.val * 24 + i.val := by rw [e7, e6, hw]
    have : i7.val < s.val.length := by omega
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨s', hs⟩
    refine ⟨_, rfl, by simp [hs, l], fun p => ?_⟩
    rw [hs, Slice.set_val_eq, Copy.bit_set _ _ _ (by omega)]
    split
    · rename_i c1
      have old := q p
      rw [if_neg (by omega)] at old
      rw [if_pos (by omega), e9, UScalar.val_xor, Nat.testBit_xor, e5, UScalar.val_and, Nat.testBit_and, e8, e3, e4,
        Copy.bit_at _ _ _ _ (by omega), Copy.bit_at _ _ _ _ (by omega), Copy.bit_at _ _ _ _ (by omega),
        show 64 * i7.val + p % 64 = p by omega, old, wbit, show p / 1536 = d.val by omega, getElem!_pos a.w.val _ hd', ← ev,
        show 64 * i2.val + p % 64 = 64 * (c.val * 24) + p % 1536 by rw [e2, e1, hw]; omega, show 64 * i.val + p % 64 = p % 1536 by omega]
    · rw [q p]
      exact if_congr (by omega) rfl rfl
  · rintro it it' s e ⟨l, q⟩
    simp only [sign.add_planes_loop0_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, l, fun p => ?_⟩
    rw [q p]
    exact if_congr (by omega) rfl rfl

theorem digits_spec {m : ℕ} (hm : m ≤ 8) (words mask : Slice U64) (a : items.Attempt) (w c n : Usize) (hw : w.val = 24) (hc : c.val < m)
    (hn : n.val ≤ 4) (h1 : words.val.length = 96) (h2 : mask.val.length = 24)
    (ha : a.w.val.length = 4 ∧ ∀ v ∈ a.w.val, v.val.length = m * 24) :
    sign.add_planes_loop0_loop0 ⟨0#usize, n⟩ words a mask w c ⦃ r a' => a' = a ∧ r.val.length = 96 ∧
      ∀ p, bit r.val p = if p / 1536 < n.val then (bit words.val p ^^ (wbit a c.val p && bit mask.val (p % 1536))) else bit words.val p ⦄ := by
  unfold sign.add_planes_loop0_loop0
  refine index_loop _ (fun k (s : Slice U64 × items.Attempt) => s.2 = a ∧ s.1.val.length = 96 ∧ ∀ p, bit s.1.val p = if p / 1536 < k then
    (bit words.val p ^^ (wbit a c.val p && bit mask.val (p % 1536))) else bit words.val p) _ _ _ (words, a) (by simp) ⟨rfl, h1, by simp⟩ ?_ ?_
  · rintro d it it' ⟨s, _⟩ hd e ⟨rfl, l, q⟩
    simp only [sign.add_planes_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (plane_spec hm s mask _ w c d hw hc (by omega) l h2 ha) ?_
    rintro ⟨r, _⟩ ⟨rfl, g1, g2⟩
    refine (spec_ok _).2 ⟨_, rfl, rfl, g1, fun p => ?_⟩
    have old := q p
    dsimp only at old g2 ⊢
    rw [g2 p, old]
    by_cases c1 : p / 1536 = d.val
    · rw [if_pos c1, if_neg (by omega), if_pos (by omega)]
    · rw [if_neg c1]
      exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨s, _⟩ e ⟨rfl, l, q⟩
    simp only [sign.add_planes_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, l, q⟩

theorem core_val2 : profile.CORE.val = 1536 := by unfold profile.CORE; rfl

theorem add_planes_spec {m : ℕ} {x : K} (words mask : Slice U64) (a : items.Attempt) (e : small.Small) (col : U8) (he : IsSmall e m)
    (hx : IsE m col x) (h1 : words.val.length = 96) (h2 : mask.val.length = 24)
    (ha : a.w.val.length = 4 ∧ ∀ v ∈ a.w.val, v.val.length = m * 24) :
    sign.add_planes words a mask e col ⦃ r => r.val.length = 96 ∧ ∀ p < 6144, bit r.val p =
      (bit words.val p ^^ (bit mask.val (p % 1536) && pr m (x * lane m 24 (a.w.val[p / 1536]!).val (p % 1536)))) ⦄ := by
  unfold sign.add_planes sign.add_planes_loop0
  have hm : m ≤ 8 := he.1.bounds.2.1
  have := core_val2
  step as ⟨w, hw⟩
  have hw : w.val = 24 := by omega
  refine index_loop _ (fun k (s : Slice U64 × items.Attempt × U8) => s.2.1 = a ∧ IsE m s.2.2 (zeta m ^ k * x) ∧ s.1.val.length = 96 ∧
    ∀ p < 6144, Of m (x * ∑ c ∈ Finset.range k, ((wbit a c p).toNat : K) * zeta m ^ c) ∧ bit s.1.val p =
      (bit words.val p ^^ (bit mask.val (p % 1536) && pr m (x * ∑ c ∈ Finset.range k, ((wbit a c p).toNat : K) * zeta m ^ c))))
    _ _ _ (words, a, col) (by simp) ⟨rfl, by show IsE m col (zeta m ^ 0 * x); rwa [pow_zero, one_mul], h1,
      fun p _ => by simp [of_zero, pr_zero he.1]⟩ ?_ ?_
  · rintro c it it' ⟨s, _, y⟩ hc n ⟨rfl, hy, l, q⟩
    dsimp only at hy l q
    simp only [sign.add_planes_loop0.body, n, bind_tc_ok]
    step as ⟨b, hb⟩
    have hbit : b = 1#u8 ↔ y.val.testBit 0 = true := by
      rw [UScalar.eq_equiv, hb, UScalar.val_and, Nat.testBit, Nat.and_comm]; simp
    have hpr : pr m (zeta m ^ c.val * x) = y.val.testBit 0 := by rw [← hy.2, pr_of he.1 hy.1]
    have hk : ∃ k : Usize, (if b = 1#u8 then ok 4#usize else ok 0#usize : Result Usize) = ok k ∧
        k.val = if y.val.testBit 0 then 4 else 0 := by
      by_cases c1 : b = 1#u8
      · exact ⟨4#usize, if_pos c1, by rw [if_pos (hbit.1 c1)]; rfl⟩
      · exact ⟨0#usize, if_neg c1, by rw [if_neg (mt hbit.2 c1)]; rfl⟩
    obtain ⟨k, ek, hk⟩ := hk
    rw [ek, bind_tc_ok]
    refine spec_bind (digits_spec hm s mask _ w c k hw (he.2.1 ▸ hc) (by rw [hk]; split <;> omega) l h2 ha) ?_
    rintro ⟨r, _⟩ ⟨rfl, g1, g2⟩
    refine spec_bind (double_spec e y he hy) fun y' g3 => ?_
    rw [← mul_assoc, ← pow_succ'] at g3
    refine (spec_ok _).2 ⟨_, rfl, rfl, g3, g1, fun p hp => ?_⟩
    obtain ⟨q1, q2⟩ := q p hp
    dsimp only at g2 ⊢
    rw [g2 p, q2, hk, Finset.sum_range_succ, mul_add]
    cases hb' : wbit _ c.val p
    · simp [q1]
    · have o : Of m (zeta m ^ c.val * x) := ⟨_, hy.1, hy.2⟩
      rw [Bool.toNat_true, Nat.cast_one, one_mul, mul_comm x (zeta m ^ c.val), pr_add he.1 q1 o, hpr]
      refine ⟨q1.add o, ?_⟩
      have : p / 1536 < 4 := by omega
      cases y.val.testBit 0 <;> cases bit mask.val (p % 1536) <;> simp [this]
  · rintro it it' ⟨s, _, y⟩ n ⟨rfl, -, l, q⟩
    simp only [sign.add_planes_loop0.body, n, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, l, fun p hp => ?_⟩
    rw [(q p hp).2, he.2.1]; rfl

theorem xor_spec (words : alloc.vec.Vec U64) (pad : Array U8 768#usize) (n : Usize) (hn : n.val = 768) (h1 : words.val.length = 96) :
    sign.Step.top_loop1_loop0 ⟨0#usize, n⟩ words pad ⦃ r => r.val.length = 96 ∧ wide r.val = wide words.val ^^^ number (bytes pad.val) ⦄ := by
  unfold sign.Step.top_loop1_loop0
  have hl : pad.val.length = 768 := pad.property
  refine index_loop _ (fun k (v : alloc.vec.Vec U64) => v.val.length = 96 ∧
    ∀ p, bit v.val p = (bit words.val p ^^ (decide (p < 8 * k) && (number (bytes pad.val)).testBit p))) _ _ _ _ (by simp) ⟨h1, by simp⟩ ?_ ?_
  · rintro i it it' v hi e ⟨l, h2⟩
    simp only [sign.Step.top_loop1_loop0.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    step as ⟨y1, hy1⟩
    step as ⟨r, hr⟩
    step as ⟨sh, hsh⟩
    step as ⟨y2, hy2⟩
    step as ⟨j, hj⟩
    step as ⟨x, back, hx, hb⟩
    step as ⟨x1, hx1⟩
    refine ⟨_, rfl, by simp [hb, l], fun p => ?_⟩
    have e1 : y1.val = y.val := by rw [hy1]; simp
    rw [hb, alloc.vec.Vec.set_val_eq, Copy.bit_set _ _ _ (by omega)]
    split
    · rename_i c
      have old := h2 p
      rw [bit_eq v.val, c, getElem!_pos _ _ (by omega), ← hx] at old
      rw [hx1, UScalar.val_xor, Nat.testBit_xor, old, hy2, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], Nat.testBit_mod_two_pow,
        Nat.testBit_shiftLeft, e1, hy, Take.byte_digit, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
      by_cases c1 : p < 8 * i.val
      · simp [c1, show p < 8 * (i.val + 1) by omega, show ¬ p % 64 ≥ sh.val by omega]
      · by_cases c2 : p < 8 * (i.val + 1)
        · simp [c1, c2, show p % 64 ≥ sh.val by omega, show p % 64 - sh.val < 8 by omega, show p % 64 < 64 by omega,
            show p % 64 - sh.val + 8 * i.val = p by omega]
        · simp [c1, c2, show ¬ p % 64 - sh.val < 8 by omega]
    · rw [h2]; congr 2; simp; omega
  · rintro it it' v e ⟨l, h2⟩
    simp only [sign.Step.top_loop1_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨v, rfl, l, Nat.eq_of_testBit_eq fun p => ?_⟩
    rw [Nat.testBit_xor]
    show bit _ p = (bit _ p ^^ _)
    rw [h2 p]
    by_cases c : p < 8 * n.val
    · simp [c]
    · have lt := number_lt (bytes pad.val)
      rw [bytes_length, hl, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul] at lt
      rw [Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      simp

end Refine.NunatakCores.Proof.Sign
