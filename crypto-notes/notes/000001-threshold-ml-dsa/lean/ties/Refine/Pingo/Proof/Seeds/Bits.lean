import Refine.Pingo.Proof.Seeds.Cut
/-! # Pieces from bits -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
namespace Sd
open Finset

theorem Bits.of_words {w : List Lanes} {f : ℕ → Flow} {i : ℕ} (h : WordsOf w f i) :
    Bits w (fun l b => bitsOf (f l) (64 * i + b)) w.length := ⟨le_rfl, fun l hl n hn b hb => by
  rw [h l hl n hn, ← num_bytes, num_testBit, decide_eq_true (show b < 8 * 8 from hb), Bool.true_and]
  congr 1; ring⟩
/-- 255 bits from a whole byte on are the element that the model reads from 32 bytes. -/
theorem number_drawF (f : Flow) (i : ℕ) : ((Masks.number (bitsOf f) (8 * i) 255 : ℕ) : F) = drawF f i := by
  have e : List.ofFn (fix 32 (read f i 32)) = read f i 32 := ofFn_fix _ _ (by simp [Mldsa.read])
  have h := num_add (bitsOf f) (8 * i) 255 1
  rw [drawF, Folding.fe, ← number_sum, e, ← num_bytes, show 8 * 32 = 255 + 1 from rfl, h, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (num_lt _ _ _)]
theorem take_spec (_ : Words64) (w : Slice Lanes) {st c} (h : Bits w.val st c) (bit : Usize) (n : U32) (h0 : 0 < n.val) (hn : n.val < 64)
    (hb : bit.val + n.val ≤ 64 * c) (hc : c < w.length) :
    seeds.take w bit n ⦃ r => ∀ l < 4, (r.val[l]!).val = Masks.number (st l) bit.val n.val ⦄ := take_run w h bit n h0 hn hb hc
theorem cut_even_spec (_ : Words64) (s : seeds.Sums) (block : Std.Array Lanes 17#usize) {st} (h : Bits block.val st 17) (a : Usize)
    (ha : a.val + 8 ≤ s.limbs.length) : seeds.Sums.cut_even s block a ⦃ r => r.weighed = s.weighed ∧ r.plain = s.plain ∧
      r.limbs.length = s.limbs.length ∧ (∀ i < a.val, r.limbs.val[i]! = s.limbs.val[i]!) ∧
      ∀ l < 4, ∀ e < 8, limbs r.limbs.val l (a.val + e) = Masks.read 52 (st l) (136 * e) ⦄ := cut_even_run s block h a ha

theorem sw_num {x : U64} {st : Masks.Stream} {o : ℕ} (h : x.val = Masks.number st o 51) : sw x = Masks.number st o 51 := by
  have := num_lt st o 51
  exact sw_of (by rw [h]) (by rw [abs_lt]; constructor <;> omega)
theorem five_num {L : ℕ → ℤ} {st : Masks.Stream} {o a : ℕ} (h : ∀ c < 5, L (a + c) = Masks.number (fun b => st (o + b)) (51 * c) 51) :
    five L a = Masks.number st o 255 := by
  have e (c : ℕ) : Masks.number (fun b => st (o + b)) (51 * c) 51 = Masks.number st (o + 51 * c) 51 :=
    num_congr _ fun b _ => by rw [Nat.add_assoc]
  rw [five, sum_congr rfl fun c hc => by rw [h c (mem_range.1 hc), e], show 255 = 51 + (51 + (51 + (51 + 51))) from rfl]
  simp only [num_add, sum_range_succ, range_zero, sum_empty]
  push_cast; ring_nf

theorem cut_fields (hw : Words64) (w : Slice Lanes) {st c} (h : Bits w.val st c) (a bit n : Usize) (hn : n.val < 2 ^ 16)
    (hb : bit.val < 2 ^ 40) (hs : (bit.val + 63) / 64 + 4 * n.val ≤ c) (v : Slice Lanes) (ha : a.val + 5 * n.val ≤ v.length) :
    seeds.Sums.cut_loop1 ⟨0#usize, n⟩ w a v bit ⦃ v' => v'.val.length = v.val.length ∧ (∀ i < a.val, v'.val[i]! = v.val[i]!) ∧
      ∀ l < 4, ∀ i < n.val, five (limbs v'.val l) (a.val + 5 * i) = Masks.number (st l) (64 * ((bit.val + 63) / 64 + 4 * i)) 255 ⦄ := by
  unfold seeds.Sums.cut_loop1
  have mx := hw.max
  have hv := v.property
  have ha : a.val + 5 * n.val ≤ v.val.length := ha
  have hc := h.1
  refine index_loop _ (fun k (y : Slice Lanes) => y.val.length = v.val.length ∧ (∀ i < a.val, y.val[i]! = v.val[i]!) ∧
      ∀ l < 4, ∀ i < k, five (limbs y.val l) (a.val + 5 * i) = Masks.number (st l) (64 * ((bit.val + 63) / 64 + 4 * i)) 255)
    _ _ _ _ (by simp) ⟨rfl, fun _ _ => rfl, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro e it it' y he en ⟨yl, y0, y1⟩
    simp only [seeds.Sums.cut_loop1.body, en, bind_tc_ok]
    have c5 : seeds.LIMBS.val = 5 := by simp [seeds.LIMBS]
    step as ⟨s, back0, hs0, hb0⟩
    step as ⟨i1, hi1⟩
    have v1 : i1.val = (bit.val + 63) / 64 := by rw [hi1]; simp
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have lw : i3.val + 4 ≤ w.length := by show _ ≤ w.val.length; omega
    step as ⟨s1, e1, l1⟩
    step as ⟨s2, e2, l2⟩
    have ls : s.length = s2.length := by rw [l2]; show s.val.length = _; rw [hs0]; simp
    step as ⟨s3, e3⟩
    step as ⟨i4, hi4⟩
    rw [c5] at hi4
    step as ⟨i5, hi5⟩
    have ly : y.length = y.val.length := rfl
    step as ⟨s4, back1, e4, l4, hb1⟩
    have l45 : seeds.LIMBS.val ≤ s4.length := by omega
    step as ⟨u, back2, e5, l5, hb2⟩
    have l3 : s3.val.length = 4 := by rw [e3]; exact l2
    have pv : (back0 s3).val = s3.val := by rw [hb0]; simp only [Array.from_slice]; rw [dif_pos (show s3.val.length = (4#usize).val from l3)]; simp
    have hp : Bits (back0 s3).val (fun l b => st l (64 * i3.val + b)) 4 := ⟨by rw [pv, l3], fun l hl j hj b hb => by
      have : (back0 s3).val[j]! = w.val[i3.val + j]! := by
        rw [pv, e3, e2, e1]; simp_lists
      rw [this, h.2 l hl _ (by omega) b hb]; congr 1; ring⟩
    have lu : u.length = 5 := by rw [l5]; exact c5
    step with take_at_spec (back0 s3) hp 0#usize 51#u32 (by simp) (by simp) (by simp) as ⟨x0, g0⟩
    step as ⟨u0, f0⟩
    have m0 : u0.length = 5 := by rw [f0]; simpa using lu
    step with take_at_spec (back0 s3) hp 51#usize 51#u32 (by simp) (by simp) (by simp) as ⟨x1, g1⟩
    step as ⟨u1, f1⟩
    have m1 : u1.length = 5 := by rw [f1]; simpa using m0
    step with take_at_spec (back0 s3) hp 102#usize 51#u32 (by simp) (by simp) (by simp) as ⟨x2, g2⟩
    step as ⟨u2, f2⟩
    have m2 : u2.length = 5 := by rw [f2]; simpa using m1
    step with take_at_spec (back0 s3) hp 153#usize 51#u32 (by simp) (by simp) (by simp) as ⟨x3, g3⟩
    step as ⟨u3, f3⟩
    have m3 : u3.length = 5 := by rw [f3]; simpa using m2
    step with take_at_spec (back0 s3) hp 204#usize 51#u32 (by simp) (by simp) (by simp) as ⟨x4, g4⟩
    step as ⟨u4, f4⟩
    have eu : u4.val = [x0, x1, x2, x3, x4] := by
      have hl : u.val.length = 5 := lu
      rw [f4, f3, f2, f1, f0]
      simp only [Slice.set_val_eq]
      generalize u.val = z at hl
      match z, hl with
      | [_, _, _, _, _], _ => rfl
    have l4 : s4.val.length = y.val.length - i5.val := l4
    have lb : (back2 u4).val.length = s4.val.length := by rw [hb2]; simp
    have g (j : ℕ) (hj : j < i5.val + 5) : (back1 (back2 u4)).val[j]! = if i5.val ≤ j then [x0, x1, x2, x3, x4][j - i5.val]! else y.val[j]! := by
      rw [hb1, slice_get _ _ _ _ (by omega)]
      by_cases d : i5.val ≤ j
      · rw [if_pos (by omega), if_pos d, hb2, eu, slice_get _ _ _ _ (by simp; omega), if_pos (by simp; omega), Nat.sub_zero]
      · rw [if_neg (by omega), if_neg d]
    refine ⟨_, rfl, by rw [hb1]; simpa using yl, fun j hj => by rw [g _ (by omega), if_neg (by omega), y0 j hj], fun l hl j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with d | rfl
    · rw [← y1 l hl j d]
      refine sum_congr rfl fun k hk => ?_
      have := mem_range.1 hk
      rw [limbs, limbs, g _ (by omega), if_neg (by omega)]
    · rw [show (bit.val + 63) / 64 + 4 * e.val = i3.val by omega, show a.val + 5 * e.val = i5.val by omega]
      refine five_num fun k hk => ?_
      rw [limbs, g _ (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
      interval_cases k
      exacts [sw_num (g0 l hl), sw_num (g1 l hl), sw_num (g2 l hl), sw_num (g3 l hl), sw_num (g4 l hl)]
  · intro it it' y en hI
    simp only [seeds.Sums.cut_loop1.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩

theorem cut_spec (hw : Words64) (s : seeds.Sums) (w : Slice Lanes) {st c} (h : Bits w.val st c) (hc : c < w.length) (m : Slice U8) (n a : Usize)
    (hm : ∀ k ∈ m.val, k.val ≤ 63) (hl : m.length < 2 ^ 16) (hn : n.val < 2 ^ 16) (hs : span (nats m.val) n.val ≤ c)
    (ha : a.val + slot (nats m.val) m.length + 5 * n.val ≤ s.limbs.length) : seeds.Sums.cut s w m n a ⦃ r =>
      r.weighed = s.weighed ∧ r.plain = s.plain ∧ r.limbs.length = s.limbs.length ∧ (∀ i < a.val, r.limbs.val[i]! = s.limbs.val[i]!) ∧
      ∀ l < 4, Cuts (fun i => limbs r.limbs.val l (a.val + i)) (st l) (nats m.val) n.val ⦄ := by
  unfold seeds.Sums.cut
  have ln : (nats m.val).length = m.length := by simp
  have q3 := place_le (nats m.val) (by simpa [nats] using hm) m.length ln.ge
  rw [span, ln] at hs
  have ha : a.val + slot (nats m.val) m.length + 5 * n.val ≤ s.limbs.val.length := ha
  have e : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFullSlice Lanes) s.limbs () ⦃ v back =>
      v.val = s.limbs.val ∧ ∀ y, (back y).val = y.val ⦄ := by
    rw [show alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFullSlice Lanes) s.limbs () =
      ok (s.limbs.slice, fun o => (⟨o⟩ : alloc.vec.Vec Lanes)) by
        simp only [alloc.vec.Vec.index_mut, core.slice.index.SliceIndexRangeFullSlice.index_mut, bind_tc_ok]; rfl, spec_ok]
    exact ⟨rfl, fun _ => rfl⟩
  dsimp only
  step with e as ⟨v, back, hv, hb⟩
  have lv : v.length = s.limbs.val.length := congrArg List.length hv
  step with cut_ints hw w h hc m a hm hl (by omega) v (by omega) as ⟨a1, v1, b, h1, h2, h3⟩
  have l1 : v1.length = v.length := h3.1
  step with cut_fields hw w h a1 b n hn (by omega) (by omega) v1 (by omega) as ⟨v2, g1, g2, g3⟩
  refine ⟨by show (back v2).val.length = _; rw [hb, g1, h3.1, hv], fun i hi => by rw [hb, g2 i (by omega), h3.2.1 i hi, hv],
    fun l hl => ⟨fun k hk => ?_, fun i hi => ?_⟩⟩
  · rw [← h3.2.2 l hl k (ln ▸ hk)]
    refine intAt_congr hk fun j hj => ?_
    have := slot_mono (nats m.val) (show k + 1 ≤ m.length by omega) ln.ge
    simp only [limbs]; rw [hb, g2 _ (by omega)]
  · rw [span, ln, ← h2, ← g3 l hl i hi, elAt, ln, hb, h1]
    exact sum_congr rfl fun k _ => by simp only [Nat.add_assoc]

end Sd
end Refine.Pingo
