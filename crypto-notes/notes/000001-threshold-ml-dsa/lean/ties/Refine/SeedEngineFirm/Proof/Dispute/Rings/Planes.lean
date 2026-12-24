import Refine.SeedEngineFirm.Proof.Dispute.Rings.Bits
import Refine.SeedEngine.Proof.Draw.Order
import Refine.SeedEngine.Proof.Dot.Entry
import Refine.SeedEngine.Proof.Terms.Products
import Refine.SeedEngine.Proof.Lam.Base
/-! # Sums over the lanes of planes of bits -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
namespace Two
theorem low64 (x : U64) (h : x.val ≠ 0) : core.num.U64.trailing_zeros x ⦃ u => u.val < 64 ∧ x.val.testBit u.val ∧
    ∀ v < u.val, x.val.testBit v = false ⦄ := by
  have hx : x.val < 2 ^ 64 := x.hBounds
  have hlt : (List.range 64).findIdx x.val.testBit < (List.range 64).length := by
    refine List.findIdx_lt_length_of_exists ?_
    obtain ⟨v, hv⟩ := Nat.exists_testBit_of_ne_zero h
    refine ⟨v, List.mem_range.2 (by_contra fun c => ?_), hv⟩
    rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hv
    exact absurd hv (by simp)
  refine spec_mono (core.num.U64.trailing_zeros_spec x) fun u e => ?_
  rw [e]
  exact ⟨by simpa using hlt, by simpa using List.findIdx_getElem (w := hlt), fun v hv => by simpa using List.not_of_lt_findIdx hv⟩
/-- The factors from place a on at the bits of n. -/
def atBits (f : List k.K) (a n : ℕ) : K := ∑ i ∈ range 64, (elsK f).getD (a + i) 0 * bitK (n.testBit i)
theorem atBits_clear (f : List k.K) (a : ℕ) {n u : ℕ} (u1 : u < 64) (u2 : n.testBit u) (u3 : ∀ v < u, n.testBit v = false) :
    atBits f a n = (elsK f).getD (a + u) 0 + atBits f a (n &&& (n - 1)) := by
  rw [atBits, atBits, ← add_sum_erase _ _ (mem_range.2 u1), ← add_sum_erase _ _ (mem_range.2 u1), Draw.clear_low u2 u3, u2]
  simp only [bitK, ne_eq, not_true, decide_false, Bool.and_false, Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one, mul_zero,
    mul_one, zero_add]
  exact congrArg _ (sum_congr rfl fun i hi => by rw [Draw.clear_low u2 u3, decide_eq_true (ne_of_mem_erase hi), Bool.and_true])
theorem chosen_word (f : Slice k.K) (sum : k.K) (a : Usize) (bits : U64) (h : ∀ i, bits.val.testBit i → a.val + i < f.val.length) :
    field.chosen_loop0_loop0 f sum a bits ⦃ r => elK r = elK sum + atBits f.val a.val bits.val ⦄ := by
  unfold field.chosen_loop0_loop0
  refine loop.spec_decr_nat (fun x => x.2.val) (fun x => (∀ i, x.2.val.testBit i → a.val + i < f.val.length) ∧
    elK x.1 + atBits f.val a.val x.2.val = elK sum + atBits f.val a.val bits.val) _ _ _ ?_ ⟨h, by dsimp only⟩
  rintro ⟨s, x⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  unfold field.chosen_loop0_loop0.body
  dsimp only
  split
  · next c =>
    have c : x.val ≠ 0 := fun e => by simp [UScalar.eq_equiv, e] at c
    refine spec_bind (low64 x c) fun u ⟨u1, u2, u3⟩ => ?_
    have := h1 _ u2
    have := f.property
    have e1 : (UScalar.cast .Usize u).val = u.val := by simp
    simp only [lift, bind_tc_ok]
    refine spec_bind (Usize.add_spec (by omega)) fun i2 e2 => spec_bind (Slice.index_usize_spec f i2 (by simp; omega)) fun y ey => ?_
    refine spec_bind (plusK_spec s y) fun s' es => spec_bind (U64.sub_spec (by simp; omega)) fun i3 e3 => (spec_ok _).2 ?_
    have e3 : (x &&& i3).val = x.val &&& (x.val - 1) := by rw [UScalar.val_and, e3.1]; rfl
    have ey : (elsK f.val).getD (a.val + u.val) 0 = elK y := by
      rw [ey, Gaps.elsK_getD _ (by omega), getElem!_pos f.val _ (by omega)]; simp only [e2, e1]
    dsimp only
    rw [e3]
    refine ⟨⟨fun i hi => h1 i ?_, ?_⟩, lt_of_le_of_lt Nat.and_le_right (by omega)⟩
    · rw [Draw.clear_low u2 u3, Bool.and_eq_true] at hi; exact hi.1
    · rw [← h2, es, atBits_clear _ _ u1 u2 u3, ey, add_assoc]
  · next c =>
    have c : x.val = 0 := by simpa [UScalar.eq_equiv] using c
    refine (spec_ok _).2 ?_
    dsimp only
    rw [← h2, c]; simp [atBits, bitK]
theorem chosen_spec (W : Words64) (p : Slice U64) (first : Usize) (f : Slice k.K) (h : first.val + f.val.length ≤ 64 * p.val.length)
    (hp : first.val + f.val.length < 2 ^ 60) :
    field.chosen p first f ⦃ r => elK r = ∑ i ∈ range f.val.length, (elsK f.val).getD i 0 * bitK (bit p.val (first.val + i)) ⦄ := by
  have M := umax W
  unfold field.chosen field.chosen_loop0
  refine loop.spec_decr_nat (fun x => f.val.length - x.2.val) (fun x => x.2.val ≤ f.val.length ∧
    elK x.1 = ∑ i ∈ range x.2.val, (elsK f.val).getD i 0 * bitK (bit p.val (first.val + i))) _ _ _ ?_ ⟨by simp, by simp⟩
  rintro ⟨s, a⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  unfold field.chosen_loop0.body
  dsimp only
  split
  · next c =>
    have c : a.val < f.val.length := by scalar_tac
    step as ⟨i2, e2⟩
    refine spec_bind (Pₘ := fun (n : Usize) => n.val = min 64 (f.val.length - a.val)) ?_ fun n en => ?_
    · split
      · step as ⟨n, en⟩; scalar_tac
      · rw [spec_ok]; scalar_tac
    step as ⟨i3, e3⟩
    refine spec_bind (Dots.take_spec W p i3 n (by omega) (by omega) (by omega)) fun bits hb => ?_
    refine spec_bind (chosen_word f s a bits fun i hi => by rw [hb] at hi; simp at hi; omega) fun s' es => ?_
    refine spec_bind (Usize.add_spec (by omega)) fun a' ea => (spec_ok _).2 ?_
    dsimp only
    refine ⟨by omega, ?_, by omega⟩
    rw [es, h2, ea, sum_range_add, atBits, ← sum_subset (range_subset_range.2 (show n.val ≤ 64 by omega))]
    · exact congrArg _ (sum_congr rfl fun i hi => by rw [hb, decide_eq_true (mem_range.1 hi), Bool.true_and, e3, Nat.add_assoc])
    · intro i _ hi
      rw [hb, decide_eq_false (by simpa using hi)]; simp [bitK]
  · next c =>
    have c : a.val = f.val.length := by scalar_tac
    exact (spec_ok _).2 (c ▸ h2)

variable {m planes : ℕ} {d v} {count : Usize} {b : field.Base}
/-- The powers of z times the sums by plane. -/
theorem by_planes (he : IsSmall b.e m) (pm : planes ≤ m) (x : Array k.K 8#usize) (g : ℕ → K) (h : ∀ c < planes, elK x.val[c]! = g c)
    (h' : ∀ c, planes ≤ c → x.val[c]! = (Array.repeat 8#usize k.K.ZERO).val[c]!) : (do
      let a ← k.K.powers b.e
      let s ← lift (Array.to_slice a)
      let s1 ← lift (Array.to_slice x)
      k.K.dot s s1) ⦃ r => elK r = ∑ c ∈ range planes, g c * zeta m ^ c ⦄ := by
  have m8 := he.1.bounds.2.1
  refine spec_bind (powers_spec _ he) fun a ha => ?_
  simp only [lift, bind_tc_ok]
  refine spec_mono (dotK_spec _ _ (by simp)) fun r hr => ?_
  rw [hr, Array.val_to_slice, Array.val_to_slice, ha, dot_getD _ _ (n := 8) (by simp),
    ← sum_subset (range_subset_range.2 (show planes ≤ 8 by omega))]
  · refine sum_congr rfl fun c hc => ?_
    have hc := mem_range.1 hc
    rw [getD_range_map, if_pos (by omega), if_pos (by omega), Gaps.elsK_getD _ (by simp; omega), h c hc, mul_comm]
  · intro c hc hc'
    have hc := mem_range.1 hc
    rw [Gaps.elsK_getD _ (by simpa using hc), h' c (by simpa using hc'), Gr.repeat_at _ _ (by simpa using hc), elK_zero, mul_zero]
/-- The words, their count in a plane and the planes. -/
theorem planes_of {β : Type} (hv : IsVec m planes .Bit count.val d v) (t : v.There) (h0 : 0 < count.val)
    {k : Slice U64 → Usize → Usize → Result β} {post : β → Prop} (h : ∀ (s : Slice U64) (w n : Usize), w.val = (count.val + 63) / 64 → n.val = planes →
      s.val.length = planes * w.val → (∀ i < count.val, v.ks.getD i 0 = ∑ c ∈ range planes, bitK (bit s.val (64 * (c * w.val) + i)) * zeta m ^ c) →
      k s w n ⦃ post ⦄) : (do
      let words ← store.Data.words d
      let each ← core.num.Usize.div_ceil count 64#usize
      let i1 ← Slice.len words / each
      k words each i1) ⦃ post ⦄ := by
  obtain ⟨ll, -, ex⟩ := hv.wordsOf t
  refine spec_bind (words_spec _) fun s es => spec_bind (core.num.Usize.div_ceil_spec _ 64#usize (by simp)) fun w ew => ?_
  have ew : w.val = (count.val + 63) / 64 := ew
  rw [← es, ← ew] at ll ex
  step as ⟨n, en⟩
  exact h s w n ew (by rw [en]; simp [ll, Nat.mul_div_cancel _ (show 0 < w.val by omega)]) ll fun i hi => by rw [ex, getD_range_map, if_pos hi]
/-- Plane c. -/
theorem plane_at {β : Type} (s : Slice U64) (w c : Usize) (hc : c.val < planes) (ll : s.val.length = planes * w.val)
    {k : Slice U64 → Result β} {post : β → Prop}
    (h : ∀ p : Slice U64, p.val.length = w.val → (∀ i < 64 * w.val, bit p.val i = bit s.val (64 * (c.val * w.val) + i)) → k p ⦃ post ⦄) (p8 : planes ≤ 8) : (do
      let i ← c * w
      let i1 ← c + 1#usize
      let i2 ← i1 * w
      let p ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U64) s { start := i, «end» := i2 }
      k p) ⦃ post ⦄ := by
  have b1 : (c.val + 1) * w.val ≤ s.val.length := by rw [ll]; exact Nat.mul_le_mul_right _ (by omega)
  have b2 : (c.val + 1) * w.val = c.val * w.val + w.val := by ring
  have := s.property
  step as ⟨i, e0⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  rw [e1] at e2
  step as ⟨p, ep, lp⟩
  exact h p (by simp at lp; omega) fun j hj => by rw [ep, Terms.bit_slice (by omega) (by omega), e0]
theorem lanesK (W : Words64) (he : IsSmall b.e m) (first : Usize) (f : Slice k.K) (hp : planes = 1 ∨ planes = m)
    (hv : IsVec m planes .Bit count.val d v) (t : v.There) (h0 : 0 < count.val) (hc : count.val < cap) (hf : first.val + f.val.length ≤ count.val) :
    k.K.Insts.Seed_engineFirmDisputeFieldWhole.lanes b d count first f ⦃ r =>
      elK r = ∑ i ∈ range f.val.length, (elsK f.val).getD i 0 * v.ks.getD (first.val + i) 0 ⦄ := by
  have m8 := he.1.bounds
  rw [cap_eq] at hc
  unfold k.K.Insts.Seed_engineFirmDisputeFieldWhole.lanes k.K.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop
  refine planes_of hv t h0 fun s w n ew en ll ex => ?_
  refine spec_bind (fill_loop _ (fun c (x : k.K) => elK x = ∑ i ∈ range f.val.length, (elsK f.val).getD i 0 *
    bitK (bit s.val (64 * (c * w.val) + (first.val + i)))) _ _ _ (by simp) (by simp; omega) ?_ ?_) fun r hr => ?_
  · intro c it it' x _ hc e _ _
    simp only [k.K.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop.body, e, bind_tc_ok]
    refine plane_at s w c (en ▸ hc) ll (fun p lp hp => spec_bind (chosen_spec W p first f (by omega) (by omega)) fun y hy => ?_) (by omega)
    have c8 : c.val < 8 := by omega
    step as ⟨z, ez⟩
    exact ⟨y, hy.trans (sum_congr rfl fun i hi => by rw [hp _ (by have := mem_range.1 hi; omega)]), by rw [ez]⟩
  · intro it it' x e
    simp [k.K.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop.body, e]
  · refine spec_mono (by_planes he (by omega) r _ (fun c hc => hr.1 c (by simp) (en ▸ hc)) fun c hc => hr.2 c (.inr (en ▸ hc))) fun y hy => ?_
    rw [hy]
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i hi => by rw [ex _ (by have := mem_range.1 hi; omega), mul_sum]; exact sum_congr rfl fun _ _ => mul_assoc ..
theorem groupK (W : Words64) (he : IsSmall b.e m) (a z : Usize) (hp : planes = 1 ∨ planes = m)
    (hv : IsVec m planes .Bit count.val d v) (t : v.There) (hc : count.val < cap) (ha : a.val < z.val) (hz : z.val ≤ count.val)
    (hg : z.val ≤ (a.val / 256 + 1) * 256) : k.K.Insts.Seed_engineFirmDisputeFieldWhole.group b d count a z ⦃ r =>
      elK r = ∑ i ∈ Ico a.val z.val, gen ^ (i % 256) * v.ks.getD i 0 ⦄ := by
  have m8 := he.1.bounds
  rw [cap_eq] at hc
  unfold k.K.Insts.Seed_engineFirmDisputeFieldWhole.group k.K.Insts.Seed_engineFirmDisputeFieldWhole.group_loop
  refine planes_of hv t (by omega) fun s w n ew en ll ex => ?_
  refine spec_bind (fill_loop _ (fun c (x : k.K) => elK x = ∑ i ∈ Ico a.val z.val, gen ^ (i % 256) *
    bitK (bit s.val (64 * (c * w.val) + i))) _ _ _ (by simp) (by simp; omega) ?_ ?_) fun r hr => ?_
  · intro c it it' x _ hc e _ hx
    simp only [k.K.Insts.Seed_engineFirmDisputeFieldWhole.group_loop.body, e, bind_tc_ok]
    have c8 : c.val < 8 := by omega
    step as ⟨y, back, ey, eb⟩
    have y0 : y = k.K.ZERO := by
      rw [← Gr.repeat_at 8#usize k.K.ZERO c8, ← hx _ (.inr le_rfl), ey, getElem!_pos]
    refine spec_bind (Polys.lend_array y) ?_
    rintro ⟨u, back'⟩ ⟨eu, eb'⟩
    step as ⟨i, ei⟩
    refine plane_at s w c (en ▸ hc) ll (fun p lp hp => ?_) (by omega)
    step as ⟨len, el⟩
    have lu : u.val.length = 4 := by rw [eu]; simp
    have u0 (j) : bit u.val j = false := by rw [eu, y0, bit]; simp [k.K.ZERO, wide, nats, Nat.ofDigits]
    refine spec_bind (copy_bits_spec W u p i a len (by omega) (by omega) (by omega) (by omega) fun j _ => u0 _) fun o ⟨lo, ho⟩ => ?_
    refine (spec_ok _).2 ⟨back' o, ?_, by rw [eb]⟩
    have lt : wide o.val < 2 ^ 256 := by simpa [lo, lu] using wide_lt o.val
    rw [elK, eb' o (lo.trans lu), digits_eq _ lt, sum_Ico_eq_sum_range,
      ← sum_subset (s₁ := Ico i.val (i.val + len.val)) (fun j hj => by have := mem_Ico.1 hj; exact mem_range.2 (by omega)), sum_Ico_eq_sum_range,
      Nat.add_sub_cancel_left, el]
    · refine sum_congr rfl fun j hj => ?_
      have hj := mem_range.1 hj
      rw [← bit, ho, if_pos (by omega), Nat.add_sub_cancel_left, hp _ (by omega), show (a.val + j) % 256 = i.val + j by omega, mul_comm, bitK]
    · intro j _ hj
      rw [← bit, ho, if_neg (by simpa using hj), u0]; simp
  · intro it it' x e
    simp [k.K.Insts.Seed_engineFirmDisputeFieldWhole.group_loop.body, e]
  · refine spec_mono (by_planes he (by omega) r _ (fun c hc => hr.1 c (by simp) (en ▸ hc)) fun c hc => hr.2 c (.inr (en ▸ hc))) fun y hy => ?_
    rw [hy]
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i hi => by rw [ex _ (by have := mem_Ico.1 hi; omega), mul_sum]; exact sum_congr rfl fun _ _ => mul_assoc ..
theorem powerW (i : Usize) (h : i.val < 256) : k.K.Insts.Seed_engineFirmDisputeFieldWhole.power i ⦃ r => elK r = gen ^ i.val ⦄ := by
  unfold k.K.Insts.Seed_engineFirmDisputeFieldWhole.power
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨r, er⟩
  have e3 : i3.val = 2 ^ i1.val := by
    rw [e3, Nat.shiftLeft_eq, one_mul]
    exact Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits, UScalarTy.numBits]; exact Nat.pow_lt_pow_right one_lt_two (by omega))
  rw [elK_bits, sum_eq_single i.val]
  · rw [er, ← e2]; simp [e3, e1, show i2.val < 4 by omega]
  · intro j hj ne
    have := mem_range.1 hj
    by_cases c : j / 64 = i2.val
    · rw [er, c]; simp [e3, show i2.val < 4 by omega, show i1.val ≠ j % 64 by omega]
    · have z : (k.K.ZERO.val[j / 64]!).val = 0 := by unfold k.K.ZERO; exact Gr.repeat_zero ..
      rw [er]; simp [List.getElem?_set_ne (Ne.symm c)] at z ⊢; simp [z]
  · exact fun hi => absurd (mem_range.2 h) hi
end Two

end Refine.SeedEngineFirm.Dispute
