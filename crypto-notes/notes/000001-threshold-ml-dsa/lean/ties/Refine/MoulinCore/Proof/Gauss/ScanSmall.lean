import Refine.MoulinCore.Proof.Gauss.ScanNext
/-! # The scan on the table of the narrow Gaussian -/
namespace Refine.Moulin.Scan
open Rust hiding slice_eq array_eq
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_core.gauss

/-- Entry k of the table, from k = 1, and 0 past its 48 entries. -/
def smallTab (k : ℕ) : ℕ := entry tables.SMALL.val (k - 1)
theorem small_length : tables.SMALL.val.length = 48 := by simp
theorem small_next : ∀ k < 48, entry tables.SMALL.val (k + 1) ≤ entry tables.SMALL.val k := by
  unfold entry tables.SMALL; decide +kernel
theorem small_small (k : ℕ) : entry tables.SMALL.val k < 2 ^ 127 := by
  by_cases c : k < 48
  · revert k; unfold entry tables.SMALL; decide +kernel
  · rw [entry_past (by rw [small_length]; omega)]; positivity
theorem small_falls : Falls smallTab 6 := by
  refine ⟨by decide, fun k hk => entry_past (by rw [small_length]; omega), fun {a b} ha h => ?_⟩
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    by_cases c : n ≤ 48
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact (small_next k (by omega)).trans ih
    · rw [smallTab, entry_past (by rw [small_length]; omega)]; exact Nat.zero_le _
theorem small_spec : scan.small ⦃ TableOn smallTab 6 ⦄ := by
  unfold scan.small
  step as ⟨s, es⟩
  have ev : s.val = tables.SMALL.val := by rw [es]; simp
  refine spec_mono (new_spec s (ev ▸ small_small) (E := 6) (by decide) (by rw [ev, small_length]; decide))
    fun t ⟨h1, h2⟩ => ⟨h1, fun e he => ?_⟩
  obtain ⟨a, b, c⟩ := h2 e he
  rw [ev] at b
  refine ⟨a, b, fun p hp i hi => ?_⟩
  rw [c p hp i hi, address, ev]; rfl

/-- The scan s gives the draws of the outputs t from number n on. -/
def SmallAt (s : scan.SmallScan) (t : ℕ → Xof) (n : ℕ) : Prop := Ends s.room.below ∧ s.at.val ≤ 64 ∧
  (∀ j < 4, s.streams.lanes j = (t j).past (16 * (n + (64 - s.at.val)))) ∧ ∀ j < 4, ∀ d < 64, s.at.val ≤ d →
    ((show Array U64 512#usize from s.room.bits).val[4 * (d % 16) + j]!).val / 2 ^ (d / 16 * 16) % 512 =
      biasedOn smallTab (drawAt t j (n + (d - s.at.val)))

@[step] theorem small_start_spec (f : hash.Four) : scan.SmallScan.new f ⦃ s => SmallAt s f.lanes 0 ⦄ := by
  unfold scan.SmallScan.new
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have : scan.SmallScan.new_loop ⟨i1, i2⟩ (Array.repeat 2176#usize 0#u64) ⦃ Ends ⦄ := by
    unfold scan.SmallScan.new_loop
    refine span_loop _ (fun p r => ∀ n < 2176, r.val[n]! = if 2048 ≤ n ∧ n < p then core.num.U64.MAX else 0#u64) _ _ _ _
      (by omega) (fun n hn => ?_) ?_ ?_
    · rw [if_neg (by omega)]; simp_lists [Array.repeat_val]
    · intro p it it' r h1 hp e hI
      unfold scan.SmallScan.new_loop.body
      simp only [e, bind_tc_ok]
      step as ⟨a, ha⟩
      refine ⟨_, rfl, fun n hn => ?_⟩
      by_cases c : n = p.val
      · subst c; rw [if_pos (by omega)]; simp_lists [ha]
      · rw [show a.val[n]! = r.val[n]! by simp_lists [ha], hI n hn]; exact if_congr (by omega) rfl rfl
    · intro it it' r e hI
      unfold scan.SmallScan.new_loop.body
      simp only [e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, fun n hn d hd => ⟨?_, ?_⟩⟩
      · rw [bit, hI n (by omega), if_neg (by omega)]; simp
      · rw [bit, hI _ (by omega), if_pos (by omega)]; exact ones hd
  step with this as ⟨b, hb⟩
  simp only [secret.Secret.new, bind_tc_ok, spec_ok]
  exact ⟨hb, by simp, fun j _ => by simp, fun j _ d hd h => absurd h (by simp; omega)⟩

theorem small_refill_spec (s : scan.SmallScan) {t n} (h : SmallAt s t n) (e : s.at.val = 64) : scan.SmallScan.refill s ⦃ r => SmallAt r t n ∧ r.at.val = 0 ⦄ := by
  unfold scan.SmallScan.refill
  simp only [secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
  have w : hash.Four.words s.streams (Array.to_slice s.room.bits) ⦃ r => (∀ j, r.1.lanes j = (s.streams.lanes j).past 1024) ∧
      r.2.val.length = 512 ∧ ∀ k < 512, (r.2.val[k]!).val = wordOfFour s.streams.lanes k ⦄ := by
    have l : (Array.to_slice s.room.bits).val.length = 512 := by simp [Array.to_slice]
    simp only [hash.Four.words, spec_ok, l, Slice.from_val]
    refine ⟨fun _ => trivial, by simp, fun k hk => ?_⟩
    rw [getElem!_pos _ k (by simpa [l] using hk), List.getElem_mapIdx, if_pos (by omega)]
    have := lead_lt 8 ((s.streams.lanes (k % 4)).past (8 * (k / 4)))
    show (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, wordOfFour, Nat.mod_eq_of_lt (by omega)]
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeFullSlice.index_mut, bind_tc_ok]
  step with w as ⟨f, b, h1, h2, h3⟩
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with digits_spec _ _ h.1 as ⟨a, c, g1, g2, g3⟩
  step with small_spec as ⟨tb, ht⟩
  have hx (j d) : drawIn (Array.from_slice s.room.bits b).val j d < 2 ^ 128 := by unfold drawIn; scalar_tac
  step with sizes_on small_falls ht g2 hx as ⟨z, hz⟩
  step with values_on smallTab hz g3 as ⟨v, e4⟩
  refine ⟨⟨g1, by simp, fun j hj => ?_, fun j hj d hd _ => ?_⟩, rfl⟩
  · rw [h1, h.2.2.1 j hj, e, past_past]; exact congrArg _ (by simp; omega)
  · refine (e4 j hj d hd).trans ?_
    rw [show (0#usize : Usize).val = 0 from rfl]
    refine congrArg (biasedOn smallTab) ?_
    have : (Array.from_slice s.room.bits b).val = b.val := by simp [Array.from_slice, h2]
    rw [drawIn, this, h3 _ (by omega), h3 _ (by omega), drawAt, lead_add _ 8 8, wordOfFour, wordOfFour,
      show (8 * d + j) % 4 = j by omega, show (8 * d + 4 + j) % 4 = j by omega, h.2.2.1 j hj, e, past_past, past_past, past_past]
    rw [show 16 * (n + (64 - 64)) + 8 * ((8 * d + j) / 4) = 16 * (n + (d - 0)) by omega,
      show 16 * (n + (64 - 64)) + 8 * ((8 * d + 4 + j) / 4) = 16 * (n + (d - 0)) + 8 by omega]
    norm_num

/-- next gives 256 plus the signed size of the next draw of each output. -/
@[step] theorem small_next_spec (s : scan.SmallScan) {t n} (h : SmallAt s t n) :
    scan.SmallScan.next s ⦃ r => SmallAt r.2 t (n + 1) ∧ ∀ j < 4, (r.1.val[j]!).val = biasedOn smallTab (drawAt t j n) ⦄ := by
  unfold scan.SmallScan.next
  have : (if s.at = 64#usize then scan.SmallScan.refill s else ok s) ⦃ r => SmallAt r t n ∧ r.at.val < 64 ⦄ := by
    split
    · exact spec_mono (small_refill_spec s h (by scalar_tac)) fun r e => ⟨e.1, by omega⟩
    · exact (spec_ok _).2 ⟨h, by have := h.2.1; scalar_tac⟩
  step with this as ⟨r, hr, lt⟩
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step*
  have v (j) (hj : j < 4) {k : Usize} (hk : k.val = «at».val + j) {x y z : U64} (hb) (ex : x = r.room.bits.val[k.val]'hb)
      (ey : y.val = x.val >>> field1.val) (ez : z.val = (y &&& 511#u64).val) : z.val = biasedOn smallTab (drawAt t j n) := by
    have := hr.2.2.2 j hj r.at.val lt le_rfl
    rw [Nat.sub_self, Nat.add_zero, show 4 * (r.at.val % 16) + j = k.val by omega, getElem!_pos r.room.bits.val k.val hb, ← ex,
      show r.at.val / 16 * 16 = field1.val by omega] at this
    rw [← this, ez, UScalar.val_and, ey, Nat.shiftRight_eq_div_pow]
    exact Nat.and_two_pow_sub_one_eq_mod _ 9
  refine ⟨⟨hr.1, by dsimp only; omega, fun j hj => ?_, fun j hj d hd le => ?_⟩, ?_⟩
  · rw [hr.2.2.1 j hj]; exact congrArg _ (by dsimp only; omega)
  · dsimp only at le ⊢; rw [hr.2.2.2 j hj d hd (by omega)]; exact congrArg (biasedOn smallTab <| drawAt t j ·) (by omega)
  refine four ?_ ?_ ?_ ?_
  · exact v 0 (by decide) rfl _ i3_post i4_post i5_post
  · exact v 1 (by decide) i6_post _ i7_post i8_post i9_post
  · exact v 2 (by decide) i10_post _ i11_post i12_post i13_post
  · exact v 3 (by decide) i14_post _ i15_post i16_post i17_post
end Refine.Moulin.Scan
