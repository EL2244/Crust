import Refine.SeedEngine.Proof.Dots.Weighed
import Refine.SeedEngine.Proof.CheckBits.Room
/-! # Columns along the basis, by transpositions -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof.Dots
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.SeedEngine.Batch.Proof.Bits (kb Turned transpose_spec fillK kb_zero B B_at elK_B)

/-- The start and the end of an array, written. -/
theorem start_mut {T : Type} [Inhabited T] {N : Usize} (u : Array T N) (b : Usize) (hb : b.val ≤ N.val) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice T)) u ⟨b⟩ ⦃ s back =>
      s.val.length = b.val ∧ ∀ s' : Slice T, s'.val.length = b.val → ∀ j, (back s').val[j]! = if j < b.val then s'.val[j]! else u.val[j]! ⦄ := by
  unfold core.array.Array.index_mut
  have lu : u.val.length = N.val := u.property
  refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨b⟩ u.to_slice (by simpa using hb)) ?_
  rintro ⟨s, back⟩ ⟨e, l, eb⟩
  refine (spec_ok _).2 ⟨l, fun s' ls j => ?_⟩
  have : (u.from_slice (back s')).val = u.val.setSlice! 0 s'.val := by simp [eb, Array.from_slice]
  dsimp only
  rw [this]
  split <;> simp_lists
theorem end_mut {T : Type} [Inhabited T] {N : Usize} (u : Array T N) (a : Usize) (ha : a.val ≤ N.val) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFromUsizeSlice T)) u ⟨a⟩ ⦃ s back =>
      s.val.length = N.val - a.val ∧ ∀ s' : Slice T, s'.val.length = N.val - a.val →
        ∀ j < N.val, (back s').val[j]! = if a.val ≤ j then s'.val[j - a.val]! else u.val[j]! ⦄ := by
  unfold core.array.Array.index_mut
  have lu : u.val.length = N.val := u.property
  refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨a⟩ u.to_slice (by simpa using ha)) ?_
  rintro ⟨s, back⟩ ⟨e, l, eb⟩
  refine (spec_ok _).2 ⟨by simpa using l, fun s' ls j hj => ?_⟩
  have : (u.from_slice (back s')).val = u.val.setSlice! a.val s'.val := by simp [eb, Array.from_slice]
  dsimp only
  rw [this]
  split <;> simp_lists

theorem start_at {T : Type} {N : Usize} (u : Array T N) (b : Usize) (hb : b.val ≤ N.val) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice T)) u ⟨b⟩ ⦃ s => s.val = u.val.take b.val ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨b⟩ u.to_slice (by simpa using hb)) fun _ h => by
    simpa [List.slice] using h.1

/-- Word u of element i. -/
def word {N : Usize} (x : Array k.K N) (i u : ℕ) : U64 := (x.val[i]!).val[u]!
theorem put_spec (W : Words64) (turned : Array k.K 64#usize) (first q w : Usize) (parts : Array k.K 512#usize) (hq : q.val < 4)
    (hw : w.val < 4) (h : first.val + w.val < 8) :
    check.dots.turn_loop0_loop0 ⟨0#usize, 64#usize⟩ turned first q parts w ⦃ r => ∀ p, ∀ a < 64, ∀ u,
      word r (64 * p + a) u = if p = first.val + w.val ∧ u = q.val then word turned a w.val else word parts (64 * p + a) u ⦄ := by
  have := umax W
  unfold check.dots.turn_loop0_loop0
  refine index_loop _ (fun n (r : Array k.K 512#usize) => ∀ p, ∀ a < 64, ∀ u, word r (64 * p + a) u =
    if (p = first.val + w.val ∧ u = q.val) ∧ a < n then word turned a w.val else word parts (64 * p + a) u) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro a it it' x ha e hx
    have ha : a.val < 64 := ha
    simp only [check.dots.turn_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (Residue.at_spec turned a ha) fun t et => spec_bind (Residue.at_spec t w hw) fun i ei => ?_
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have l3 : i3.val < (512#usize).val := by show _ < 512; omega
    refine spec_bind (Array.index_mut_usize_spec x i3 (by simpa using l3)) ?_
    rintro ⟨_, _⟩ ⟨rfl, rfl⟩
    refine spec_bind (Array.update_spec _ q _ (by simpa using hq)) fun y ey => (spec_ok _).2 ⟨_, rfl, fun p b hb u => ?_⟩
    have old := hx p b hb u
    unfold word at old ⊢
    by_cases c : i3.val = 64 * p + b
    · obtain rfl : b = a.val := by omega
      rw [if_neg (by omega)] at old
      rw [← c, Residue.set_same _ _ _ l3, ey]
      by_cases c2 : q.val = u
      · rw [if_pos (by omega), ← c2, Residue.set_same _ _ _ hq, ei, et]
      · rw [if_neg (by omega), Residue.set_other _ _ _ c2, ← getElem!_pos x.val, c, old]
    · rw [Residue.set_other _ _ _ c, old]; exact if_congr (by omega) rfl rfl
  · intro it it' x e hx
    simp only [check.dots.turn_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun p a ha u => (hx p a ha u).trans (if_congr (and_iff_left ha) rfl rfl)⟩

theorem turn_spec (W : Words64) (v : Array k.K 64#usize) (len : Usize) (turned : Array k.K 64#usize) (first count q : Usize)
    (parts : Array k.K 512#usize) (hl : len.val ≤ 64) (hq : q.val < 4) (hc : count.val ≤ 4) (h : first.val + count.val ≤ 8) :
    check.dots.turn v len turned (first, count, q) parts ⦃ r => ∀ p, ∀ a < 64, ∀ u, ∀ j < 64, kb r.2.2.val[64 * p + a]! u j =
      if (first.val ≤ p ∧ p < first.val + count.val) ∧ u = q.val then decide (j < len.val) && kb v.val[j]! (p - first.val) a
      else kb parts.val[64 * p + a]! u j ⦄ := by
  unfold check.dots.turn
  refine spec_bind (end_mut v len hl) ?_
  rintro ⟨s, back⟩ ⟨ls, hb⟩
  refine spec_bind (fillK s _) fun s1 ⟨l1, h1⟩ => spec_bind (transpose_spec _ turned) ?_
  rintro ⟨v2, t⟩ ht
  have hb := hb s1 (l1.trans ls)
  refine spec_bind (Pₘ := fun r : Array k.K 512#usize => ∀ p, ∀ a < 64, ∀ u, word r (64 * p + a) u =
    if (first.val ≤ p ∧ p < first.val + count.val) ∧ u = q.val then word t a (p - first.val) else word parts (64 * p + a) u) ?_
    fun r hr => (spec_ok _).2 fun p a ha u j hj => ?_
  · unfold check.dots.turn_loop0
    refine index_loop _ (fun n (r : Array k.K 512#usize) => ∀ p, ∀ a < 64, ∀ u, word r (64 * p + a) u =
      if (first.val ≤ p ∧ p < first.val + n) ∧ u = q.val then word t a (p - first.val) else word parts (64 * p + a) u) _ _ _ _ (by simp)
      (fun p a _ u => by rw [if_neg (by simp; omega)]) ?_ ?_
    · intro w it it' x hw e hx
      simp only [check.dots.turn_loop0.body, e, bind_tc_ok]
      refine spec_bind (put_spec W t first q w x hq (by omega) (by omega)) fun y hy => (spec_ok _).2 ⟨_, rfl, fun p a ha u => ?_⟩
      rw [hy p a ha u, hx p a ha u]
      by_cases c : p = first.val + w.val ∧ u = q.val
      · rw [if_pos c, if_pos (by omega), c.1, Nat.add_sub_cancel_left]
      · rw [if_neg c]; exact if_congr (by omega) rfl rfl
    · intro it it' x e hx
      simp only [check.dots.turn_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hx⟩
  · have := hr p a ha u
    unfold word at this
    rw [kb, this]
    split
    · refine (ht (p - first.val) (by omega) a ha j hj).trans ?_
      rw [hb j hj]
      split
      · rw [h1 _ (by rw [ls]; show _ < 64 - _; omega), kb_zero, decide_eq_false (show ¬ j < len.val by omega), Bool.false_and]
      · rw [decide_eq_true (show j < len.val by omega), Bool.true_and]
    · rfl

theorem gather_spec (W : Words64) (planes : Slice U64) (s : check.dots.Side) (n entries q : Usize)
    (runs : alloc.vec.Vec (Array Usize 4#usize)) (low high : Array k.K 64#usize) (words : Array U64 8#usize) {count first len : ℕ}
    (h : Reads planes.val s count) (hn : n.val ≤ 64) (hq : q.val < 4)
    (he : entries.val = 64 * (planes.val.length / s.m.val) / s.outer.val) (hc : Cuts s.outer.val first len len runs.val) (hl : len ≤ 64)
    (hf : first + len ≤ count) :
    check.dots.many_loop0_loop0_loop0 s ⟨0#usize, n⟩ planes s.m s.view s.outer low high entries runs words q ⦃ r => ∀ i < n.val, ∀ c < 4, ∀ a < len,
      (c < s.m.val → kb r.1.val[i]! c a = sideBit planes.val s (64 * q.val + i) (first + a) c) ∧
      (4 + c < s.m.val → kb r.2.1.val[i]! c a = sideBit planes.val s (64 * q.val + i) (first + a) (4 + c)) ⦄ := by
  have := umax W
  have m8 := h.degree.bounds.2.1
  unfold check.dots.many_loop0_loop0_loop0
  refine index_loop _ (fun t (r : Array k.K 64#usize × Array k.K 64#usize × Array U64 8#usize) => ∀ i < t, ∀ c < 4, ∀ a < len,
    (c < s.m.val → kb r.1.val[i]! c a = sideBit planes.val s (64 * q.val + i) (first + a) c) ∧
    (4 + c < s.m.val → kb r.2.1.val[i]! c a = sideBit planes.val s (64 * q.val + i) (first + a) (4 + c))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨x, y, z⟩ hi e hx
    have hi : i.val < (64#usize).val := by show _ < 64; omega
    simp only [check.dots.many_loop0_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    refine spec_bind (start_mut z s.m m8) ?_
    rintro ⟨p, back⟩ ⟨lp, hb⟩
    refine spec_bind (read_spec W s planes i3 entries _ p h (by simp at hi; omega) he (by rw [deref_val]; exact hc) hl hf lp) fun u ⟨lu, hu⟩ => ?_
    have hb := hb u lu
    have got : ∀ c < s.m.val, ∀ a < len, ((back u).val[c]!).val.testBit a = sideBit planes.val s (64 * q.val + i.val) (first + a) c :=
      fun c hc a ha => by rw [hb, if_pos hc, hu c hc a (by omega), decide_eq_true ha, Bool.true_and, e3, e2]
    generalize back u = v at got
    refine spec_bind (Residue.at_spec v _ (by simp)) fun w0 a0 => spec_bind (Residue.at_spec v _ (by simp)) fun w1 a1 =>
      spec_bind (Residue.at_spec v _ (by simp)) fun w2 a2 => spec_bind (Residue.at_spec v _ (by simp)) fun w3 a3 =>
      spec_bind (Array.update_spec x i _ (by simpa using hi)) fun x1 ex => ?_
    refine spec_bind (Residue.at_spec v _ (by simp)) fun w4 a4 => spec_bind (Residue.at_spec v _ (by simp)) fun w5 a5 =>
      spec_bind (Residue.at_spec v _ (by simp)) fun w6 a6 => spec_bind (Residue.at_spec v _ (by simp)) fun w7 a7 =>
      spec_bind (Array.update_spec y i _ (by simpa using hi)) fun y1 ey => (spec_ok _).2 ⟨_, rfl, fun j hj c hc a ha => ?_⟩
    dsimp only
    by_cases c1 : i.val = j
    · subst c1
      rw [ex, ey, Residue.set_same _ _ _ hi, Residue.set_same _ _ _ hi]
      refine ⟨fun k => (got c k a ha).symm ▸ ?_, fun k => (got _ k a ha).symm ▸ ?_⟩ <;> interval_cases c <;> subst_vars <;> rfl
    · rw [ex, ey, Residue.set_other _ _ _ c1, Residue.set_other _ _ _ c1]
      exact hx j (by omega) c hc a ha
  · rintro it it' ⟨x, y, z⟩ e hx
    simp only [check.dots.many_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩

/-- Word u of the elements of plane p holds the bits of 64 columns from 64 u on, for u under t. The words past the columns hold zeros. -/
def Filled (l : List U64) (s : check.dots.Side) (cols first len t : ℕ) (x : Array k.K 512#usize) : Prop :=
  ∀ p < s.m.val, ∀ a < 64, ∀ u < 4, ∀ j < 64,
    (u < t → a < len → kb x.val[64 * p + a]! u j = (decide (64 * u + j < cols) && sideBit l s (64 * u + j) (first + a) p)) ∧
    (cols ≤ 64 * u → kb x.val[64 * p + a]! u j = false)

theorem columns_spec (W : Words64) (planes : Slice U64) (s : check.dots.Side) (n cols entries : Usize)
    (runs : alloc.vec.Vec (Array Usize 4#usize)) (low high turned : Array k.K 64#usize) (parts : Array k.K 512#usize)
    (words : Array U64 8#usize) {count first len : ℕ} (h : Reads planes.val s count) (h256 : cols.val ≤ 256)
    (hn : n.val = (cols.val + 63) / 64) (he : entries.val = 64 * (planes.val.length / s.m.val) / s.outer.val)
    (hc : Cuts s.outer.val first len len runs.val) (hl : len ≤ 64) (hf : first + len ≤ count)
    (h0 : Filled planes.val s cols.val first len 0 parts) :
    check.dots.many_loop0_loop0 s ⟨0#usize, n⟩ planes s.m s.view s.outer cols low high turned parts entries runs words ⦃ r =>
      Filled planes.val s cols.val first len n.val r.2.2.2.1 ⦄ := by
  have := umax W
  have dm := h.degree
  unfold check.dots.many_loop0_loop0
  refine index_loop _ (fun t (r : Array k.K 64#usize × Array k.K 64#usize × Array k.K 64#usize × Array k.K 512#usize × Array U64 8#usize) =>
    Filled planes.val s cols.val first len t r.2.2.2.1) _ _ _ _ (by simp) h0 ?_ ?_
  · rintro q it it' ⟨x, y, t, z, w⟩ hq e hz
    dsimp only at hz
    simp only [check.dots.many_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    refine spec_bind (least_spec i2 _) fun here eh => ?_
    have eh : here.val = min (cols.val - 64 * q.val) 64 := by rw [eh, e2, e1]; rfl
    refine spec_bind (gather_spec W planes s here entries q runs x y w h (by omega) (by omega) he hc hl hf) ?_
    rintro ⟨x1, y1, w1⟩ hg
    dsimp only at hg
    refine spec_bind (least_spec s.m _) fun i3 e3 => ?_
    have e3 : i3.val = min s.m.val 4 := e3
    refine spec_bind (turn_spec W x1 here t _ i3 q z (by omega) (by omega) (by omega) (by simp; omega)) ?_
    rintro ⟨x2, t1, z1⟩ h1
    dsimp only at h1
    have step : ∀ (z z' : Array k.K 512#usize) (v : Array k.K 64#usize) (f c : ℕ), (∀ p, ∀ a < 64, ∀ u, ∀ j < 64, kb z'.val[64 * p + a]! u j =
        if (f ≤ p ∧ p < f + c) ∧ u = q.val then decide (j < here.val) && kb v.val[j]! (p - f) a else kb z.val[64 * p + a]! u j) →
        ∀ p, f ≤ p → p < f + c → (∀ i < here.val, ∀ a < len, kb v.val[i]! (p - f) a = sideBit planes.val s (64 * q.val + i) (first + a) p) →
        ∀ a < len, ∀ j < 64, kb z'.val[64 * p + a]! q.val j =
          (decide (64 * q.val + j < cols.val) && sideBit planes.val s (64 * q.val + j) (first + a) p) := fun z z' v f c h p p1 p2 hv a ha j hj => by
      rw [h p a (by omega) _ j hj, if_pos ⟨⟨p1, p2⟩, rfl⟩, decide_eq_decide.2 (show j < here.val ↔ 64 * q.val + j < cols.val by omega)]
      by_cases c : j < here.val
      · rw [hv j c a ha]
      · rw [decide_eq_false (show ¬ 64 * q.val + j < cols.val by omega), Bool.false_and, Bool.false_and]
    have close : ∀ z' : Array k.K 512#usize, (∀ p, ∀ a < 64, ∀ u, u ≠ q.val → ∀ j < 64, kb z'.val[64 * p + a]! u j = kb z.val[64 * p + a]! u j) →
        (∀ p < s.m.val, ∀ a < len, ∀ j < 64, kb z'.val[64 * p + a]! q.val j =
          (decide (64 * q.val + j < cols.val) && sideBit planes.val s (64 * q.val + j) (first + a) p)) →
        Filled planes.val s cols.val first len (q.val + 1) z' := fun z' a1 a2 p hp a ha u hu j hj => by
      refine ⟨fun b1 b2 => ?_, fun b => (a1 p a ha u (by omega) j hj).trans ((hz p hp a ha u hu j hj).2 b)⟩
      by_cases c : u = q.val
      · rw [c]; exact a2 p hp a b2 j hj
      · exact (a1 p a ha u c j hj).trans ((hz p hp a ha u hu j hj).1 (by omega) b2)
    have lows : ∀ p < i3.val, ∀ a < len, ∀ j < 64, kb z1.val[64 * p + a]! q.val j =
        (decide (64 * q.val + j < cols.val) && sideBit planes.val s (64 * q.val + j) (first + a) p) := fun p hp =>
      step z z1 x1 0 i3.val h1 p (Nat.zero_le _) (by omega) fun i hi a ha => (hg i hi p (by omega) a ha).1 (by omega)
    refine (?_ : (if s.m > 4#usize then _ else _) ⦃ _ ⦄)
    split <;> rename_i c
    · have c : s.m.val = 8 := by have : 4 < s.m.val := c; rcases dm with d | d | d <;> omega
      refine spec_bind (turn_spec W y1 here t1 _ _ q z1 (by omega) (by omega) (by simp) (by simp)) ?_
      rintro ⟨y2, t2, z2⟩ h2
      dsimp only at h2
      refine (spec_ok _).2 ⟨_, rfl, close z2 (fun p a ha u hu j hj => ?_) fun p hp a ha j hj => ?_⟩
      · rw [h2 p a ha u j hj, if_neg (fun k => hu k.2), h1 p a ha u j hj, if_neg fun k => hu k.2]
      · by_cases c4 : p < 4
        · rw [h2 p a (by omega) _ j hj, if_neg (by simp; omega)]
          exact lows p (by omega) a ha j hj
        · refine step z1 z2 y1 4 4 h2 p (by omega) (by omega) (fun i hi a ha => ?_) a ha j hj
          have := (hg i hi (p - 4) (by omega) a ha).2 (by omega)
          rwa [show 4 + (p - 4) = p by omega] at this
    · have c : s.m.val ≤ 4 := by have : ¬ 4 < s.m.val := c; omega
      refine (spec_ok _).2 ⟨_, rfl, close z1 (fun p a ha u hu j hj => ?_) fun p hp => lows p (by omega)⟩
      rw [h1 p a ha u j hj, if_neg fun k => hu k.2]
  · rintro it it' ⟨x, y, t, z, w⟩ e hz
    simp only [check.dots.many_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hz⟩

theorem Filled.el {l s cols first len x} (h : Filled l s cols first len ((cols + 63) / 64) x) (h256 : cols ≤ 256) (hl : len ≤ 64) {p a : ℕ}
    (hp : p < s.m.val) (ha : a < len) : elK x.val[64 * p + a]! = ∑ c ∈ range cols, gen ^ c * bitK (sideBit l s c (first + a) p) := by
  have e : ∀ c < 256, B x.val[64 * p + a]! c = bitK (decide (c < cols) && sideBit l s c (first + a) p) := fun c hc => by
    have := h p hp a (by omega) (c / 64) (by omega) (c % 64) (by omega)
    rw [Nat.div_add_mod] at this
    rw [Bits.B_eq]
    by_cases k : c / 64 < (cols + 63) / 64
    · rw [this.1 k ha]; rfl
    · rw [this.2 (by omega), decide_eq_false (show ¬ c < cols by omega)]; rfl
  rw [elK_B]
  refine (sum_subset (range_subset_range.2 h256) fun c hc hc' => ?_).symm.trans (sum_congr rfl fun c hc => ?_)
  · rw [e c (mem_range.1 hc), decide_eq_false (by simpa using hc')]; simp [bitK]
  · rw [e c (by have := mem_range.1 hc; omega), decide_eq_true (mem_range.1 hc), Bool.true_and, mul_comm]

theorem many_spec (W : Words64) (planes : Slice U64) (s : check.dots.Side) (cols count : Usize) (z : Array k.K 8#usize)
    (out : alloc.vec.Vec k.K) (h : Reads planes.val s count.val) (hc : cols.val ≤ 256) (hz : ArePowers s.m.val z)
    (ho : out.val.length < 2 ^ 50) : check.dots.many planes s cols count z out ⦃ r => elsK r.val = elsK out.val ++
      (List.range count.val).map fun n => ∑ c ∈ range cols.val, gen ^ c * sidePt planes.val s c n ⦄ := by
  have := umax W
  have m2 := h.degree.bounds.1
  have m8 := h.degree.bounds.2.1
  have o1 := h.outer
  have c1 : count.val ≤ 2 ^ 20 * 2 ^ 20 := h.count.trans (Nat.mul_le_mul_left _ o1.2)
  unfold check.dots.many
  refine spec_bind (entries_spec W s planes h) fun entries he => ?_
  step as ⟨n, en⟩
  refine spec_bind (Pₘ := fun r => elsK r.1.val = elsK out.val ++
    (List.range count.val).map fun n => ∑ c ∈ range cols.val, gen ^ c * sidePt planes.val s c n) ?_ ?_
  · unfold check.dots.many_loop0
    refine index_loop _ (fun t (r : alloc.vec.Vec k.K × Array k.K 64#usize × Array k.K 64#usize × Array k.K 64#usize × Array k.K 512#usize ×
        alloc.vec.Vec (Array Usize 4#usize) × Array U64 8#usize) =>
      (∀ i, 64 ≤ i → i < 512 → ∀ u, cols.val ≤ 64 * u → ∀ j < 64, kb r.2.2.2.2.1.val[i]! u j = false ∨ 64 * s.m.val ≤ i ∨ 4 ≤ u) ∧
      elsK r.1.val = elsK out.val ++ (List.range (min count.val (64 * t))).map fun n => ∑ c ∈ range cols.val, gen ^ c * sidePt planes.val s c n)
      _ _ _ _ (by simp) ⟨fun i _ hi u _ j _ => .inl (by rw [Bits.repeat_at _ hi, kb_zero]), by simp⟩ ?_ ?_
    · rintro b it it' ⟨x, low, high, turned, parts, runs, words⟩ hb e ⟨hp, hx⟩
      dsimp only at hp hx
      have hb : 64 * b.val < count.val := by simp at en; omega
      have lx : x.val.length ≤ out.val.length + count.val := by
        have := congrArg List.length hx
        simp [elsK] at this; omega
      simp only [check.dots.many_loop0.body, e, bind_tc_ok]
      step as ⟨j1, f1⟩
      step as ⟨j2, f2⟩
      refine spec_bind (least_spec j2 _) fun here eh => ?_
      have eh : here.val = min (count.val - 64 * b.val) 64 := by rw [eh, f2, f1]; rfl
      step as ⟨j3, f3⟩
      refine spec_bind (cut_spec W s.outer j3 here runs o1.1 (by omega) (by omega)) fun runs1 hcut => ?_
      refine spec_bind (start_mut parts _ (by simp)) ?_
      rintro ⟨p, back⟩ ⟨lp, hback⟩
      refine spec_bind (fillK p _) fun p1 ⟨l1, h1⟩ => ?_
      have hback := hback p1 (l1.trans lp)
      refine spec_bind (core.num.Usize.div_ceil_spec _ _ (by simp)) fun nq enq => ?_
      have enq : nq.val = (cols.val + 63) / 64 := enq
      refine spec_bind (columns_spec W planes s nq cols entries runs1 low high turned (back p1) words h hc enq he hcut (by omega) (by omega)
        fun p hp' a ha u hu j hj => ⟨fun k => absurd k (by omega), fun k => ?_⟩) ?_
      · rw [hback]
        split <;> rename_i c
        · rw [h1 _ (lp ▸ c), kb_zero]
        · have c : ¬ 64 * p + a < 64 := c
          exact (hp _ (by omega) (by omega) u k j hj).resolve_right (by omega)
      rintro ⟨low1, high1, turned1, parts2, words1⟩ hfill
      dsimp only at hfill
      rw [enq] at hfill
      simp only [Array.to_slice_mut, lift, bind_tc_ok]
      refine spec_bind (start_at z s.m m8) fun zs ez => ?_
      have lz : zs.val.length = s.m.val := by rw [ez]; simp; omega
      refine spec_bind (mixK_spec _ zs _ here (by omega) (by omega) (by simp; omega) (by simp; omega)) fun v hv => ?_
      rw [show parts2.to_slice.val = parts2.val by simp, show (64#usize).val = 64 from rfl] at hv
      have lv : v.val.length = 512 := by simpa [elsK, mixed] using congrArg List.length hv
      have e3 : (parts2.from_slice v).val = v.val := Array.from_slice_val _ _ (by simpa using lv)
      have cell : ∀ i < 512, elK v.val[i]! = if i < here.val then
          ∑ p ∈ range s.m.val, zeta s.m.val ^ p * elK parts2.val[64 * p + i]! else elK parts2.val[i]! := fun i hi => by
        rw [← elsK_getD _ (lv ▸ hi), hv, mixed, List.getD_eq_getElem _ _ (by simpa [elsK] using hi), List.getElem_mapIdx]
        refine if_ctx_congr .rfl (fun c => ?_) fun _ => ?_
        · rw [Gaps.elsK_length, lz]
          refine sum_congr rfl fun p hp => ?_
          have hp := mem_range.1 hp
          rw [elsK_getD _ (lz ▸ hp), elsK_getD _ (by simp; omega), ez, Nat.mul_comm 64]
          have := power_at hz (show p < 8 by omega)
          rw [if_pos hp] at this
          rw [← this]
          congr 2
          simp_lists
        · rw [← List.getD_eq_getElem _ 0, elsK_getD _ (by simpa using hi)]
      refine spec_bind (start_at _ here (by show _ ≤ 512; omega)) fun s5 e5 => ?_
      refine spec_bind (extend_spec' _ Bits.cloneK x s5 (by rw [e5]; simp; omega)) fun y ey => (spec_ok _).2 ⟨_, rfl, fun i i1 i2 u hu j hj => ?_, ?_⟩
      · dsimp only
        by_cases c : i < 64 * s.m.val ∧ u < 4
        · have := cell i i2
          rw [if_neg (by omega)] at this
          have old := (hfill (i / 64) (by omega) (i % 64) (by omega) u c.2 j hj).2 hu
          rw [Nat.div_add_mod] at old
          exact .inl (by rw [e3, elK_inj this, old])
        · exact .inr (by omega)
      · dsimp only
        rw [ey, elsK, List.map_append, ← elsK, hx, range_block _ _ hb.le, List.map_append, List.append_assoc, ← eh, List.map_map, e5, e3]
        congr 2
        refine Gaps.elsK_ext (by simp; omega) fun a ha => ?_
        have ha : a < here.val := by simp at ha; omega
        rw [getD_range_map, if_pos ha, show (v.val.take here.val)[a]! = v.val[a]! by simp_lists, cell a (by omega), if_pos ha,
          sum_congr rfl fun p hp => by rw [hfill.el hc (by omega) (mem_range.1 hp) ha]]
        simp only [Function.comp, sidePt, mul_sum, f3]
        rw [sum_comm]
        exact sum_congr rfl fun c _ => sum_congr rfl fun p _ => by ring
    · rintro it it' ⟨x, low, high, turned, parts, runs, words⟩ e ⟨-, hx⟩
      simp only [check.dots.many_loop0.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rwa [min_eq_left (by simp at en; omega)] at hx
  · rintro ⟨x, low, high, turned, parts, words⟩ hx
    exact spec_bind (Bits.wipe_Ks low) fun _ _ => spec_bind (Bits.wipe_Ks high) fun _ _ => spec_bind (Bits.wipe_Ks turned) fun _ _ =>
      spec_bind (Bits.wipe_Ks parts) fun _ _ => spec_bind (Bits.wipe_array _ (fun _ => (spec_ok _).2 trivial) words) fun _ _ => (spec_ok _).2 hx

end Refine.SeedEngine.Batch.Check.Proof.Dots
