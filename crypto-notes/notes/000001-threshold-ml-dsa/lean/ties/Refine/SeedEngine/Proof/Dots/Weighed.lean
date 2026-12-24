import Refine.SeedEngine.Proof.Dots.Read
import Refine.SeedEngine.Proof.CheckBits.Wipe
import Refine.SeedEngine.Proof.CheckBits.Column
/-! # Sums of factors under the bits of a side -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof.Dots
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Finset hiding fold

/-- A range of a vector, written. -/
theorem write_part {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice T) v ⟨a, b⟩ ⦃ s back =>
      s.val.length = b.val - a.val ∧ ∀ s' : Slice T, s'.val.length = b.val - a.val → (back s').val.length = v.val.length ∧
        ∀ j, (back s').val[j]! = if a.val ≤ j ∧ j < b.val then s'.val[j - a.val]! else v.val[j]! ⦄ := by
  unfold alloc.vec.Vec.index_mut
  refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a, b⟩ v.slice hab hb) ?_
  rintro ⟨s, back⟩ ⟨e, l, eb⟩
  refine (spec_ok _).2 ⟨l, fun s' ls => ?_⟩
  have : (⟨back s'⟩ : alloc.vec.Vec T).val = v.val.setSlice! a.val s'.val := by
    show (back s').val = _
    rw [eb]; simp; rfl
  dsimp only
  rw [this]
  refine ⟨by simp, fun j => ?_⟩
  split <;> simp_lists
theorem run_val : check.dots.RUN.val = 8 := by unfold check.dots.RUN; rfl
theorem kept_spec (x : k.K) (mask : U64) (b : Bool) (h : mask.val = if b then 2 ^ 64 - 1 else 0) :
    check.dots.kept x mask ⦃ r => elK r = bitK b * elK x ⦄ := by
  unfold check.dots.kept
  step*
  obtain ⟨x0, x1, x2, x3, hx⟩ := four x
  have all : ∀ y : U64, (y &&& mask).val = if b then y.val else 0 := fun y => by
    rw [UScalar.val_and, h]
    split
    · exact (Nat.and_two_pow_sub_one_eq_mod _ _).trans (Nat.mod_eq_of_lt y.hBounds)
    · simp
  simp only [hx] at *
  cases b <;> simp_all [elK, bitK, wide, nats, Array.make, Nat.ofDigits]

theorem masked_spec (W : Words64) (factors : Slice k.K) (words : Slice U64) (a : Usize) {n : ℕ} (ha : a.val < 64)
    (hw : words.val.length = 8 * n) (hf : 8 * n ≤ factors.val.length) : check.dots.masked factors words a ⦃ r =>
      elK r = ∑ j ∈ range (8 * n), bitK ((words.val[j]!).val.testBit a.val) * (elsK factors.val).getD j 0 ⦄ := by
  have := umax W
  have r8 := run_val
  have := words.property
  unfold check.dots.masked check.dots.masked_loop0
  step as ⟨c, ec⟩
  have ec : c.val = n := by rw [ec, r8]; simp [hw]
  refine index_loop _ (fun i r => elK r = ∑ j ∈ range (8 * i), bitK ((words.val[j]!).val.testBit a.val) * (elsK factors.val).getD j 0)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' s hi e hs
    simp only [check.dots.masked_loop0.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨these, et, lt⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨bits, eb, lb⟩
    rw [r8] at e1 e3 e4 e6
    have lt : these.val.length = 8 := by simp at lt; omega
    have lb : bits.val.length = 8 := by simp at lb; omega
    refine spec_bind (Pₘ := fun m : Array U64 8#usize => ∀ k < 8,
      (m.val[k]!).val = if (bits.val[k]!).val.testBit a.val then 2 ^ 64 - 1 else 0) ?_ fun m hm => ?_
    · unfold check.dots.masked_loop0_loop0
      refine spec_mono (fill_loop _ (fun k (v : U64) => v.val = if (bits.val[k]!).val.testBit a.val then 2 ^ 64 - 1 else 0) _ _ _ (by simp)
        (by simp [r8]) ?_ ?_) fun r hr k hk => hr.1 k (by simp) (r8 ▸ hk)
      · intro k it it' x _ hk e _ _
        rw [r8] at hk
        simp only [check.dots.masked_loop0_loop0.body, e, bind_tc_ok]
        refine spec_bind (Residue.slice_at_spec bits k (by omega)) fun _ e0 => ?_
        subst e0
        step as ⟨u, eu⟩
        simp only [lift, bind_tc_ok]
        step as ⟨v, ev⟩
        refine spec_bind (Array.update_spec x k v (by simpa using hk)) fun _ e => (spec_ok _).2 ⟨v, ?_, by rw [e]⟩
        rw [ev, UScalar.val_and, eu, show (1#u64).val = 1 from rfl, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq,
          Nat.shiftRight_eq_div_pow]
        rcases Nat.mod_two_eq_zero_or_one ((bits.val[k.val]!).val / 2 ^ a.val) with c | c <;> rw [c] <;> rfl
      · intro it it' x e
        simp [check.dots.masked_loop0_loop0.body, e]
    simp only [core.hint.black_box, bind_tc_ok]
    refine spec_bind (Pₘ := fun r => elK r = elK s + ∑ k ∈ range 8, bitK ((bits.val[k]!).val.testBit a.val) * elK these.val[k]!) ?_
      fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · unfold check.dots.masked_loop0_loop1
      refine index_loop _ (fun n r => elK r = elK s + ∑ k ∈ range n, bitK ((bits.val[k]!).val.testBit a.val) * elK these.val[k]!)
        _ _ _ _ (by simp) (by simp) ?_ ?_
      · intro k it it' t hk e ht
        rw [r8] at hk
        simp only [check.dots.masked_loop0_loop1.body, e, bind_tc_ok]
        refine spec_bind (Residue.slice_at_spec these k (by omega)) fun _ e0 => ?_
        subst e0
        refine spec_bind (Residue.at_spec m k hk) fun u eu => spec_bind (kept_spec _ u _ (eu ▸ hm _ hk)) fun v hv => ?_
        refine spec_bind (plusK_spec t v) fun y hy => (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [hy, ht, hv, sum_range_succ, add_assoc]
      · intro it it' t e ht
        simp only [check.dots.masked_loop0_loop1.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, r8 ▸ ht⟩
    · rw [hr, hs, Nat.mul_succ, sum_range_add]
      refine congrArg _ (sum_congr rfl fun k hk => ?_)
      have hk := mem_range.1 hk
      have a1 : these.val[k]! = factors.val[8 * i.val + k]! := by rw [et, ← e1]; simp_lists
      have a2 : bits.val[k]! = words.val[8 * i.val + k]! := by rw [eb, ← e4]; simp_lists
      rw [elsK_getD _ (by omega), a1, a2]
  · intro it it' s e hs
    simp only [check.dots.masked_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ec ▸ hs⟩

theorem rows_spec (W : Words64) (planes : Slice U64) (s : check.dots.Side) (rows entries : Usize)
    (runs : alloc.vec.Vec (Array Usize 4#usize)) (words : alloc.vec.Vec U64) {count first len : ℕ} (h : Reads planes.val s count)
    (hr : rows.val ≤ 2 ^ 20) (he : entries.val = 64 * (planes.val.length / s.m.val) / s.outer.val)
    (hc : Cuts s.outer.val first len len runs.val) (hl : len ≤ 64) (hf : first + len ≤ count) (hw : rows.val * s.m.val ≤ words.val.length) :
    check.dots.weighed_loop0_loop0 s ⟨0#usize, rows⟩ planes s.m s.view s.outer entries runs words ⦃ r =>
      r.val.length = words.val.length ∧ (∀ j, rows.val * s.m.val ≤ j → r.val[j]! = words.val[j]!) ∧ ∀ j < rows.val * s.m.val, ∀ a < len,
        (r.val[j]!).val.testBit a = sideBit planes.val s (j / s.m.val) (first + a) (j % s.m.val) ⦄ := by
  have := words.property
  unfold check.dots.weighed_loop0_loop0
  refine index_loop _ (fun i (r : alloc.vec.Vec U64) => r.val.length = words.val.length ∧ (∀ j, i * s.m.val ≤ j → r.val[j]! = words.val[j]!) ∧
    ∀ j < i * s.m.val, ∀ a < len, (r.val[j]!).val.testBit a = sideBit planes.val s (j / s.m.val) (first + a) (j % s.m.val))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e ⟨lx, h1, h2⟩
    have : (i.val + 1) * s.m.val ≤ rows.val * s.m.val := Nat.mul_le_mul_right _ hi
    simp only [check.dots.weighed_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    rw [e3] at e4
    have e0 : i4.val = i2.val + s.m.val := by rw [e4, e2, Nat.succ_mul]
    refine spec_bind (write_part x i2 i4 (by omega) (by omega)) ?_
    rintro ⟨p, back⟩ ⟨lp, hb⟩
    refine spec_bind (read_spec W s planes i entries _ p h (by omega) he (by rw [deref_val]; exact hc) hl hf (by omega)) fun q ⟨lq, hq⟩ => ?_
    obtain ⟨l1, hb⟩ := hb q (by omega)
    refine (spec_ok _).2 ⟨_, rfl, l1.trans lx, fun j hj => ?_, fun j hj a ha => ?_⟩
    · rw [hb, if_neg (by omega), h1 j (by omega)]
    · rw [hb]
      split
      · have := split_div (b := i.val) (show j - i2.val < s.m.val by omega)
        rw [show i.val * s.m.val + (j - i2.val) = j by omega] at this
        rw [hq _ (by omega) a (by omega), this.1, this.2, decide_eq_true ha, Bool.true_and]
      · exact h2 j (by omega) a ha
  · rintro it it' x e hx
    simp only [check.dots.weighed_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩

theorem next_mod {n outer o : ℕ} (h : 1 ≤ outer) (e : o = n % outer) : (if o + 1 = outer then 0 else o + 1) = (n + 1) % outer := by
  have := Nat.mod_lt n h
  rw [← Nat.mod_add_mod, ← e]
  split <;> rename_i c
  · rw [c, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by omega)]

theorem push_spec (W : Words64) (outer here o each : Usize) (factors : Slice k.K) (out : alloc.vec.Vec k.K) (words : alloc.vec.Vec U64)
    {n first : ℕ} (h1 : 1 ≤ outer.val) (hh : here.val ≤ 64) (hw : words.val.length = 8 * n) (eo : o.val = first % outer.val)
    (hf : (outer.val - 1) * each.val + 8 * n ≤ factors.val.length) (ho : out.val.length < 2 ^ 60) :
    check.dots.weighed_loop0_loop1 ⟨0#usize, here⟩ outer factors each out words o ⦃ r => elsK r.val = elsK out.val ++
      (List.range here.val).map fun a => ∑ j ∈ range (8 * n),
        bitK ((words.val[j]!).val.testBit a) * (elsK factors.val).getD ((first + a) % outer.val * each.val + j) 0 ⦄ := by
  have := umax W
  have := factors.property
  unfold check.dots.weighed_loop0_loop1
  refine index_loop _ (fun i (r : alloc.vec.Vec k.K × Usize) => r.2.val = (first + i) % outer.val ∧ elsK r.1.val = elsK out.val ++
    (List.range i).map fun a => ∑ j ∈ range (8 * n),
      bitK ((words.val[j]!).val.testBit a) * (elsK factors.val).getD ((first + a) % outer.val * each.val + j) 0) _ _ _ _ (by simp)
    ⟨eo, by simp⟩ ?_ ?_
  · rintro a it it' ⟨x, p⟩ ha e ⟨ep, hx⟩
    dsimp only at ep hx
    have lp : p.val < outer.val := ep ▸ Nat.mod_lt _ h1
    have : p.val * each.val ≤ (outer.val - 1) * each.val := Nat.mul_le_mul_right _ (by omega)
    have lx : x.val.length = out.val.length + a.val := by simpa [elsK] using congrArg List.length hx
    have := outer.hBounds
    simp only [check.dots.weighed_loop0_loop1.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨f, ef, lf⟩
    refine spec_bind (masked_spec W f _ a (n := n) (by omega) (by rw [deref_val, hw]) (by rw [ef]; simp; omega)) fun v hv => ?_
    refine spec_bind (alloc.vec.Vec.push_spec x v (by omega)) fun y ey => ?_
    have hy : elsK y.val = elsK out.val ++ (List.range (a.val + 1)).map fun a => ∑ j ∈ range (8 * n),
        bitK ((words.val[j]!).val.testBit a) * (elsK factors.val).getD ((first + a) % outer.val * each.val + j) 0 := by
      rw [ey, List.range_succ, List.map_append, ← List.append_assoc, ← hx, elsK, List.map_append, List.map_singleton, List.map_singleton, hv,
        deref_val, ef, elsK, List.map_drop, ← ep, ← e1]
      simp only [getD_drop]
      rfl
    have nx := next_mod h1 ep
    step as ⟨i2, e2⟩
    split <;> rename_i c
    · rw [if_pos (by rw [← e2, c])] at nx
      exact (spec_ok _).2 ⟨_, rfl, nx, hy⟩
    · rw [if_neg fun k => c (by rw [UScalar.eq_equiv, e2, k])] at nx
      step as ⟨o2, e3⟩
      exact ⟨_, rfl, e3.trans nx, hy⟩
  · rintro it it' ⟨x, p⟩ e ⟨-, hx⟩
    simp only [check.dots.weighed_loop0_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩

/-- The places of the first k blocks of 64. -/
theorem range_block (count k : ℕ) (h : 64 * k ≤ count) : List.range (min count (64 * (k + 1))) =
    List.range (min count (64 * k)) ++ (List.range (min (count - 64 * k) 64)).map (64 * k + ·) := by
  rw [min_eq_right h, ← List.range_add]; congr 1; omega

theorem weighed_spec (W : Words64) (planes : Slice U64) (s : check.dots.Side) (rows count : Usize) (factors : Slice k.K) (each : Usize)
    (out : alloc.vec.Vec k.K) (h : Reads planes.val s count.val) (hr : rows.val ≤ 2 ^ 20)
    (hf : (s.outer.val - 1) * each.val + 8 * ((rows.val * s.m.val + 7) / 8) ≤ factors.val.length) (ho : out.val.length < 2 ^ 50) :
    check.dots.weighed planes s (rows, count) factors each out ⦃ r => elsK r.val = elsK out.val ++ (List.range count.val).map fun n =>
      ∑ j ∈ range (rows.val * s.m.val),
        bitK (sideBit planes.val s (j / s.m.val) n (j % s.m.val)) * (elsK factors.val).getD (n % s.outer.val * each.val + j) 0 ⦄ := by
  have := umax W
  have r8 := run_val
  have m8 := h.degree.bounds.2.1
  have o1 := h.outer
  have c1 : count.val ≤ 2 ^ 20 * 2 ^ 20 := h.count.trans (Nat.mul_le_mul_left _ o1.2)
  have : rows.val * s.m.val ≤ 2 ^ 20 * 8 := Nat.mul_le_mul hr m8
  unfold check.dots.weighed
  refine spec_bind (entries_spec W s planes h) fun entries he => ?_
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  rw [r8, ei] at e1
  step as ⟨i2, e2⟩
  rw [r8] at e2
  refine spec_bind (fromElem_spec _ _ rfl i2) fun z ez => ?_
  step as ⟨n, en⟩
  refine spec_bind (Pₘ := fun r => elsK r.1.val = elsK out.val ++ (List.range count.val).map fun n => ∑ j ∈ range (rows.val * s.m.val),
    bitK (sideBit planes.val s (j / s.m.val) n (j % s.m.val)) * (elsK factors.val).getD (n % s.outer.val * each.val + j) 0) ?_ ?_
  · unfold check.dots.weighed_loop0
    refine index_loop _ (fun t (r : alloc.vec.Vec k.K × alloc.vec.Vec (Array Usize 4#usize) × alloc.vec.Vec U64) =>
      r.2.2.val.length = 8 * i1.val ∧ (∀ j, rows.val * s.m.val ≤ j → (r.2.2.val[j]!).val = 0) ∧
      elsK r.1.val = elsK out.val ++ (List.range (min count.val (64 * t))).map fun n => ∑ j ∈ range (rows.val * s.m.val),
        bitK (sideBit planes.val s (j / s.m.val) n (j % s.m.val)) * (elsK factors.val).getD (n % s.outer.val * each.val + j) 0)
      _ _ _ _ (by simp) ⟨by simp [ez, e2], fun j _ => by rw [ez]; exact Residue.replicate_zero rfl _ _, by simp⟩ ?_ ?_
    · rintro b it it' ⟨x, runs, words⟩ hb e ⟨lw, hz, hx⟩
      dsimp only at lw hz hx
      have hb : 64 * b.val < count.val := by simp at en; omega
      have lx : x.val.length ≤ out.val.length + count.val := by
        have := congrArg List.length hx
        simp [elsK] at this; omega
      simp only [check.dots.weighed_loop0.body, e, bind_tc_ok]
      step as ⟨j1, f1⟩
      step as ⟨j2, f2⟩
      refine spec_bind (least_spec j2 _) fun here eh => ?_
      have eh : here.val = min (count.val - 64 * b.val) 64 := by rw [eh, f2, f1]; rfl
      step as ⟨j3, f3⟩
      refine spec_bind (cut_spec W s.outer j3 here runs o1.1 (by omega) (by omega)) fun runs1 hc => ?_
      refine spec_bind (rows_spec W planes s rows entries runs1 words h hr he hc (by omega) (by omega) (by omega)) fun w ⟨l1, w1, w2⟩ => ?_
      step as ⟨j4, f4⟩
      have := o1.1
      step as ⟨o, fo⟩
      refine spec_bind (push_spec W s.outer here o each factors x w (n := i1.val) (first := 64 * b.val) o1.1 (by omega) (l1.trans lw)
        (by rw [fo, f4]) (by omega) (by omega)) fun y hy => (spec_ok _).2 ⟨_, rfl, l1.trans lw, fun j hj => (w1 j hj) ▸ hz j hj, ?_⟩
      rw [hy, hx, range_block _ _ hb.le, List.map_append, List.append_assoc, ← eh, List.map_map]
      congr 2
      refine List.map_congr_left fun a ha => ?_
      have ha := List.mem_range.1 ha
      refine (sum_subset (range_subset_range.2 (show rows.val * s.m.val ≤ 8 * i1.val by omega)) fun j _ hj => ?_).symm.trans
        (sum_congr rfl fun j hj => ?_)
      · have hj : rows.val * s.m.val ≤ j := by simpa using hj
        rw [w1 j hj, hz j hj]; simp [bitK]
      · rw [w2 j (mem_range.1 hj) a ha, f3]
    · rintro it it' ⟨x, runs, words⟩ e ⟨-, -, hx⟩
      simp only [check.dots.weighed_loop0.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rwa [min_eq_left (by simp at en; omega)] at hx
  · rintro ⟨x, words⟩ hx
    exact spec_bind (Bits.wipe_vec _ (fun _ => (spec_ok _).2 trivial) words) fun _ _ => (spec_ok _).2 hx

end Refine.SeedEngine.Batch.Check.Proof.Dots
