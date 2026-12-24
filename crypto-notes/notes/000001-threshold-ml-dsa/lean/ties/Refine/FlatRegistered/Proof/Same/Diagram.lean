-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.Abs
import Refine.FlatRegistered.Proof.Same.Forms
import Refine.FlatRegistered.Proof.Same.Rounds
import Refine.Flat.Proof.Table.Each
import Rust.FlatVerifyRegistered.Funs.BooleanPublic
/-! # The test on the slot tables, and the row of the message -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Aggregate.Iop Aggregate.Iop.Inner Refine.Aggregate Refine.Flat aggregate_flat_verify_registered
open Rust (range_loop usize_big deref_val u32_from_le)
variable {n : ℕ} {p q : ℕ → L}

theorem upto_spec (v : Slice e.E) (b : Usize) (h : Pt IsL v.val n p) (hb : b.val ≤ n) :
    core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := b } v ⦃ r =>
      Pt IsL r.val b.val p ⦄ := by
  have := h.1
  step as ⟨r, hr, _⟩
  rw [hr]
  simpa [List.slice] using h.take hb
theorem from_spec (v : Slice e.E) (b : Usize) (h : Pt IsL v.val n p) (hb : b.val ≤ n) :
    core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := b } v ⦃ r =>
      Pt IsL r.val (n - b.val) (drop b.val p) ⦄ := by
  have := h.1
  step as ⟨r, hr, _⟩
  rw [hr]
  exact h.drop b.val

theorem four_spec (b : Slice U8) (i : Usize) (h : i.val + 3 < b.length) : boolean.plain.four b i ⦃ r =>
    r.val = b.val[i.val]!.val + 256 * b.val[i.val + 1]!.val + 65536 * b.val[i.val + 2]!.val + 16777216 * b.val[i.val + 3]!.val ⦄ := by
  unfold boolean.plain.four
  have h' : i.val + 3 < b.val.length := h
  step as ⟨x0, h0⟩
  step as ⟨i1, e1⟩
  step as ⟨x1, h1⟩
  step as ⟨i2, e2⟩
  step as ⟨x2, h2⟩
  step as ⟨i3, e3⟩
  step as ⟨x3, h3⟩
  rw [u32_from_le, getElem!_pos b.val _ (by omega), getElem!_pos b.val _ (by omega), getElem!_pos b.val _ (by omega),
    getElem!_pos b.val _ (by omega), h0, h1, h2, h3]
  simp only [e1, e2, e3, Rust.number, Rust.bytes, Array.make_val, List.map_cons, List.map_nil, Nat.ofDigits_cons, Nat.ofDigits_nil]
  simp only [Rust.byte]
  ring

theorem byte_getD (b : List U8) (i : ℕ) (h : i < b.length) : ((bytes b).getD i 0).val = b[i]!.val := by
  simp [bytes, List.getD_eq_getElem?_getD, h]
theorem integer_spec (f : Slice U8) (i : Usize) :
    boolean.plain.integer f i ⦃ r => r.val = Table.integer (bytes f.val) i.val ⦄ := by
  unfold boolean.plain.integer
  step as ⟨l, hl⟩
  have hl' : l.val = f.val.length / 4 := by simpa using hl
  rw [Table.integer, bytes_length]
  split
  · have hi : i.val < f.val.length / 4 := by scalar_tac
    have := f.property
    step as ⟨j, hj⟩
    step with four_spec f j (by simp only [Slice.length]; omega) as ⟨x, hx⟩
    rw [if_pos hi, byte_getD _ _ (by omega), byte_getD _ _ (by omega), byte_getD _ _ (by omega), byte_getD _ _ (by omega),
      ← hj, ← hx]
    scalar_tac
  · rw [if_neg (by scalar_tac)]
    simp
theorem or_zero_spec (v : Slice e.E) (i : Usize) : boolean.plain.or_zero v i ⦃ r => toL r = (v.val.map toL).getD i.val 0 ⦄ := by
  unfold boolean.plain.or_zero
  dsimp only
  split
  · step as ⟨x, hx⟩
    have hi : i.val < v.val.length := by scalar_tac
    simp [hx, List.getD_eq_getElem?_getD, hi]
  · have hi : v.val.length ≤ i.val := by scalar_tac
    rw [WP.spec_ok, toL_ZERO, List.getD_eq_default _ _ (by simpa using hi)]

theorem level_spec (f : Slice U8) (a nodes : Usize) (x : e.E) (v : alloc.vec.Vec e.E) (ha : a.val + 2 * nodes.val ≤ 2 ^ 30)
    (hv : v.val.length + nodes.val ≤ 2 ^ 31) : boolean.plain.level f a nodes x v ⦃ r =>
      r.val.map toL = Table.level (Table.integer (bytes f.val)) a.val (toL x) (v.val.map toL) nodes.val ⦄ := by
  unfold boolean.plain.level boolean.plain.level_loop
  refine range_loop _ nodes.val (fun i (u : alloc.vec.Vec e.E) =>
    u.val.map toL = Table.level (Table.integer (bytes f.val)) a.val (toL x) (v.val.map toL) i) _ _ _ rfl (by simp) rfl ?_ ?_
  · intro i it it' u hi h hu
    have hl : u.val.length = v.val.length + i.val := by
      simpa [Table.level_length] using congrArg List.length hu
    have := usize_big
    simp only [boolean.plain.level_loop.body, h, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step with integer_spec as ⟨i3, e3⟩
    step with or_zero_spec as ⟨lo, hlo⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step with integer_spec as ⟨i7, e7⟩
    step with or_zero_spec as ⟨hi', hhi⟩
    step as ⟨y1, h1⟩
    step as ⟨y2, h2⟩
    step as ⟨y3, h3⟩
    step as ⟨w, hw⟩
    refine ⟨w, rfl, ?_⟩
    rw [hw, List.map_append, Table.level, ← hu, List.map_singleton, h3, h2, h1, hlo, hhi, e3, e7, e6, e5, e4, e2, e1, deref_val]
  · intro it u h hu
    simp only [boolean.plain.level_loop.body, h, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨u, rfl, hu⟩

theorem extension_spec (f : Slice U8) (pt : Slice e.E) (hf : f.length ≤ 2 ^ 30) (h0 : Table.integer (bytes f.val) 0 ≤ 2 ^ 10)
    (hn : ∀ l < Table.integer (bytes f.val) 0, Table.integer (bytes f.val) (2 * l + 2) ≤ 2 ^ 20) :
    boolean.plain.extension f pt ⦃ r => toL r = Table.value (bytes f.val) (fnL pt.val) ⦄ := by
  unfold boolean.plain.extension boolean.plain.extension_loop
  have := usize_big
  step with integer_spec as ⟨lv, hlv⟩
  change lv.val = Table.integer (bytes f.val) 0 at hlv
  step as ⟨v0, e0⟩
  step as ⟨one, h1⟩
  have l0 : v0.val.length = 1 := by simp [e0]
  step as ⟨v1, e1⟩
  step as ⟨i, hi⟩
  step as ⟨a, ha⟩
  set w := Table.integer (bytes f.val) with hw
  refine WP.spec_bind (range_loop _ lv.val (fun l (u : alloc.vec.Vec e.E × Usize) =>
    (u.1.val.map toL, u.2.val) = Table.stage w (f.val.length / 4) (fnL pt.val) l ∧ u.2.val ≤ 2 ^ 28 ∧ u.1.val.length ≤ u.2.val)
    (fun u => u.val.map toL = (Table.stage w (f.val.length / 4) (fnL pt.val) lv.val).1) _ _ rfl (by simp) ?_ ?_ ?_) ?_
  · refine ⟨?_, by dsimp only; omega, by simp [e1, e0]; omega⟩
    simp [Table.stage, e1, e0, h1, toL_ZERO, ha, hi, hlv]
  · rintro l it it' ⟨u, b⟩ hl h ⟨hu, hb, hb'⟩
    dsimp only at hu hb hb'
    have := hn l.val (by omega)
    simp only [boolean.plain.extension_loop.body, h, bind_tc_ok]
    step as ⟨j, ej⟩
    step as ⟨j1, ej1⟩
    step with integer_spec as ⟨nd, hnd⟩
    rw [← hw, ej1, ej] at hnd
    step as ⟨j2, ej2⟩
    step as ⟨j3, ej3⟩
    step as ⟨j5, ej5⟩
    have ej5' : j5.val = f.val.length / 4 := by simpa using ej5
    have hf' : f.val.length ≤ 2 ^ 30 := hf
    split
    · have hc : b.val + 2 * nd.val ≤ f.val.length / 4 := by scalar_tac
      step as ⟨j6, ej6⟩
      step as ⟨j7, ej7⟩
      step with integer_spec as ⟨j8, ej8⟩
      step with or_zero_spec as ⟨x, hx⟩
      step with level_spec f b nd x u (by omega) (by omega) as ⟨u', hu'⟩
      step as ⟨j9, ej9⟩
      step as ⟨b', hb''⟩
      have hl' : u'.val.length = u.val.length + nd.val := by
        simpa [Table.level_length] using congrArg List.length hu'
      refine ⟨(u', b'), rfl, ?_, by dsimp only; omega, by dsimp only; omega⟩
      rw [Table.stage, ← hu]
      dsimp only
      rw [← hnd, if_pos hc, hu', hb'', ej9, hx, ej8, ej7, ej6]
      rfl
    · have hc : ¬ b.val + 2 * nd.val ≤ f.val.length / 4 := by scalar_tac
      refine (WP.spec_ok _).2 ⟨(u, b), rfl, ?_, hb, hb'⟩
      rw [Table.stage, ← hu]
      dsimp only
      rw [← hnd, if_neg hc]
  · rintro it ⟨u, b⟩ h ⟨hu, -⟩
    simp only [boolean.plain.extension_loop.body, h, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨u, rfl, congrArg Prod.fst hu⟩
  · intro u hu
    step as ⟨k1, ek1⟩
    step as ⟨k2, ek2⟩
    step with integer_spec as ⟨k3, ek3⟩
    step with or_zero_spec as ⟨r, hr⟩
    rw [hr, deref_val, hu, Table.value, bytes_length, ek3, ek2, ek1, hlv]

theorem fnL_eq {v : List e.E} (h : Pt IsL v n p) {i : ℕ} (hi : i < n) : fnL v i = p i :=
  ((pt_fnL v).2 i (h.1 ▸ hi)).symm.trans (h.2 i hi)

theorem table_at_spec [X : Ext] (hX : Files X) (row column : Slice e.E) (x : e.E) (hr : Pt IsL row.val 20 q)
    (hc : Pt IsL column.val 19 p) :
    boolean.table.at row column x ⦃ r => toL r = Table.closing Aggregate.Flat.circuit q p (toL x) ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := Table.sizes
  obtain ⟨t1, t2⟩ := hX
  have := usize_big
  have l1 := hr.1
  have l2 := hc.1
  unfold boolean.table.at ext.slot_terms ext.slot_constants
  step as ⟨y1, h1⟩
  step with joined_spec e.E.Insts.CoreMarkerCopy (fun _ => rfl) row column (by simp only [Slice.length]; omega) as ⟨v, hv⟩
  step with extension_spec X.terms _ (by rw [Slice.length, ← bytes_length, t1, s1]; norm_num) (by rw [t1, s2]; norm_num)
    (by rw [t1, s2]; exact fun l hl => (s3 l hl).trans (by norm_num)) as ⟨y2, h2⟩
  step as ⟨y3, h3⟩
  step with eq_at_spec column _ hc (by norm_num) as ⟨y4, h4⟩
  step as ⟨y5, h5⟩
  step with extension_spec X.constants _ (by rw [Slice.length, ← bytes_length, t2, s4]; norm_num) (by rw [t2, s5]; norm_num)
    (by rw [t2, s5]; exact fun l hl => (s6 l hl).trans (by norm_num)) as ⟨y6, h6⟩
  step as ⟨y7, h7⟩
  step as ⟨r, hr'⟩
  have hj := hr.append hc
  rw [hr', h7, h6, h5, h4, h3, h2, h1, t1, t2, deref_val, hv]
  exact Table.tables_eq _ (fun k hk => (fnL_eq hj (by omega)).trans (if_pos hk))
    (fun k hk => (fnL_eq hj (by omega)).trans (by simp [Aggregate.Flat.cat])) fun k hk => fnL_eq hr hk

theorem MU_AT_spec : boolean.fixed.MU_AT ⦃ r => r.val = 8176 ⦄ := by
  unfold boolean.fixed.MU_AT
  step as ⟨i, hi⟩
  step as ⟨r, hr⟩
  all_goals simp only [global_simps] at *; scalar_tac

theorem pinned_spec [X : Ext] (hX : Files X) (reg : Bool) (row column : Slice e.E) (x : e.E) (hr : Pt IsL row.val 20 q)
    (hc : Pt IsL column.val 19 p) : boolean.public.pinned reg row column x ⦃ r => toL r = Table.closing
      (if reg then Aggregate.Circuit.Rounds.Circ.Slot.Each.eachCirc else Aggregate.Flat.circuit) q p (toL x) ⦄ := by
  unfold boolean.public.pinned
  cases reg
  · exact table_at_spec hX row column x hr hc
  have w13 : boolean.fixed.LOG_WORDS.val = 13 := by simp [global_simps]
  have w2 : boolean.fixed.MU_UNIT.val = 2 := by simp [global_simps]
  have w6 : boolean.fixed.COMPUTED_MU_AT.val = 6496 := by simp [global_simps]
  simp only [if_true]
  unfold boolean.public.registered_at
  step with upto_spec row 6#usize hr (by simp) as ⟨bit, hbit⟩
  step with slice_get hr 6#usize (by simp) as ⟨c, hc6⟩
  step with from_spec row 7#usize hr (by simp) as ⟨idx, hidx⟩
  step with upto_spec column boolean.fixed.LOG_WORDS hc (by omega) as ⟨word, hword⟩
  step with from_spec column boolean.fixed.LOG_WORDS hc (by omega) as ⟨src, hsrc⟩
  rw [w13] at hword hsrc
  step with from_spec idx 3#usize hidx (by simp) as ⟨s, hs⟩
  step as ⟨i, hi⟩
  step with eq_at_spec s _ hs (by simp) as ⟨y1, h1⟩
  step as ⟨y2, h2⟩
  step with upto_spec idx 3#usize hidx (by simp) as ⟨s1, hs1⟩
  step with upto_spec word 3#usize hword (by simp) as ⟨s2, hs2⟩
  step with eq_eval_spec s1 s2 hs1 hs2 as ⟨y3, h3⟩
  step as ⟨inp, hinp⟩
  step with from_spec word 3#usize hword (by simp) as ⟨s3, hs3⟩
  step with MU_AT_spec as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step with eq_at_spec s3 _ hs3 (by simp) as ⟨y4, h4⟩
  step with from_spec word 3#usize hword (by simp) as ⟨s4, hs4⟩
  step as ⟨i3, hi3⟩
  step with eq_at_spec s4 _ hs4 (by simp) as ⟨y5, h5⟩
  step as ⟨ws, hws⟩
  step with table_at_spec hX row column x hr hc as ⟨y6, h6⟩
  step as ⟨y7, h7⟩
  step as ⟨y8, h8⟩
  step as ⟨y9, h9⟩
  step with eq_eval_spec bit src hbit hsrc as ⟨y10, h10⟩
  step as ⟨y11, h11⟩
  step as ⟨r, hr'⟩
  have dd : drop 3 (drop 7 q) = drop 10 q := funext fun k => congrArg q (by omega)
  rw [Table.closing_each, hr', h11, h10, h9, h8, h7, h6, hws, h5, h4, hinp, h3, h2, h1, hc6, hi3, hi2, hi1, hi, w2, w6, ← dd]

theorem value_none (row : Slice e.E) : boolean.public.value none row ⦃ r => toL r = 0 ⦄ :=
  (WP.spec_ok _).2 toL_ZERO
theorem public_lane_spec (i : Usize) (h : i.val < 26) :
    boolean.fixed.public_lane i ⦃ r => r.val = if i.val < 9 then 8 + i.val else 32 + (i.val - 9) ⦄ := by
  unfold boolean.fixed.public_lane
  have := usize_big
  split
  · step as ⟨r, hr⟩
    rw [if_pos (by scalar_tac), hr]
  · step as ⟨j, hj⟩
    step as ⟨r, hr⟩
    rw [if_neg (by scalar_tac), hr, hj]
theorem value_some (words : Array U64 27#usize) {w : ℕ → BitVec 64} (hw : ∀ i < 27, words.val[i]!.bv = w i) (row : Slice e.E)
    (hr : Pt IsL row.val 20 q) : boolean.public.value (some words) row ⦃ r => toL r = msgAt w q ⦄ := by
  have w27 : boolean.fixed.MESSAGE_WORDS.val = 27 := by simp [global_simps]
  have w2 : boolean.fixed.PUBLIC_LONG.val = 2 := by simp [global_simps]
  have bit (i : Usize) (hi : i.val < 27) (t : ℕ → L) : (∑ b ∈ range 64, if words.val[i.val]!.val.testBit b then t b else 0) =
      ∑ b ∈ range 64, if (w i.val).getLsbD b then t b else 0 := by rw [← hw i.val hi]; rfl
  unfold boolean.public.value boolean.public.on_units boolean.public.on_units_loop
  step with upto_spec row 6#usize hr (by simp) as ⟨s, hs⟩
  step with eq_table_spec s hs (by simp) as ⟨bits, hbits⟩
  replace hbits : Pt IsL (alloc.vec.Vec.deref bits).val 64 (eqv 6 q) := by rw [deref_val]; exact hbits
  step with slice_get hr 6#usize (by simp) as ⟨c, hc⟩
  step with from_spec row 7#usize hr (by simp) as ⟨idx, hidx⟩
  replace hidx : Pt IsL idx.val 13 (drop 7 q) := hidx
  step as ⟨i, hi, _⟩
  have hi' : i.val = 26 := by omega
  rw [index_eq _ _ (by simp [hi']), bind_tc_ok]
  step with subset_spec _ _ hbits as ⟨y1, h1⟩
  step with eq_at_spec idx _ hidx (by simp) as ⟨y2, h2⟩
  step as ⟨lg, hlg⟩
  step as ⟨j, hj, _⟩
  refine WP.spec_bind (range_loop _ 26 (fun k y => toL y = ∑ i ∈ range k,
    (∑ b ∈ range 64, if (w i).getLsbD b then eqv 6 q b else 0) * eqv 13 (drop 7 q) (if i < 9 then 8 + i else 32 + (i - 9)))
    (fun y => toL y = ∑ i ∈ range 26,
    (∑ b ∈ range 64, if (w i).getLsbD b then eqv 6 q b else 0) * eqv 13 (drop 7 q) (if i < 9 then 8 + i else 32 + (i - 9)))
    _ _ (by dsimp only; omega) (by simp) (by simp [toL_ZERO]) ?_ ?_) ?_
  · intro k it it' y hk h hy
    simp only [boolean.public.on_units_loop.body, h, bind_tc_ok]
    step as ⟨z0, g0⟩
    rw [← getElem!_pos words.val k.val (by simp; omega)] at g0
    subst g0
    step with subset_spec _ _ hbits as ⟨z1, g1⟩
    step with public_lane_spec k hk as ⟨l, hl⟩
    step with eq_at_spec idx _ hidx (by simp) as ⟨z2, g2⟩
    step as ⟨z3, g3⟩
    step as ⟨z4, g4⟩
    exact ⟨z4, rfl, by rw [sum_range_succ, g4, g3, g2, g1, hy, hl, bit k (by omega)]⟩
  · intro it y h hy
    simp only [boolean.public.on_units_loop.body, h, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨y, rfl, hy⟩
  · intro y3 h3
    step as ⟨y4, h4⟩
    step as ⟨y5, h5⟩
    step as ⟨y6, h6⟩
    step as ⟨r, hr'⟩
    rw [hr', h6, h5, h4, h3, hlg, h2, h1, hc, bit i (by omega), hi', w2, msgAt, sum_range_succ _ 26, mul_sum]
    congr 1
    · refine sum_congr rfl fun k hk => ?_
      have hk := mem_range.1 hk
      rw [if_pos hk, if_pos hk, mul_comm]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), mul_comm]

end Refine.FlatRegistered.Code
