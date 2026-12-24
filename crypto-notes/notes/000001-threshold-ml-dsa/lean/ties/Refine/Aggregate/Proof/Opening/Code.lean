import Refine.Aggregate.Proof.Opening.Abs
import Rust.AggregateVerify.Funs.OuterOpening
open Aggregate.Iop.Fields Aggregate.Reader Refine.Aggregate.Field Refine.Aggregate.Math Refine.Aggregate.Math.Opening aggregate_verify.outer.opening

namespace Refine.Aggregate.Opening
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading aggregate_verify
open Refine.Aggregate.Math.Opening Refine.Aggregate.Math.Rows
open Aggregate.Iop.Fields (K E2 E4)
open Refine.Aggregate.Field (range_loop min_usize_spec two_pt_map two_idx_spec)

theorem code_shl_one (b : Usize) (h : b.val ≤ 30) : (1#usize <<< b) ⦃ r => r.val = 2 ^ b.val ⦄ := by
  have hb := System.Platform.numBits_eq
  have hp : 2 ^ b.val ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) h
  refine spec_mono (UScalar.ShiftLeft_spec 1#usize b _ (by simp only [UScalarTy.numBits]; omega) rfl) fun r hr => ?_
  rw [hr.1]
  show (1 <<< b.val) % _ = _
  rw [Nat.one_shiftLeft]
  refine Nat.mod_eq_of_lt ?_
  simp only [UScalar.size, UScalarTy.numBits]
  rcases hb with e | e <;> rw [e] <;> omega

theorem code_shl (q b : Usize) (h : b.val ≤ 30) (hq : q.val * 2 ^ b.val ≤ 2 ^ 31) :
    (q <<< b) ⦃ r => r.val = q.val * 2 ^ b.val ⦄ := by
  have hb := System.Platform.numBits_eq
  refine spec_mono (UScalar.ShiftLeft_spec q b _ (by simp only [UScalarTy.numBits]; omega) rfl) fun r hr => ?_
  rw [hr.1, Nat.shiftLeft_eq]
  refine Nat.mod_eq_of_lt ?_
  simp only [UScalar.size, UScalarTy.numBits]
  rcases hb with e | e <;> rw [e] <;> omega

theorem code_max : 2 ^ 31 < Usize.max := by scalar_tac

theorem code_getD (l : List U64) {i : ℕ} (h : i < l.length) : (wds l).getD i 0 = wd l[i] := by
  simp [wds, List.getD_eq_getElem?_getD, h]

theorem code_e2_zero : e2 (0, 0) = 0 := Field.of2_zero

theorem code_deref {α : Type} (v : Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

theorem code_lk_push (l : List U64) (x : U64) : lk (l ++ [x]) = lk l ++ [toK x] := by simp
theorem code_l2_push (l : List S2) (x : S2) : l2 (l ++ [x]) = l2 l ++ [toE2 x] := by simp

@[step] theorem index_bits_spec (len : Usize) (h : len.val ≤ 2 ^ 30) :
    index_bits len ⦃ r => r.val = Nat.clog 2 len.val ⦄ := by
  unfold index_bits index_bits_loop
  have hc : Nat.clog 2 len.val ≤ 30 := clog_le_of_le_pow h
  refine loop.spec_decr_nat (fun b => 31 - b.val) (fun b => b.val ≤ Nat.clog 2 len.val) _ _ _ ?_ (by simp)
  rintro b hb
  unfold index_bits_loop.body
  refine spec_bind (code_shl_one b (by omega)) fun i hi => ?_
  split
  · have : b.val < Nat.clog 2 len.val := (pow_lt_iff_lt_clog _ _).1 (by scalar_tac)
    step as ⟨b1, hb1⟩
    exact ⟨by omega, by omega⟩
  · exact (spec_ok _).2 (eq_clog hb (by scalar_tac))

theorem code_tensor_inner (p : Slice U64) (b : Usize) (hb : b.val < p.val.length) (t : Vec U64)
    (hl : t.val.length ≤ 2 ^ 30) :
    tensor_loop0_loop0 { start := 0#usize, «end» := t.len } p t b ⦃ t' =>
      lk t'.val = doubling (lk t.val) (Field.pt (lk p.val) b.val) (lk t.val).length ⦄ := by
  unfold tensor_loop0_loop0
  refine range_loop _ t.val.length (fun i (u : Vec U64) =>
    lk u.val = doubling (lk t.val) (Field.pt (lk p.val) b.val) i) _ _ _ (by simp) (by simp)
    (doubling_zero _ _).symm ?_ ?_
  · rintro i it it' u hi eq h
    have hu : u.val.length = t.val.length + i.val := by
      have := congrArg List.length h
      rwa [doubling_length _ _ (by simpa using hi.le), List.length_map, List.length_map] at this
    unfold tensor_loop0_loop0.body
    dsimp only; rw [eq]
    simp only [bind_tc_ok, alloc.vec.Vec.index_slice_index]
    have hi' : i.val < u.length := by show i.val < u.val.length; omega
    refine spec_bind (alloc.vec.Vec.index_usize_spec u i hi') fun s hs => ?_
    refine spec_bind (Slice.index_usize_spec p b hb) fun x hx => spec_bind (kmul_spec s x) fun y hy => ?_
    have := code_max
    refine spec_bind (alloc.vec.Vec.push_spec u y (by omega)) fun u' hu' => (spec_ok _).2 ⟨u', rfl, ?_⟩
    rw [doubling_succ _ _ (by simpa using hi), ← pt_doubling (lk t.val) (Field.pt (lk p.val) b.val) i.val
      (by simpa using hi), ← h, hu', code_lk_push, hy, hs, hx, two_pt_map _ _ _ hi',
      two_pt_map _ _ _ hb]
  · rintro it u eq h
    unfold tensor_loop0_loop0.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨u, rfl, by rw [h, List.length_map]⟩

theorem code_tensor_outer (p : Slice U64) (n : Usize) (hn : n.val ≤ p.val.length) (h30 : n.val ≤ 30)
    (t : Vec U64) (c) (ht : lk t.val = [c]) :
    tensor_loop0 { start := 0#usize, «end» := n } p t ⦃ t' => lk t'.val = tensorL c (lk p.val) n.val ⦄ := by
  unfold tensor_loop0
  refine range_loop _ n.val (fun b (u : Vec U64) => lk u.val = tensorL c (lk p.val) b) _ _ _ rfl (by simp) ht ?_ ?_
  · rintro b it it' u hb eq h
    have hu : u.val.length = 2 ^ b.val := by simpa using congrArg List.length h
    have hp : 2 ^ b.val ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (by omega)
    unfold tensor_loop0.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    refine spec_bind (code_tensor_inner p b (by omega) u (by omega)) fun u' hu' => (spec_ok _).2 ⟨u', rfl, ?_⟩
    rw [hu', h, tensorL]
  · rintro it u eq h
    unfold tensor_loop0.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨u, rfl, h⟩

@[step] theorem tensor_spec (p : Slice U64) (bits : Usize) (h : bits.val ≤ 30) :
    outer.opening.tensor p bits ⦃ t => lk t.val = Opening.tensor (lk p.val) bits.val ⦄ := by
  unfold outer.opening.tensor
  have := code_max
  refine spec_bind (code_shl_one bits h) fun i _ => ?_
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by simp [alloc.vec.Vec.with_capacity]; omega)) fun t1 ht1 => ?_
  refine spec_bind (min_usize_spec _ _) fun n hn => ?_
  have hn : n.val = min bits.val p.val.length := by simpa using hn
  refine spec_mono (code_tensor_outer p n (by omega) (by omega) t1 1 ?_) fun t ht => ?_
  · rw [ht1]
    have e : toK 1#u64 = 1 := Field.word_one'
    simp [alloc.vec.Vec.with_capacity, e]
  · rw [ht, hn, Opening.tensor, List.length_map]

@[step] theorem encoded_spec (a : Slice S2) (f : Slice U64) (ha : a.val.length ≤ 2 ^ 30)
    (hf : lowBits a.val.length ≤ f.val.length) :
    outer.opening.encoded a f ⦃ z => toE2 z = Opening.encoded (l2 a.val) (lk f.val) ⦄ := by
  unfold outer.opening.encoded
  have := code_max
  have hA : a.len.val = a.val.length := by simp
  have hlow := (lowBits_le a.val.length).2
  have hbl := blocks_le a.val.length
  refine spec_bind (index_bits_spec _ (by omega)) fun i1 h1 => spec_bind (min_usize_spec _ _) fun low hl => ?_
  have hl : low.val = lowBits a.val.length := by rw [hl, h1, hA]; rfl
  refine spec_bind (code_shl_one low (by omega)) fun i3 h3 => ?_
  refine spec_bind (core.num.Usize.div_ceil_spec _ i3 (by rw [h3]; positivity)) fun bl hb => ?_
  have hb : bl.val = Opening.blocks a.val.length := by rw [hb, h3, hA, hl]; rfl
  refine spec_bind (tensor_spec f low (by omega)) fun nr hnr => ?_
  step as ⟨s, hs⟩
  refine spec_bind (index_bits_spec bl (by omega)) fun i4 h4 => ?_
  have h4' : i4.val ≤ 30 := by rw [h4]; exact clog_le_of_le_pow (by omega)
  refine spec_bind (tensor_spec s i4 h4') fun fr hfr => ?_
  have en : lk nr.val = near (l2 a.val).length (lk f.val) := by rw [hnr, hl, near, List.length_map]
  have ef : lk fr.val = far (l2 a.val).length (lk f.val) := by
    rw [hfr, h4, hb, hs, far, List.length_map, ← hl]
    exact congrArg (Opening.tensor · _) List.map_drop
  step as ⟨w, hw, hw0⟩
  refine spec_bind (min_usize_spec _ _) fun n hn => ?_
  have hn : n.val = min (Opening.blocks a.val.length) fr.val.length := by rw [hn, hb]; simp
  unfold encoded_loop
  refine spec_bind (range_loop _ n.val (fun q w => W2Ok w ∧ toW2 w = encodedTo (l2 a.val) (lk f.val) q)
    (fun w => W2Ok w ∧ toW2 w = encodedTo (l2 a.val) (lk f.val) n.val) _ _ rfl (by simp) ⟨hw, hw0⟩ ?_ ?_) fun w h => ?_
  · rintro q it it' w hq eq ⟨g1, g2⟩
    have hqa : q.val * 2 ^ low.val < a.val.length := by rw [hl]; exact (lt_blocks_iff _ _).1 (by omega)
    have hp : 2 ^ low.val ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
    unfold encoded_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok, alloc.vec.Vec.index_slice_index]
    refine spec_bind (code_shl q low (by omega) (by omega)) fun fm hfm => ?_
    refine spec_bind (code_shl_one low (by omega)) fun j1 hj1 => ?_
    step as ⟨j2, hj2⟩
    refine spec_bind (min_usize_spec _ _) fun j3 hj3 => ?_
    rw [hA] at hj3
    step as ⟨blk, hblk⟩
    refine spec_bind (two_dot_k_spec _ _) fun d hd => ?_
    have hqf : q.val < fr.length := by show q.val < fr.val.length; omega
    refine spec_bind (alloc.vec.Vec.index_usize_spec fr q hqf) fun k hk => ?_
    refine spec_bind (Wide2_add_mul_k_spec w d k g1) fun w' hw' => (spec_ok _).2 ⟨w', rfl, hw'.1, ?_⟩
    have eb : l2 blk.val = block (l2 a.val) (lowBits (l2 a.val).length) q.val := by
      rw [hblk, block, List.length_map, ← hl, hj3, hj2, hfm, hj1, List.slice]
      exact List.map_take.trans (congrArg _ List.map_drop)
    rw [hw'.2, g2, encodedTo_succ, ← en, ← ef, ← eb, hd, code_deref, hk, two_pt_map _ _ _ hqf, dotK, List.map_map]
    rfl
  · rintro it w eq h
    unfold encoded_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨w, rfl, h⟩
  · refine spec_mono (Wide2_reduce_spec w h.1) fun z hz => ?_
    rw [hz, h.2, hn, Opening.encoded, ← ef, List.length_map, List.length_map]

@[step] theorem over_spec (o : Slice S2) (f : Slice U64) (ho : o.val.length ≤ 2 ^ 30)
    (hf : lowBits o.val.length ≤ f.val.length) (h0 : 0 < f.val.length) :
    «over» o f ⦃ z => toE2 z = overL (l2 o.val) (lk f.val) ⦄ := by
  unfold «over»
  refine spec_bind (encoded_spec o f ho hf) fun s hs => ?_
  refine spec_bind (Usize.sub_spec (x := f.len) (y := 1#usize) (by simp; omega)) fun i hi => ?_
  have hi : i.val = f.val.length - 1 := by simpa using hi.1
  refine spec_bind (Slice.index_usize_spec f i (by show i.val < f.val.length; omega)) fun k hk => ?_
  refine spec_mono (S2_mul_k_spec s k) fun z hz => ?_
  rw [hz, hs, overL, List.length_map, ← hi, two_pt_map _ _ _ (by omega), hk]

@[step] theorem row_factors_spec (x : U64) (n : Usize) (h : n.val ≤ 2 ^ 30) :
    row_factors x n ⦃ v => lk v.val = sbList (Fields.cm x.val) (n.val + 1) ⦄ := by
  unfold row_factors
  refine spec_bind (omega_spec x) fun p hp => ?_
  have := code_max
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  unfold row_factors_loop
  refine range_loop _ (n.val + 1) (fun j (s : U64 × Vec U64) => toK s.1 = sb (Fields.cm x.val) j ∧ lk s.2.val = sbList (Fields.cm x.val) j)
    _ _ _ hi1 (by simp) ⟨hp, by simp [alloc.vec.Vec.with_capacity, sbList_zero]⟩ ?_ ?_
  · rintro j it it' ⟨s, out⟩ hj eq ⟨h1, h2⟩
    dsimp only at h1 h2
    have hu : out.val.length = j.val := by simpa using congrArg List.length h2
    unfold row_factors_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    refine spec_bind (alloc.vec.Vec.push_spec out s (by omega)) fun o1 ho1 => ?_
    refine spec_bind (kmul_spec s s) fun k hk => ?_
    simp only [lift, bind_tc_ok]
    refine (spec_ok _).2 ⟨(s ^^^ k, o1), rfl, ?_, ?_⟩
    · show toK (s ^^^ k) = _
      rw [toK_xor, hk, h1, sb_succ_mul]
    · show lk o1.val = _
      rw [ho1, code_lk_push, h2, sbList_succ, h1]
  · rintro it ⟨s, out⟩ eq ⟨h1, h2⟩
    unfold row_factors_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨out, rfl, h2⟩

@[step] theorem factors_spec (z : S2) (n : Usize) (h : n.val ≤ 2 ^ 30) :
    factors z n ⦃ v => l2 v.val = sbList (toE2 z) (n.val + 1) ⦄ := by
  unfold factors
  have := code_max
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  unfold factors_loop
  refine range_loop _ (n.val + 1) (fun j (s : S2 × Vec S2) => toE2 s.1 = sb (toE2 z) j ∧ l2 s.2.val = sbList (toE2 z) j)
    _ _ _ hi1 (by simp) ⟨rfl, by simp [alloc.vec.Vec.with_capacity, sbList_zero]⟩ ?_ ?_
  · rintro j it it' ⟨s, out⟩ hj eq ⟨h1, h2⟩
    dsimp only at h1 h2
    have hu : out.val.length = j.val := by simpa using congrArg List.length h2
    unfold factors_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    refine spec_bind (alloc.vec.Vec.push_spec out s (by omega)) fun o1 ho1 => ?_
    refine spec_bind (S2_sq_spec s) fun k hk => spec_bind (S2_add_spec k s) fun s2 hs2 => ?_
    refine (spec_ok _).2 ⟨(s2, o1), rfl, ?_, ?_⟩
    · show toE2 s2 = _
      rw [hs2, hk, h1, sb_succ, sq]
    · show l2 o1.val = _
      rw [ho1, code_l2_push, h2, sbList_succ, h1]
  · rintro it ⟨s, out⟩ eq ⟨h1, h2⟩
    unfold factors_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨out, rfl, h2⟩

theorem code_over_at_inner (p : Slice S2) (b : Usize) (hb : b.val < p.val.length) (t : Vec S2)
    (hl : t.val.length ≤ 2 ^ 30) :
    over_at_loop0_loop0 { start := 0#usize, «end» := t.len } p t b ⦃ t' =>
      l2 t'.val = doubling (l2 t.val) (Field.pt (l2 p.val) b.val) (l2 t.val).length ⦄ := by
  unfold over_at_loop0_loop0
  refine range_loop _ t.val.length (fun i (u : Vec S2) =>
    l2 u.val = doubling (l2 t.val) (Field.pt (l2 p.val) b.val) i) _ _ _ (by simp) (by simp)
    (doubling_zero _ _).symm ?_ ?_
  · rintro i it it' u hi eq h
    have hu : u.val.length = t.val.length + i.val := by
      have := congrArg List.length h
      rwa [doubling_length _ _ (by simpa using hi.le), List.length_map, List.length_map] at this
    unfold over_at_loop0_loop0.body
    dsimp only; rw [eq]
    simp only [bind_tc_ok, alloc.vec.Vec.index_slice_index]
    have hi' : i.val < u.length := by show i.val < u.val.length; omega
    refine spec_bind (alloc.vec.Vec.index_usize_spec u i hi') fun s hs => ?_
    refine spec_bind (Slice.index_usize_spec p b hb) fun x hx => spec_bind (S2_mul_spec s x) fun y hy => ?_
    have := code_max
    refine spec_bind (alloc.vec.Vec.push_spec u y (by omega)) fun u' hu' => (spec_ok _).2 ⟨u', rfl, ?_⟩
    rw [doubling_succ _ _ (by simpa using hi), ← pt_doubling (l2 t.val) (Field.pt (l2 p.val) b.val) i.val
      (by simpa using hi), ← h, hu', code_l2_push, hy, hs, hx, two_pt_map _ _ _ hi',
      two_pt_map _ _ _ hb]
  · rintro it u eq h
    unfold over_at_loop0_loop0.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨u, rfl, by rw [h, List.length_map]⟩

theorem code_over_at_outer (p : Slice S2) (n : Usize) (hn : n.val ≤ p.val.length) (h30 : n.val ≤ 30)
    (t : Vec S2) (c) (ht : l2 t.val = [c]) :
    over_at_loop0 { start := 0#usize, «end» := n } p t ⦃ t' => l2 t'.val = tensorL c (l2 p.val) n.val ⦄ := by
  unfold over_at_loop0
  refine range_loop _ n.val (fun b (u : Vec S2) => l2 u.val = tensorL c (l2 p.val) b) _ _ _ rfl (by simp) ht ?_ ?_
  · rintro b it it' u hb eq h
    have hu : u.val.length = 2 ^ b.val := by simpa using congrArg List.length h
    have hp : 2 ^ b.val ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (by omega)
    unfold over_at_loop0.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    refine spec_bind (code_over_at_inner p b (by omega) u (by omega)) fun u' hu' => (spec_ok _).2 ⟨u', rfl, ?_⟩
    rw [hu', h, tensorL]
  · rintro it u eq h
    unfold over_at_loop0.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨u, rfl, h⟩

@[step] theorem over_at_spec (o s : Slice S2) (ho : o.val.length ≤ 2 ^ 30) (h0 : 0 < s.val.length) :
    over_at o s ⦃ z => toE2 z = overAt (l2 o.val) (l2 s.val) ⦄ := by
  unfold over_at
  have := code_max
  have hc : Nat.clog 2 o.val.length ≤ 30 := clog_le_of_le_pow ho
  refine spec_bind (index_bits_spec _ (by simpa using ho)) fun bits hb => ?_
  have hb : bits.val = Nat.clog 2 o.val.length := by simpa using hb
  refine spec_bind (code_shl_one bits (by omega)) fun i1 _ => ?_
  step as ⟨i3, hi3⟩
  step as ⟨c, hc'⟩
  have hi3 : i3.val = s.val.length - 1 := by simpa using hi3
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by simp [alloc.vec.Vec.with_capacity]; omega)) fun t1 ht1 => ?_
  refine spec_bind (min_usize_spec _ _) fun n hn => ?_
  have hn : n.val = min bits.val s.val.length := by simpa using hn
  refine spec_bind (code_over_at_outer s n (by omega) (by omega) t1 (toE2 c) ?_) fun t ht => ?_
  · rw [ht1]; simp [alloc.vec.Vec.with_capacity]
  · refine spec_mono (two_dot_spec _ _) fun z hz => ?_
    rw [hz, code_deref, overAt, List.length_map, List.length_map, ← hb, ← hn, ← hi3, two_pt_map _ _ _ (by omega), ← hc', ← ht]

@[step] theorem squared_spec (y : S2) (c : Usize) :
    squared y c ⦃ z => toE2 z = toE2 y ^ 2 ^ c.val ⦄ := by
  unfold squared squared_loop
  refine range_loop _ c.val (fun i r => toE2 r = toE2 y ^ 2 ^ i) _ _ _ rfl (by simp) (by simp) ?_ ?_
  · rintro i it it' s hi eq h
    unfold squared_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    refine spec_bind (S2_sq_spec s) fun s' h' => (spec_ok _).2 ⟨s', rfl, ?_⟩
    rw [h', h, Field.pow_two_pow_succ]
  · rintro it s eq h
    unfold squared_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, h⟩

@[step] theorem push_elements_spec (out : Vec S2) (row : Slice U64)
    (h : out.val.length + row.val.length / 2 ≤ Usize.max) :
    push_elements out row ⦃ v => l2 v.val = l2 out.val ++ elems (wds row.val) ⦄ := by
  unfold push_elements push_elements_loop
  step as ⟨n, hn⟩
  have hn : n.val = row.val.length / 2 := by simpa using hn
  have hr : row.val.length ≤ Usize.max := by scalar_tac
  refine range_loop _ n.val (fun j (v : Vec S2) => l2 v.val = l2 out.val ++ (List.range j).map fun j =>
    e2 ((wds row.val).getD (2 * j) 0, (wds row.val).getD (2 * j + 1) 0)) _ _ _ rfl (by simp) (by simp) ?_ ?_
  · rintro j it it' v hj eq hv
    have hu : v.val.length = out.val.length + j.val := by simpa using congrArg List.length hv
    unfold push_elements_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨x, hx⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨y, hy⟩
    refine spec_bind (alloc.vec.Vec.push_spec v _ (by omega)) fun v' hv' => (spec_ok _).2 ⟨v', rfl, ?_⟩
    rw [hv', code_l2_push, hv, List.range_succ, List.map_append, List.append_assoc, List.map_singleton,
      ← hi2, ← hi3, hi2, ← hi, code_getD _ (by omega), code_getD _ (by omega), ← hx, ← hy]
    rfl
  · rintro it v eq hv
    unfold push_elements_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, by rw [hv, hn, elems, wds_length]⟩

@[step] theorem row_elements_spec (row : Slice U64) (first : Bool) :
    row_elements row first ⦃ v => ∀ cols i, (first = true ↔ i = 0) → (i = 0 → row.val.length = cols) →
      (i ≠ 0 → 2 ∣ row.val.length) → pt (l2 v.val) = rowAt cols i (wds row.val) ⦄ := by
  unfold row_elements
  have hr : row.val.length ≤ Usize.max := by scalar_tac
  dsimp only
  split
  · rename_i hf
    unfold row_elements_loop
    refine range_loop _ row.val.length (fun j (v : Vec S2) => l2 v.val = (List.range j).map fun j =>
      algebraMap K E2 (Fields.word ((wds row.val).getD j 0))) _ _ _ (by simp) (by simp)
      (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
    · rintro j it it' v hj eq hv
      have hu : v.val.length = j.val := by simpa using congrArg List.length hv
      unfold row_elements_loop.body
      dsimp only; rw [eq]; simp only [bind_tc_ok]
      step as ⟨x, hx⟩
      refine spec_bind (alloc.vec.Vec.push_spec v _ (by omega)) fun v' hv' => (spec_ok _).2 ⟨v', rfl, ?_⟩
      rw [hv', code_l2_push, hv, List.range_succ, List.map_append, List.map_singleton,
        code_getD _ hj, ← hx, ← Field.of2_k]
      rfl
    · rintro it v eq hv
      unfold row_elements_loop.body
      dsimp only; rw [eq]; simp only [bind_tc_ok]
      refine (spec_ok _).2 ⟨v, rfl, fun cols i h1 h2 _ => funext fun j => ?_⟩
      have hi := h1.1 hf
      rw [hv, rowAt, if_pos hi, ← h2 hi, pt, List.getD_eq_getElem?_getD]
      by_cases hj : j < row.val.length <;> simp [hj]
  · rename_i hf
    refine spec_mono (push_elements_spec _ row (by simp [alloc.vec.Vec.with_capacity]; omega))
      fun v hv cols i h1 _ h3 => funext fun j => ?_
    have hi : i ≠ 0 := fun e => hf (h1.2 e)
    obtain ⟨m, hm⟩ := h3 hi
    have hv : l2 v.val = elems (wds row.val) := by rw [hv]; simp [alloc.vec.Vec.with_capacity]
    rw [hv, rowAt, if_neg hi, pt, elems, wds_length, List.getD_eq_getElem?_getD]
    by_cases hj : j < row.val.length / 2
    · simp [hj]
    · rw [List.getD_eq_default _ _ (by rw [wds_length]; omega), List.getD_eq_default _ _ (by rw [wds_length]; omega),
        code_e2_zero]
      simp [hj]

end Refine.Aggregate.Opening
