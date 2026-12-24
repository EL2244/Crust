import Refine.SeedEngine.Proof.Tree.Base
/-! # Chains of squares and products -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Finset

namespace Ladder
theorem place_spec (list : Slice U32) (w : U32) : link.powers.place list w ⦃ r => r.val ≤ list.val.length ∧
    (∀ j < r.val, list.val[j]! ≠ w) ∧ (r.val < list.val.length → list.val[r.val]! = w) ⦄ := by
  unfold link.powers.place link.powers.place_loop
  refine loop.spec_decr_nat (fun a : Usize => list.val.length - a.val)
    (fun a => a.val ≤ list.val.length ∧ ∀ j < a.val, list.val[j]! ≠ w) _ _ _ ?_ ⟨by simp, by simp⟩
  rintro a ⟨h1, h2⟩
  have hm := list.property
  unfold link.powers.place_loop.body
  dsimp only
  split
  · have ha : a.val < list.val.length := by scalar_tac
    step as ⟨x, hx⟩
    have hx' : list.val[a.val]! = x := by rw [hx]; simp_lists
    split
    · rename_i ne
      step as ⟨b, hb⟩
      refine ⟨by omega, fun j hj => ?_, by omega⟩
      by_cases c : j = a.val
      · subst c; rw [hx']; simpa using ne
      · exact h2 j (by omega)
    · rename_i ne
      exact (spec_ok _).2 ⟨h1, h2, fun _ => by rw [hx']; exact UScalar.eq_of_val_eq (by simpa using ne)⟩
  · exact (spec_ok _).2 ⟨h1, h2, fun c => by scalar_tac⟩

theorem next_i32_some (r : core.ops.range.Range I32) (h : r.start.val < r.end.val) :
    ∃ s : I32, s.val = r.start.val + 1 ∧
      core.iter.range.IteratorRange.next core.iter.range.StepI32 r = ok (some r.start, ⟨s, r.end⟩) := by
  have h2 : r.start.val + (1#usize : Usize).val ≤ IScalar.max .I32 := by
    have := r.end.hBounds; simp only [IScalar.max, IScalarTy.numBits] at *; scalar_tac
  refine ⟨IScalar.ofIntCore (r.start.val + (1#usize : Usize).val) (by scalar_tac), by simp, ?_⟩
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepI32, core.iter.range.IScalarStep,
    core.cmp.PartialOrdI32, core.clone.CloneI32, liftFun2, liftFun1, bind_tc_ok, core.cmp.impls.PartialOrdI32.lt,
    core.clone.impls.CloneI32.clone, core.iter.range.IScalarStep.forward_checked, dif_pos h2]
  simp [h]
theorem next_i32_none (r : core.ops.range.Range I32) (h : ¬ r.start.val < r.end.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepI32 r = ok (none, r) := by
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepI32, core.iter.range.IScalarStep,
    core.cmp.PartialOrdI32, core.clone.CloneI32, liftFun2, liftFun1, bind_tc_ok, core.cmp.impls.PartialOrdI32.lt]
  simp [h]
theorem multiple_spec (w : U32) : core.num.U32.is_multiple_of w 2#u32 ⦃ b => (b = true ↔ w.val % 2 = 0) ⦄ := by
  simp [core.num.U32.is_multiple_of, UScalar.is_multiple_of]
theorem ones_spec (v : U32) : core.num.U32.count_ones v ⦃ r => (v.val = 0 → r.val = 0) ⦄ := by
  simp only [core.num.U32.count_ones, spec_ok]
  intro h; rw [h]; rfl

theorem part_loop_spec (w low : U32) (h : 1 ≤ low.val ∧ low.val < w.val) :
    link.powers.part_loop ⟨2#i32, 12#i32⟩ w low ⦃ r => 1 ≤ r.val ∧ r.val < w.val ⦄ := by
  unfold link.powers.part_loop
  refine loop.spec_decr_nat (fun x : core.ops.range.Range I32 × U32 => (12 - x.1.start.val).toNat)
    (fun x => x.1.end.val = 12 ∧ 2 ≤ x.1.start.val ∧ 1 ≤ x.2.val ∧ x.2.val < w.val) _ _ _ ?_ ⟨rfl, by simp, h⟩
  rintro ⟨it, x⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3 ⊢
  unfold link.powers.part_loop.body
  by_cases c : it.start.val < it.end.val
  · obtain ⟨s, hs, e⟩ := next_i32_some it c
    simp only [e, bind_tc_ok]
    have keep (y : U32) (hy : 1 ≤ y.val ∧ y.val < w.val) : it.end.val = 12 ∧ 2 ≤ s.val ∧ 1 ≤ y.val ∧ y.val < w.val ∧
        (12 - s.val).toNat < (12 - it.start.val).toNat := ⟨h1, by omega, hy.1, hy.2, by omega⟩
    step as ⟨i, hi⟩
    have hi : i.val = 2 ^ it.start.toNat := by
      rw [hi, Nat.shiftLeft_eq, one_mul]
      refine Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) (show _ < 32 by scalar_tac)) ?_)
      simp [U32.size, U32.numBits]
    have hp := Nat.two_pow_pos it.start.toNat
    step as ⟨m, hm⟩
    step as ⟨v, hv⟩
    step with multiple_spec as ⟨b, hb⟩
    split
    · exact (spec_ok _).2 (keep x h3)
    · step as ⟨t, ht⟩
      split
      · rename_i tv
        step with ones_spec as ⟨n, hn⟩
        split
        · rename_i big
          have v0 : v.val ≠ 0 := fun z => by have := hn z; scalar_tac
          refine (spec_ok _).2 (keep v ⟨by omega, ?_⟩)
          rw [← tv, ht, Nat.shiftRight_eq_div_pow]
          exact Nat.div_lt_self (by omega) (Nat.one_lt_two_pow (by scalar_tac))
        · exact (spec_ok _).2 (keep x h3)
      · exact (spec_ok _).2 (keep x h3)
  · simp only [next_i32_none it c, bind_tc_ok]
    exact (spec_ok _).2 h3

theorem part_spec (w : U32) (h : 2 ≤ w.val) : link.powers.part w ⦃ r => 1 ≤ r.val ∧ r.val < w.val ⦄ := by
  unfold link.powers.part
  step with multiple_spec as ⟨b, hb⟩
  split
  · step as ⟨l, hl⟩
    exact part_loop_spec w l (by omega)
  · rename_i odd
    have odd : w.val % 2 ≠ 0 := fun c => odd (hb.2 c)
    have lt : w.val < 2 ^ 32 := w.hBounds
    have lg : Nat.log 2 w.val < 32 := Nat.log_lt_of_lt_pow (by omega) lt
    have z : (core.num.U32.leading_zeros w).val = 32 - Nat.log 2 w.val - 1 := by
      have ne : w.bv ≠ 0 := fun c => by have : w.val = 0 := congrArg BitVec.toNat c; omega
      show (BitVec.ofNat 32 (BitVec.leadingZeros w.bv)).toNat = _
      rw [BitVec.leadingZeros, if_neg ne, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by show 32 - Nat.log 2 w.val - 1 < _; omega)
    generalize core.num.U32.leading_zeros w = lz at z
    simp only [Std.lift, bind_tc_ok, bind_assoc_eq]
    step as ⟨i, hi⟩
    have hi : i.val = Nat.log 2 w.val := by omega
    step as ⟨p, hp⟩
    have hp : p.val = 2 ^ Nat.log 2 w.val := by
      rw [hp, hi, Nat.shiftLeft_eq, one_mul]
      refine Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) lg) ?_)
      simp [U32.size, U32.numBits]
    have le : 2 ^ Nat.log 2 w.val ≤ w.val := Nat.pow_log_le_self 2 (by omega)
    have pos : 0 < Nat.log 2 w.val := Nat.log_pos (by norm_num) h
    have ev : 2 ^ Nat.log 2 w.val % 2 = 0 := by
      rw [show Nat.log 2 w.val = Nat.log 2 w.val - 1 + 1 by omega, pow_succ]; omega
    have := Nat.two_pow_pos (Nat.log 2 w.val)
    step as ⟨l, hl⟩
    exact part_loop_spec w l (by omega)

/-- The steps and their exponents, which do not repeat. -/
structure Steps (st : List (Usize × Usize)) (ex : List U32) : Prop where
  start : (nats ex)[0]! = 1
  count : ex.length = st.length + 1
  steps : ∀ i (h : i < st.length), st[i].1.val ≤ i ∧ st[i].2.val ≤ i ∧
    (nats ex)[i + 1]! = (nats ex)[st[i].1.val]! + (nats ex)[st[i].2.val]!
  nodup : ex.Nodup

theorem nats_get {ty} (l : List (UScalar ty)) (i : ℕ) : (nats l)[i]! = (l[i]!).val := by
  by_cases h : i < l.length
  · simp [nats, h]
  · simp [nats, h]
theorem nodup_length {l : List U32} (h : l.Nodup) : l.length ≤ 2 ^ 32 := by
  have n : (nats l).Nodup := h.map fun a b e => UScalar.eq_of_val_eq e
  have := n.length_le_of_subset (l₂ := List.range (2 ^ 32)) fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact List.mem_range.2 y.hBounds
  simpa using this
theorem big_usize (W : Words64) : Usize.max = 2 ^ 64 - 1 := by
  simp [Usize.max, Usize.numBits, UScalarTy.numBits, show System.Platform.numBits = 64 from W]

theorem reach_spec (W : Words64) (w : U32) (c : link.powers.Chain) (h1 : 1 ≤ w.val) (h : Steps c.steps.val c.exponents.val) :
    link.powers.Chain.reach c w ⦃ r c' => Steps c'.steps.val c'.exponents.val ∧ c'.rows = c.rows ∧
      (∃ more, c'.exponents.val = c.exponents.val ++ more ∧ ∀ x ∈ more, x.val ≤ w.val) ∧
      r.val < c'.exponents.val.length ∧ c'.exponents.val[r.val]! = w ⦄ := by
  induction hw : w.val using Nat.strong_induction_on generalizing w c with
  | _ n ih =>
  subst hw
  rw [link.powers.Chain.reach]
  step with place_spec as ⟨f, f1, f2, f3⟩
  simp only [deref_val] at f1 f2 f3
  split
  · have : f.val < c.exponents.val.length := by scalar_tac
    exact (spec_ok _).2 ⟨h, rfl, ⟨[], by simp, by simp⟩, this, f3 this⟩
  · have fe : f.val = c.exponents.val.length := by scalar_tac
    have absent : w ∉ c.exponents.val := fun m => by
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem m
      exact f2 j (by omega) (by rw [← e]; simp_lists)
    have h2 : 2 ≤ w.val := by
      have := f2 0 (by have := h.count; omega)
      have s := h.start
      rw [nats_get] at s
      by_contra c
      exact this (UScalar.eq_of_val_eq (by omega))
    step with part_spec w h2 as ⟨low, l1, l2⟩
    step with ih low.val l2 low c l1 h rfl as ⟨a, c1, s1, r1, m1, e1, b1, a1, a2⟩
    step as ⟨hi, hhi⟩
    step with ih hi.val (by omega) hi c1 (by omega) s1 rfl as ⟨b, c2, s2, r2, m2, e2, b2, a3, a4⟩
    have big := big_usize W
    have len := nodup_length s2.nodup
    have cnt := s2.count
    step as ⟨v, hv⟩
    step as ⟨v1, hv1⟩
    step as ⟨r, hr⟩
    have hr : r.val = c2.exponents.val.length := by simp [hv1] at hr; omega
    have la : a.val < c2.exponents.val.length := by rw [e2, List.length_append]; omega
    have ga : c2.exponents.val[a.val]! = low := by rw [e2, ← a2]; simp_lists
    have old (j : ℕ) (hj : j < c2.exponents.val.length) : (nats (c2.exponents.val ++ [w]))[j]! = (nats c2.exponents.val)[j]! := by
      rw [nats_get, nats_get]; simp_lists
    refine ⟨⟨?_, ?_, fun i hi' => ?_, ?_⟩, r2.trans r1, ⟨m1 ++ m2 ++ [w], by simp [hv1, e2, e1], fun x hx => ?_⟩, ?_, ?_⟩
    · rw [hv1, old 0 (by omega)]; exact s2.start
    · simp [hv, hv1, cnt]
    · simp only [hv, hv1] at hi' ⊢
      by_cases c : i < c2.steps.val.length
      · obtain ⟨p1, p2, p3⟩ := s2.steps i c
        rw [List.getElem_append_left c, old _ (by omega), old _ (by omega), old _ (by omega)]
        exact ⟨p1, p2, p3⟩
      · obtain rfl : i = c2.steps.val.length := by simp at hi'; omega
        rw [List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        rw [old _ la, old _ a3, nats_get, nats_get, nats_get, ga, a4, ← cnt]
        refine ⟨by omega, by omega, ?_⟩
        have : (c2.exponents.val ++ [w])[c2.exponents.val.length]! = w := by simp
        rw [this]; omega
    · rw [hv1, List.nodup_append]
      refine ⟨s2.nodup, by simp, fun x hx y hy => ?_⟩
      obtain rfl : y = w := by simpa using hy
      rintro rfl
      rw [e2, e1, List.mem_append, List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · exact absent hx
      · have := b1 _ hx; omega
      · have := b2 _ hx; omega
    · rw [List.mem_append, List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · have := b1 _ hx; omega
      · have := b2 _ hx; omega
      · obtain rfl : x = w := by simpa using hx
        exact le_rfl
    · simp [hv1, hr]
    · simp [hv1, hr]

theorem newChain_spec (W : Words64) (w : Slice U32) : link.powers.Chain.new w ⦃ c => Reaches c (nats w.val) ⦄ := by
  unfold link.powers.Chain.new link.powers.Chain.new_loop
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec (Usize × Usize) × alloc.vec.Vec U32 × alloc.vec.Vec (Option Usize)) =>
      Reaches ⟨s.1, s.2.1, s.2.2⟩ ((nats w.val).take k) ∧ s.2.1.val.Nodup)
    (fun s => Reaches ⟨s.1, s.2.1, s.2.2⟩ (nats w.val)) _ _ _ (by simp) ?_ ?_ ?_) ?_
  · refine ⟨⟨by simp [alloc.slice.Slice.into_vec, nats, Array.make], by simp [alloc.slice.Slice.into_vec, Array.make],
      fun i h => by simp at h, by simp, fun i h => by simp at h⟩, by simp [alloc.slice.Slice.into_vec, Array.make]⟩
  · rintro i it it' ⟨st, ex, ro⟩ hi e ⟨h, nd⟩
    have hi : i.val < w.val.length := by simpa using hi
    have hm := w.property
    have lr : ro.val.length = i.val := by have := h.length; simp at this; omega
    have tk : (nats w.val).take (i.val + 1) = (nats w.val).take i.val ++ [(w.val[i.val]!).val] := by
      rw [List.take_add_one, ← nats_get]; simp [hi]
    have lt : ((nats w.val).take i.val).length = i.val := by simp; omega
    have more (c : link.powers.Chain) (o : Option Usize) (v : alloc.vec.Vec (Option Usize)) (s : Steps c.steps.val c.exponents.val)
        (hv : v.val = ro.val ++ [o]) (m) (em : c.exponents.val = ex.val ++ m)
        (ho : match o with
          | none => (w.val[i.val]!).val = 0
          | some r => (w.val[i.val]!).val ≠ 0 ∧ r.val < c.exponents.val.length ∧ c.exponents.val[r.val]! = w.val[i.val]!) :
        Reaches ⟨c.steps, c.exponents, v⟩ ((nats w.val).take (i.val + 1)) ∧ c.exponents.val.Nodup := by
      refine ⟨⟨s.start, s.count, s.steps, by simp [hv, lr]; omega, fun j hj => ?_⟩, s.nodup⟩
      rw [tk] at hj ⊢
      simp only [hv]
      by_cases c' : j < i.val
      · have := h.rows j (by omega)
        rw [getElem!_pos (ro.val ++ [o]) j (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos ro.val j (by omega),
          getElem!_pos (_ ++ [_]) j hj, List.getElem_append_left (by omega), ← getElem!_pos _ j (by omega)]
        dsimp only at this
        split <;> rename_i eq <;> rw [eq] at this
        · exact this
        · obtain ⟨p1, p2, p3⟩ := this
          refine ⟨p1, by rw [em, List.length_append]; omega, ?_⟩
          rw [← p3, nats_get, nats_get, em]; simp_lists
      · obtain rfl : j = i.val := by simp at hj; omega
        rw [getElem!_pos (ro.val ++ [o]) _ (by simp; omega), List.getElem_append_right (by omega),
          getElem!_pos (_ ++ [_]) _ hj, List.getElem_append_right (by omega)]
        simp only [lr, lt, Nat.sub_self, List.getElem_cons_zero]
        cases o with
        | none => exact ho
        | some r => exact ⟨ho.1, ho.2.1, by rw [nats_get, ho.2.2]⟩
    have s : Steps st.val ex.val := ⟨h.start, h.count, h.steps, nd⟩
    simp only [link.powers.Chain.new_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    have hx' : w.val[i.val]! = x := by rw [hx]; simp_lists
    split
    · rename_i z
      simp only [bind_tc_ok]
      step as ⟨v, hv⟩
      exact ⟨_, rfl, more ⟨st, ex, ro⟩ none v s hv [] (by simp) (by rw [hx', z]; rfl)⟩
    · rename_i z
      have z : x.val ≠ 0 := fun c => z (UScalar.eq_of_val_eq c)
      simp only [bind_assoc_eq]
      step as ⟨y, hy⟩
      obtain rfl : y = x := by rw [hx, hy]
      refine spec_bind (reach_spec W y ⟨st, ex, ro⟩ (by omega) s) ?_
      rintro ⟨r, c⟩ ⟨s1, r1, ⟨m, em, -⟩, a1, a2⟩
      simp only [uncurry_apply_pair, bind_tc_ok]
      have : c.rows.val.length = i.val := by rw [r1]; exact lr
      step as ⟨v, hv⟩
      exact ⟨_, rfl, more c (some r) v s1 (by rw [hv, r1]) m em ⟨by rwa [hx'], a1, by rw [a2, hx']⟩⟩
  · rintro it it' ⟨st, ex, ro⟩ e ⟨h, -⟩
    simp only [link.powers.Chain.new_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp)] at h
  · rintro ⟨st, ex, ro⟩ h
    exact (spec_ok _).2 h

theorem roomChain_spec (c : link.powers.Chain) : link.powers.Chain.room c ⦃ r =>
    r.val.length = c.exponents.val.length ∧ ∀ i < r.val.length, ∀ a < 64, SeedEngine.cell r.val i a = 0 ⦄ := by
  unfold link.powers.Chain.room
  have cl : (core.clone.CloneArray 64#usize k.K.Insts.CoreCloneClone).clone (Array.repeat 64#usize k.K.ZERO) =
      ok (Array.repeat 64#usize k.K.ZERO) := by
    obtain ⟨a', e, h⟩ := spec_imp_exists (core.array.CloneArray.clone_spec k.K.Insts.CoreCloneClone (Array.repeat 64#usize k.K.ZERO)
      fun _ _ => cloneK _)
    rw [← h] at e; exact e
  refine spec_mono (alloc.vec.from_elem_spec _ _ _ cl) ?_
  rintro r ⟨e, l⟩
  refine ⟨by simp [e], fun i hi a ha => ?_⟩
  have hi : i < c.exponents.val.length := by simpa [e] using hi
  have : r.val[i]! = Array.repeat 64#usize k.K.ZERO := by simp [e, hi]
  rw [SeedEngine.cell, this, Array.repeat_val, getElem!_pos _ _ (by simpa using ha), List.getElem_replicate, elK_zero]

theorem elK_flip (x : k.K) (y : U64) (h : y.val = (x.val[0]!).val ^^^ 1) : elK (Std.Array.set x 0#usize y) = elK x + 1 := by
  obtain ⟨a, b, c, d, hx⟩ : ∃ a b c d, x.val = [a, b, c, d] := by
    have hl : x.val.length = 4 := x.property
    match x.val, hl with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  rw [hx] at h
  have e : wide [y, b, c, d] = wide [a, b, c, d] ^^^ 1 := by
    have := wide_xor (a := [a, b, c, d]) (b := [1#u64, 0#u64, 0#u64, 0#u64]) rfl
    rw [show wide [1#u64, 0#u64, 0#u64, 0#u64] = 1 by simp [wide_cons]] at this
    rw [← this]
    congr 1
    simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UScalar.eq_of_val_eq <;> simp_all
  have := digits_xor gen (wide [a, b, c, d]) 1
  rw [digits_one, ← e] at this
  simpa [elK, hx] using this

theorem row_spec (rows : Slice (Array k.K 64#usize)) (i : Usize) (hi : i.val < rows.val.length) :
    link.powers.Chain.run_loop1_loop0 ⟨0#usize, link.powers.LANES⟩ rows i ⦃ r => r.val.length = rows.val.length ∧
      (∀ j, j ≠ i.val → r.val[j]! = rows.val[j]!) ∧ ∀ a < 64, SeedEngine.cell r.val i.val a = SeedEngine.cell rows.val i.val a + 1 ⦄ := by
  unfold link.powers.Chain.run_loop1_loop0
  have la : link.powers.LANES.val = 64 := by simp [link.powers.LANES]
  refine index_loop _ (fun l (r : Slice (Array k.K 64#usize)) => r.val.length = rows.val.length ∧
    (∀ j, j ≠ i.val → r.val[j]! = rows.val[j]!) ∧ (∀ a < l, SeedEngine.cell r.val i.val a = SeedEngine.cell rows.val i.val a + 1) ∧
    ∀ a, l ≤ a → SeedEngine.cell r.val i.val a = SeedEngine.cell rows.val i.val a) _ _ _ _ (by simp) ⟨rfl, fun _ _ => rfl, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro l it it' r hl e ⟨h1, h2, h3, h4⟩
    rw [la] at hl
    simp only [link.powers.Chain.run_loop1_loop0.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨_, _⟩
    step as ⟨a1, ha1⟩
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    step as ⟨a2, back, ha2, hback⟩
    step as ⟨x2, back1, hx2, hback1⟩
    step as ⟨x3, hx3⟩
    subst hback hback1
    have e1 : r.val[i.val]! = a2 := by rw [ha2]; simp_lists
    have e2 : a2.val[l.val]! = x2 := by rw [hx2]; simp_lists
    have e3 : x = x2 := by rw [hx, hx2]; simp only [ha1, ha2]
    have fl : elK x3 = elK x2 + 1 := by
      rw [hx3]; refine elK_flip _ _ ?_
      rw [hz, ← e3, UScalar.val_xor, hy]; simp
    have got : (r.set i (a2.set l x3)).val[i.val]! = a2.set l x3 := by simp_lists
    refine ⟨_, rfl, by simp [h1], fun j hj => ?_, fun b hb => ?_, fun b hb => ?_⟩
    · rw [← h2 j hj]; simp_lists
    · rw [SeedEngine.cell, got]
      by_cases c : b = l.val
      · subst c
        rw [← h4 _ le_rfl, SeedEngine.cell, e1, e2, ← fl]; simp_lists
      · rw [← h3 b (by omega), SeedEngine.cell, e1]; simp_lists
    · rw [SeedEngine.cell, got, ← h4 b (by omega), SeedEngine.cell, e1]; simp_lists
  · rintro it it' r e ⟨h1, h2, h3, -⟩
    simp only [link.powers.Chain.run_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2, fun a ha => h3 a (by omega)⟩

theorem ones_loop_spec (rows : Slice (Array k.K 64#usize)) :
    link.powers.Chain.run_loop1 ⟨0#usize, Slice.len rows⟩ rows ⦃ r => r.val.length = rows.val.length ∧
      ∀ i < r.val.length, ∀ a < 64, SeedEngine.cell r.val i a = SeedEngine.cell rows.val i a + 1 ⦄ := by
  unfold link.powers.Chain.run_loop1
  refine index_loop _ (fun l (r : Slice (Array k.K 64#usize)) => r.val.length = rows.val.length ∧
    (∀ i < l, ∀ a < 64, SeedEngine.cell r.val i a = SeedEngine.cell rows.val i a + 1) ∧ ∀ j, l ≤ j → r.val[j]! = rows.val[j]!) _ _ _ _ (by simp)
    ⟨rfl, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2, h3⟩
    have hi : i.val < rows.val.length := by simpa using hi
    simp only [link.powers.Chain.run_loop1.body, e, bind_tc_ok]
    step with row_spec r i (by omega) as ⟨s, s1, s2, s3⟩
    refine ⟨_, rfl, s1.trans h1, fun j hj a ha => ?_, fun j hj => (s2 j (by omega)).trans (h3 j (by omega))⟩
    by_cases c : j = i.val
    · subst c; rw [s3 a ha, SeedEngine.cell, h3 _ le_rfl, SeedEngine.cell]
    · rw [← h2 j (by omega) a ha, SeedEngine.cell, s2 j c, SeedEngine.cell]
  · rintro it it' r e ⟨h1, h2, -⟩
    simp only [link.powers.Chain.run_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun i hi => h2 i (by simpa [h1] using hi)⟩

theorem els_get {l : List k.K} {m : List K} (h : elsK l = m) {a : ℕ} (ha : a < l.length) : elK l[a]! = m.getD a 0 := by
  rw [← h, elsK_get ha]

theorem steps_loop_spec {c weights} (h : Reaches c weights) (rows : Slice (Array k.K 64#usize))
    (hl : rows.val.length = c.exponents.val.length) :
    link.powers.Chain.run_loop0 ⟨0#usize, alloc.vec.Vec.len c.steps⟩ c.steps rows ⦃ r => r.val.length = rows.val.length ∧
      ∀ i < r.val.length, ∀ a < 64, SeedEngine.cell r.val i a = SeedEngine.cell rows.val 0 a ^ (nats c.exponents.val)[i]! ⦄ := by
  unfold link.powers.Chain.run_loop0
  have cnt := h.count
  refine index_loop _ (fun l (r : Slice (Array k.K 64#usize)) => r.val.length = rows.val.length ∧
    ∀ i ≤ l, ∀ a < 64, SeedEngine.cell r.val i a = SeedEngine.cell rows.val 0 a ^ (nats c.exponents.val)[i]!) _ _ _ _ (by simp) ?_ ?_ ?_
  · refine ⟨rfl, fun i hi a _ => ?_⟩
    obtain rfl : i = 0 := by simpa using hi
    rw [h.start, pow_one]
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi : i.val < c.steps.val.length := by simpa using hi
    have hm := rows.property
    obtain ⟨p1, p2, p3⟩ := h.steps i.val hi
    simp only [link.powers.Chain.run_loop0.body, e, bind_tc_ok]
    step as ⟨a, b, hab⟩
    rw [← hab] at p1 p2 p3
    dsimp only at p1 p2 p3
    step as ⟨n, hn⟩
    refine spec_bind (core.slice.Slice.split_at_mut.spec r n (by simp only [Slice.length]; omega)) ?_
    rintro ⟨⟨before, after⟩, back⟩ ⟨l1, l2, e1, e2, hback⟩
    simp only [Slice.length] at l1 l2 e1 e2 hback
    have old (j : ℕ) (hj : j ≤ i.val) : before.val[j]! = r.val[j]! := by rw [e1]; simp_lists
    have fin (row : Array k.K 64#usize) (hrow : ∀ x < 64, elK row.val[x]! = SeedEngine.cell r.val a.val x * SeedEngine.cell r.val b.val x) :
        (back (before, after.set 0#usize row)).val.length = rows.val.length ∧ ∀ j ≤ i.val + 1, ∀ x < 64,
          SeedEngine.cell (back (before, after.set 0#usize row)).val j x = SeedEngine.cell rows.val 0 x ^ (nats c.exponents.val)[j]! := by
      obtain ⟨q1, q2⟩ := hback before (after.set 0#usize row) l1 (by simpa using l2)
      refine ⟨q2.trans h1, fun j hj x hx => ?_⟩
      rw [q1, SeedEngine.cell]
      by_cases c : j ≤ i.val
      · rw [← h2 j c x hx, SeedEngine.cell, ← old j c]; simp_lists
      · obtain rfl : j = i.val + 1 := by omega
        have : (before.val ++ (after.set 0#usize row).val)[i.val + 1]! = row := by
          rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by omega)]
          simp [l1, hn]
        rw [this, hrow x hx, h2 _ p1 x hx, h2 _ p2 x hx, p3, pow_add]
    simp only [uncurry_apply_pair]
    split
    · rename_i ab
      subst ab
      step as ⟨a1, back1, ha1, hback1⟩
      simp only [Array.to_slice_mut, Std.lift, bind_tc_ok, uncurry_apply_pair]
      step as ⟨a2, ha2⟩
      step as ⟨s, hs⟩
      have ls : s.val.length = 64 := by simpa using congrArg List.length hs
      have ea : r.val[a.val]! = a2 := by rw [← old _ p1, ha2]; simp_lists
      subst hback1
      refine ⟨_, rfl, fin _ fun x hx => ?_⟩
      have : (a1.from_slice s).val = s.val := by simp [Array.from_slice, ls]
      rw [this, els_get hs (by omega), SeedEngine.cell, ea, ← elsK_get (by simpa using hx)]
      simp [List.getD_eq_getElem?_getD, hx, sq]
    · step as ⟨a1, back1, ha1, hback1⟩
      simp only [Array.to_slice_mut, Std.lift, bind_tc_ok, uncurry_apply_pair]
      step as ⟨a2, ha2⟩
      step as ⟨a3, ha3⟩
      step as ⟨s, hs⟩
      have ls : s.val.length = 64 := by simpa using congrArg List.length hs
      have ea : r.val[a.val]! = a2 := by rw [← old _ p1, ha2]; simp_lists
      have eb : r.val[b.val]! = a3 := by rw [← old _ p2, ha3]; simp_lists
      subst hback1
      refine ⟨_, rfl, fin _ fun x hx => ?_⟩
      have : (a1.from_slice s).val = s.val := by simp [Array.from_slice, ls]
      rw [this, els_get hs (by omega), SeedEngine.cell, SeedEngine.cell, ea, eb, ← elsK_get (by simpa using hx), ← elsK_get (by simpa using hx)]
      simp [List.getD_eq_getElem?_getD, hx]
  · rintro it it' r e ⟨h1, h2⟩
    simp only [link.powers.Chain.run_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun i hi => h2 i (by simp; omega)⟩

theorem runChain_spec {c weights} (h : Reaches c weights) (rows : Slice (Array k.K 64#usize))
    (hl : rows.val.length = c.exponents.val.length) : link.powers.Chain.run c rows ⦃ r => r.val.length = rows.val.length ∧
      ∀ i < r.val.length, ∀ a < 64, SeedEngine.cell r.val i a = SeedEngine.cell rows.val 0 a ^ (nats c.exponents.val)[i]! + 1 ⦄ := by
  unfold link.powers.Chain.run
  step with steps_loop_spec h rows hl as ⟨r, r1, r2⟩
  refine spec_mono (ones_loop_spec r) ?_
  rintro s ⟨s1, s2⟩
  exact ⟨s1.trans r1, fun i hi a ha => by rw [s2 i hi a ha, r2 i (s1 ▸ hi) a ha]⟩

end Ladder
open Ladder

theorem ladders_holds : Ladders := fun W =>
  ⟨newChain_spec W, fun c _ h => ⟨roomChain_spec c, fun rows hl => runChain_spec h rows hl⟩⟩

end Refine.SeedEngine.Proof
