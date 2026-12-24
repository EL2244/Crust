import Refine.GyreHelped.Proof.Store.Parts
/-! # The calls that write and read numbers, values, elements and keys -/
noncomputable section
namespace Refine.GyreHelped.Store
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Classical
open gyre_helped

theorem next_i32 (it : core.ops.range.Range I32) : core.iter.range.IteratorRange.next core.iter.range.StepI32 it
    ⦃ (o : Option I32) (it' : core.ops.range.Range I32) => (if it.start.val < it.end.val then
      o = some it.start ∧ it'.start.val = it.start.val + 1 else o = none ∧ it'.start = it.start) ∧ it'.end = it.end ⦄ := by
  have e1 : core.iter.range.StepI32.partialOrdInst.lt it.start it.end = ok (decide (it.start.val < it.end.val)) := rfl
  have e2 : core.iter.range.StepI32.cloneInst.clone it.start = ok it.start := rfl
  unfold core.iter.range.IteratorRange.next
  rw [e1, e2]
  by_cases h : it.start.val < it.end.val
  · have h1 : it.start.val + 1 ≤ IScalar.max .I32 := by scalar_tac
    simp only [h, decide_true, if_true, bind_tc_ok]
    have key : core.iter.range.IScalarStep.forward_checked it.start 1#usize ⦃ o => ∃ n, o = some n ∧ n.val = it.start.val + 1 ⦄ := by
      unfold core.iter.range.IScalarStep.forward_checked
      rw [dif_pos (by simpa using h1)]
      exact (spec_ok _).2 ⟨_, rfl, by simp⟩
    refine spec_bind key ?_
    rintro _ ⟨n, rfl, hn⟩
    simp [hn]
  · simp [h]
theorem le_snoc (n k : ℕ) : le (n + 1) k = le n k ++ [.ofNat 256 (k / 256 ^ n)] := by
  induction n generalizing k with
  | zero => simp [le_succ, le]
  | succ n ih => rw [le_succ, ih, le_succ, Nat.div_div_eq_div_mul, ← pow_succ']; rfl
theorem number_append (x y : Bytes) : number (x ++ y) = number x + 256 ^ x.length * number y := by
  induction x with
  | nil => simp [number]
  | cons a x ih => rw [List.cons_append, number_cons, number_cons, ih, List.length_cons]; ring
theorem le_number (x : Bytes) : le x.length (number x) = x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [List.length_cons, le_succ, number_cons, show (a.val + 256 * number x) / 256 = number x by omega, ih]
    congr 1
    exact Fin.ext (by simp)
theorem put_number_spec (v : Usize) (out : alloc.vec.Vec U8) (h : out.val.length + 4 ≤ Usize.max) :
    store.put_number v out ⦃ o => bytes o.val = bytes out.val ++ le 4 v.val ⦄ := by
  unfold store.put_number store.put_number_loop
  refine loop.spec_decr_nat (fun s : core.ops.range.Range I32 × alloc.vec.Vec U8 => (4 - s.1.start.val).toNat)
    (fun s => s.1.end = 4#i32 ∧ ∃ k : ℕ, k ≤ 4 ∧ s.1.start.val = k ∧ bytes s.2.val = bytes out.val ++ le k v.val) _ _ _ ?_
    ⟨rfl, 0, by omega, rfl, by simp [le]⟩
  rintro ⟨it, o⟩ ⟨e, k, k4, hk, ho⟩
  dsimp only at e hk ho
  have lo := congrArg List.length ho
  rw [List.length_append, bytes_length, bytes_length, le_length] at lo
  simp only [store.put_number_loop.body]
  step with next_i32 as ⟨c, it', h1, h2⟩
  have e4 : it.end.val = 4 := by rw [e]; rfl
  split_ifs at h1 with lt
  · obtain ⟨rfl, h1⟩ := h1
    simp only [lift, bind_tc_ok]
    step as ⟨a, ha⟩
    have bits : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
    step as ⟨s, hs⟩
    step as ⟨o1, e1⟩
    refine ⟨h2.trans e, ⟨k + 1, by omega, by push_cast; omega, ?_⟩, by omega⟩
    rw [e1, bytes_append, ho, le_snoc, List.append_assoc]
    refine congrArg (fun z => _ ++ (_ ++ [z])) (Fin.ext ?_)
    simp only [byte_val, UScalar.cast_val_eq, Fin.val_ofNat, hs, Nat.shiftRight_eq_div_pow]
    rw [show a.val.toNat = 8 * k by omega, pow_mul]; rfl
  · obtain ⟨rfl, -⟩ := h1
    rw [show k = 4 by omega] at ho
    simpa using ho
theorem get_number_spec (x : Slice U8) (a : Usize) (h : a.val + 4 ≤ x.val.length) :
    store.get_number x a ⦃ v => v.val < 256 ^ 4 ∧ le 4 v.val = cut (bytes x.val) a.val 4 ⦄ := by
  have big : x.val.length ≤ Usize.max := x.property
  have := usize_big
  unfold store.get_number store.get_number_loop
  refine index_loop _ (fun k (v : Usize) => v.val = number (cut (bytes x.val) a.val k) ∧ k ≤ 4) _ _ _ _ (by simp) (by simp [cut, number]) ?_ ?_
  · rintro i it it' v hi e ⟨hv, -⟩
    have hi : i.val < 4 := hi
    simp only [store.get_number_loop.body, e, bind_tc_ok, lift, ct.open]
    step as ⟨j, hj⟩
    step as ⟨b, hb⟩
    step as ⟨s, hs⟩
    have bits : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
    step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_, by omega⟩
    have lt := number_lt (cut (bytes x.val) a.val i.val)
    rw [cut_length (by simp; omega), ← hv] at lt
    have b8 : b.val < 256 := by scalar_tac
    have cast : (UScalar.cast .Usize b).val = b.val := by scalar_tac
    have small : b.val <<< s.val < Usize.size := by
      have : b.val * 2 ^ s.val < 2 ^ 8 * 2 ^ 24 := Nat.mul_lt_mul_of_lt_of_le b8 (Nat.pow_le_pow_right (by omega) (by omega)) (by positivity)
      have : Usize.size = Usize.max + 1 := by simp [Usize.size, Usize.max, Usize.numBits]
      rw [Nat.shiftLeft_eq]; omega
    rw [cut_add, cut_one (by omega), number_append, ← hv, cut_length (by simp; omega), number_one, UScalar.val_or, hw, cast,
      Nat.mod_eq_of_lt small, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by rwa [hs, pow_mul]), Nat.shiftLeft_eq, hs, pow_mul, hb]
    simp only [hj]; ring
  · rintro it it' v e ⟨hv, -⟩
    simp only [store.get_number_loop.body, e, bind_tc_ok]
    have l : (cut (bytes x.val) a.val 4).length = 4 := cut_length (by simp; omega)
    have lt := number_lt (cut (bytes x.val) a.val 4)
    have back := le_number (cut (bytes x.val) a.val 4)
    have hv : v.val = number (cut (bytes x.val) a.val 4) := hv
    rw [l, ← hv] at lt back
    exact (spec_ok _).2 ⟨_, rfl, lt, back⟩

theorem le_three (k : ℕ) : le 3 k = [.ofNat 256 k, .ofNat 256 (k / 256), .ofNat 256 (k / 65536)] := by
  rw [le_succ, le_succ, le_succ, Nat.div_div_eq_div_mul]; rfl
theorem put_values_spec (x : Slice U32) (out : alloc.vec.Vec U8) (h : out.val.length + (triples x.val).length ≤ Usize.max) :
    store.put_values x out ⦃ o => bytes o.val = bytes out.val ++ triples x.val ⦄ := by
  unfold store.put_values store.put_values_loop
  refine put_loop _ _ x.val _ (by simp) out h (fun i it it' o hi e ho => ?_) fun it it' o e => by simp [store.put_values_loop.body, e]
  rw [le_length] at ho
  obtain ⟨v, ev, hv⟩ := spec_imp_exists (Slice.index_usize_spec x i hi)
  simp only [store.put_values_loop.body, e, bind_tc_ok, lift, Std.uncurry_apply_pair, ev]
  step as ⟨o1, e1⟩
  have l1 : o1.val.length = o.val.length + 1 := by simp [e1]
  step as ⟨s8, e8⟩
  step as ⟨o2, e2⟩
  have l2 : o2.val.length = o1.val.length + 1 := by simp [e2]
  step as ⟨s16, e16⟩
  step as ⟨o3, e3⟩
  refine ⟨_, rfl, ?_⟩
  rw [e3, e2, e1, le_three, ← hv]
  simp only [bytes_append, List.append_assoc, bytes_cons, bytes_nil, List.cons_append, List.nil_append]
  have c (w : U32) : byte (UScalar.cast .U8 w) = .ofNat 256 w.val := Fin.ext (by simp [UScalar.cast_val_eq])
  rw [c, c, c, e8, e16, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
theorem get_value_spec (x : Slice U8) (a : Usize) (h : a.val + 3 ≤ x.val.length) :
    store.get_value x a ⦃ v => v.val < 256 ^ 3 ∧ le 3 v.val = cut (bytes x.val) a.val 3 ⦄ := by
  have big : x.val.length ≤ Usize.max := x.property
  have sz : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
  simp only [store.get_value, bind_tc_ok, lift]
  step as ⟨b0, e0⟩
  step as ⟨f1, hf1⟩
  step as ⟨b1, e1⟩
  step as ⟨w1, c1⟩
  step as ⟨f2, hf2⟩
  step as ⟨b2, e2⟩
  step as ⟨w2, c2⟩
  have l0 : b0.val < 256 := by scalar_tac
  have l1 : b1.val < 256 := by scalar_tac
  have l2 : b2.val < 256 := by scalar_tac
  have cast (b : U8) : (UScalar.cast .U32 b).val = b.val := by scalar_tac
  generalize hv : (UScalar.cast .U32 b0 ||| w1 ||| w2 : U32) = v at *
  have val : v.val = b0.val + 256 * b1.val + 65536 * b2.val := by
    rw [← hv, UScalar.val_or, UScalar.val_or, c1, c2, cast, cast, cast, sz, Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),
      Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), Nat.or_comm b0.val, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.or_comm,
      ← Nat.shiftLeft_add_eq_or_of_lt (by rw [Nat.shiftLeft_eq]; omega), Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    omega
  refine ⟨by omega, ?_⟩
  rw [le_three, show 3 = 1 + (1 + 1) from rfl, cut_add, cut_add, cut_one (by omega), cut_one (by omega), cut_one (by omega)]
  have a0 : x.val[a.val]'(by omega) = b0 := e0.symm
  have a1 : x.val[a.val + 1]'(by omega) = b1 := by rw [e1]; simp [hf1]
  have a2 : x.val[a.val + 1 + 1]'(by omega) = b2 := by rw [e2]; simp [hf2, Nat.add_assoc]
  rw [a0, a1, a2]
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true, Fin.ext_iff, Fin.val_ofNat, byte_val]
  omega
theorem get_values_spec (x : Slice U8) (a n : Usize) (h : a.val + 3 * n.val ≤ x.val.length) :
    store.get_values x a n ⦃ o => o.val.length = n.val ∧ Low o.val ∧ triples o.val = cut (bytes x.val) a.val (3 * n.val) ⦄ := by
  have big : x.val.length ≤ Usize.max := x.property
  unfold store.get_values store.get_values_loop
  refine spec_mono (push_loop _ (fun j v => v.val < 256 ^ 3 ∧ le 3 v.val = cut (bytes x.val) (a.val + 3 * j) 3) n _ rfl
    (fun i it it' o hi e ho => ?_) fun it it' o e => by simp [store.get_values_loop.body, e]) fun o ⟨l, g⟩ =>
    ⟨l, mem_get fun j hj => (g j (l ▸ hj)).1, flat_cut l fun j hj => (g j hj).2⟩
  simp only [store.get_values_loop.body, e, bind_tc_ok]
  step as ⟨t, ht⟩
  step as ⟨f, hf⟩
  step with get_value_spec x f (by omega) as ⟨v, h1, h2⟩
  step as ⟨o1, e1⟩
  exact ⟨v, o1, h1, by rw [h2, hf, ht], e1, rfl⟩

theorem put_elements_spec (x : Slice (extension.Ext 11#usize)) (out : alloc.vec.Vec U8)
    (h : out.val.length + (elements x.val).length ≤ Usize.max) :
    store.put_elements x out ⦃ o => bytes o.val = bytes out.val ++ elements x.val ⦄ := by
  unfold store.put_elements store.put_elements_loop
  refine put_loop _ _ x.val _ (by simp) out h (fun i it it' o hi e ho => ?_) fun it it' o e => by simp [store.put_elements_loop.body, e]
  simp only [store.put_elements_loop.body, e, bind_tc_ok, lift]
  step as ⟨v, hv⟩
  subst hv
  step with put_values_spec _ o (by rwa [to_slice_val]) as ⟨o1, e1⟩
  exact ⟨_, rfl, by rw [e1, to_slice_val]⟩
theorem get_element_spec (x : Slice U8) (a : Usize) (h : a.val + 33 ≤ x.val.length) :
    store.get_element x a ⦃ o => Low o.val ∧ triples o.val = cut (bytes x.val) a.val 33 ⦄ := by
  have big : x.val.length ≤ Usize.max := x.property
  unfold store.get_element store.get_element_loop
  refine spec_bind (fill_loop _ (fun j (v : U32) => v.val < 256 ^ 3 ∧ le 3 v.val = cut (bytes x.val) (a.val + 3 * j) 3) _
    (fun i it it' o hi e => ?_) fun it it' o e => by simp [store.get_element_loop.body, e]) fun o g => (spec_ok _).2
    ⟨mem_get fun j hj => (g j (by simpa using hj)).1, flat_cut (n := 11) (w := 3) (by simp) fun j hj => (g j hj).2⟩
  have hi : i.val < 11 := hi
  simp only [store.get_element_loop.body, e, bind_tc_ok]
  step as ⟨t, ht⟩
  step as ⟨f, hf⟩
  step with get_value_spec x f (by omega) as ⟨v, h1, h2⟩
  step as ⟨o1, e1⟩
  exact ⟨v, o1, h1, by rw [h2, hf, ht], by rw [e1]; simp, rfl⟩
theorem element_val : store.ELEMENT.val = 33 := by unfold store.ELEMENT; rfl
theorem get_elements_spec (x : Slice U8) (a n : Usize) (h : a.val + 33 * n.val ≤ x.val.length) :
    store.get_elements x a n ⦃ o => Row n.val o.val ∧ elements o.val = cut (bytes x.val) a.val (33 * n.val) ⦄ := by
  have big : x.val.length ≤ Usize.max := x.property
  have := element_val
  unfold store.get_elements store.get_elements_loop
  refine spec_mono (push_loop _ (fun j (v : extension.Ext 11#usize) => Low v.val ∧ triples v.val = cut (bytes x.val) (a.val + 33 * j) 33) n _ rfl
    (fun i it it' o hi e ho => ?_) fun it it' o e => by simp [store.get_elements_loop.body, e]) fun o ⟨l, g⟩ =>
    ⟨⟨l, mem_get fun j hj => (g j (l ▸ hj)).1⟩, flat_cut l fun j hj => (g j hj).2⟩
  simp only [store.get_elements_loop.body, e, bind_tc_ok]
  step as ⟨t, ht⟩
  rw [this] at ht
  step as ⟨f, hf⟩
  step with get_element_spec x f (by omega) as ⟨v, h1, h2⟩
  step as ⟨o1, e1⟩
  exact ⟨v, o1, h1, by rw [h2, hf, ht], e1, rfl⟩
theorem put_lists_spec (x : Slice (alloc.vec.Vec (extension.Ext 11#usize))) (out : alloc.vec.Vec U8)
    (h : out.val.length + (lists x.val).length ≤ Usize.max) : store.put_lists x out ⦃ o => bytes o.val = bytes out.val ++ lists x.val ⦄ := by
  unfold store.put_lists store.put_lists_loop
  refine put_loop _ _ x.val _ (by simp) out h (fun i it it' o hi e ho => ?_) fun it it' o e => by simp [store.put_lists_loop.body, e]
  simp only [store.put_lists_loop.body, e, bind_tc_ok]
  step as ⟨v, hv⟩
  subst hv
  step with put_elements_spec _ o (by rwa [deref_val]) as ⟨o1, e1⟩
  exact ⟨_, rfl, by rw [e1, deref_val]⟩
theorem get_lists_spec (x : Slice U8) (a n c : Usize) (h : a.val + 33 * c.val * n.val ≤ x.val.length) (hc : c.val ≤ 1024) :
    store.get_lists x a n c ⦃ o => o.val.length = n.val ∧ (∀ v ∈ o.val, Row c.val v.val) ∧
      lists o.val = cut (bytes x.val) a.val (33 * c.val * n.val) ⦄ := by
  have big : x.val.length ≤ Usize.max := x.property
  have := element_val
  have := usize_big
  unfold store.get_lists store.get_lists_loop
  refine spec_mono (push_loop _ (fun j (v : alloc.vec.Vec (extension.Ext 11#usize)) => Row c.val v.val ∧
    elements v.val = cut (bytes x.val) (a.val + 33 * c.val * j) (33 * c.val)) n _ rfl
    (fun i it it' o hi e ho => ?_) fun it it' o e => by simp [store.get_lists_loop.body, e]) fun o ⟨l, g⟩ =>
    ⟨l, mem_get fun j hj => (g j (l ▸ hj)).1, flat_cut l fun j hj => (g j hj).2⟩
  have le : 33 * c.val * i.val + 33 * c.val ≤ 33 * c.val * n.val := Nat.mul_succ _ _ ▸ Nat.mul_le_mul_left _ hi
  simp only [store.get_lists_loop.body, e, bind_tc_ok]
  step as ⟨s, hs⟩
  have hs : s.val = 33 * c.val := by rw [hs, element_val]
  refine spec_bind (Usize.mul_spec (by rw [hs]; omega)) fun t ht => ?_
  rw [hs] at ht
  step as ⟨f, hf⟩
  step with get_elements_spec x f c (by omega) as ⟨v, h1, h2⟩
  have on := n.hBounds
  step as ⟨o1, e1⟩
  exact ⟨v, o1, h1, by rw [h2, hf, ht], e1, rfl⟩
theorem put_keys_spec (x : Slice (Array U8 32#usize)) (out : alloc.vec.Vec U8) (h : out.val.length + (strings x.val).length ≤ Usize.max) :
    store.put_keys x out ⦃ o => bytes o.val = bytes out.val ++ strings x.val ⦄ := by
  unfold store.put_keys store.put_keys_loop
  refine put_loop _ _ x.val _ (by simp) out h (fun i it it' o hi e ho => ?_) fun it it' o e => by simp [store.put_keys_loop.body, e]
  rw [bytes_length] at ho
  simp only [store.put_keys_loop.body, e, bind_tc_ok, lift]
  step as ⟨v, hv⟩
  subst hv
  step as ⟨o1, e1⟩
  exact ⟨_, rfl, by rw [e1, bytes_append, to_slice_val]⟩
theorem get_keys_spec (x : Slice U8) (a n : Usize) (h : a.val + 32 * n.val ≤ x.val.length) :
    store.get_keys x a n ⦃ o => o.val.length = n.val ∧ strings o.val = cut (bytes x.val) a.val (32 * n.val) ⦄ := by
  have big : x.val.length ≤ Usize.max := x.property
  unfold store.get_keys store.get_keys_loop
  dsimp only
  step with alloc.vec.from_elem_spec (core.clone.CloneArray 32#usize core.clone.CloneU8) _ n (array_clone _) as ⟨z, hz, lz⟩
  refine index_loop _ (fun k (o : alloc.vec.Vec (Array U8 32#usize)) => o.val.length = n.val ∧
    ∀ j < k, bytes (o.val[j]!).val = cut (bytes x.val) (a.val + 32 * j) 32) _ 0#usize n z (by simp) ⟨by simpa using lz, by simp⟩ ?_ ?_
  · rintro i it it' o hi e ⟨lo, ho⟩
    simp only [store.get_keys_loop.body, e, bind_tc_ok, lift, Array.to_slice_mut, alloc.vec.Vec.index_mut_slice_index]
    step as ⟨v, back, hv, hback⟩
    step as ⟨t, ht⟩
    step as ⟨f, hf⟩
    step as ⟨t', ht'⟩
    step as ⟨f', hf'⟩
    step as ⟨g, hg⟩
    step as ⟨s, hs, ls⟩
    step as ⟨s2, hs2⟩
    refine ⟨_, rfl, by simp [hback, lo], fun j hj => ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq, get_set (by omega)]
    split
    · subst_vars
      rw [Array.from_slice_val _ _ (by scalar_tac), hs, cut_slice, hf, ht, show g.val - (a.val + 32 * i.val) = 32 by omega]
    · exact ho j (by omega)
  · rintro it it' o e ⟨lo, ho⟩
    simp only [store.get_keys_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lo, flat_cut lo ho⟩
end Refine.GyreHelped.Store
