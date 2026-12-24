import Refine.SeedEngine.Proof.Full.Base
import Refine.SeedEngine.Proof.Full.Least
/-! # The code of least -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Build (word set ruled vec snoc Makes card Within most need wire IsBits one addNode addShown bare addStep addLine knows Admits told head
  readyOf Panel countOf upto)
open Build.Code (eq_ok of_eq unc idx sidx idxMut push_eq len_eq slen_eq new_eq add_eq add_wide mul_wide sub_eq larger_eq last_eq ext' ext''
  need_need need_congr need_true need_eq nodeAt count_at ready_at readyPublic_at shown_eq' bits_eq knows_eq panel_eq plain_eq
  idxMut_last idx_last ceil_eq)
variable {c : Program} {n : ℕ}
open Build (word_val vec_val vec_eq word_eq)
open Build.Code (word_wide loop_cont loop_done div_eq)

theorem Counting.nats_words {l : List ℕ} (h : ∀ x ∈ l, x < 2 ^ 32) : nats (l.map word) = l := by
  unfold nats
  rw [List.map_map]
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun x hx => word_val (h x hx)
open Counting
theorem Counting.deref_val {T : Type} (v : alloc.vec.Vec T) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
theorem Counting.empty_eq {T : Type} (v : alloc.vec.Vec T) : alloc.vec.Vec.is_empty Global v = ok (decide (v.val = [])) := by
  unfold alloc.vec.Vec.is_empty; cases v.val <;> simp
theorem Counting.cloneWords (v : alloc.vec.Vec Usize) : alloc.vec.CloneVec.clone core.clone.CloneUsize v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneUsize.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem Counting.fromElem_eq (x k : Usize) : alloc.vec.from_elem core.clone.CloneUsize x k = ok (vec (List.replicate k.val x)) :=
  eq_ok (spec_mono (alloc.vec.from_elem_spec _ x k rfl) fun _ h => vec_eq h.1)
theorem Counting.take_prod_le {l : List ℕ} (h : ∀ x ∈ l, 0 < x) (k : ℕ) : (l.take k).prod ≤ l.prod := by
  rw [← List.prod_take_mul_prod_drop l k]
  exact Nat.le_mul_of_pos_right _ (List.prod_pos fun x hx => h x (List.mem_of_mem_drop hx))
theorem Counting.productOf_eq (W : Words64) (s : Slice Usize) (h1 : ∀ x ∈ nats s.val, 0 < x) (h : (nats s.val).prod < 2 ^ 64) :
    runs.product_of s = ok (word (nats s.val).prod) := by
  unfold runs.product_of runs.product_of_loop
  refine range_eq _ (fun k => word ((nats s.val).take k).prod) _ _ _ _ (by simp) (by simp [Build.Code.one_word]) ?_ ?_
  · intro i it it' _ hi e
    have hi : i.val < s.val.length := by simpa using hi
    have e1 : ((nats s.val).take (i.val + 1)).prod = ((nats s.val).take i.val).prod * s.val[i.val]!.val := by
      rw [List.prod_take_succ _ _ (by simpa [nats] using hi), getElem!_pos s.val _ hi]; simp [nats]
    have e2 := take_prod_le h1 (i.val + 1)
    have e3 := word_wide W ((take_prod_le h1 i.val).trans_lt h)
    simp only [runs.product_of_loop.body, e, bind_tc_ok, uncurry_apply_pair, sidx s i hi]
    rw [mul_wide W _ _ (by rw [e3]; omega), bind_tc_ok, e3, e1]
  · intro it it' e
    simp only [runs.product_of_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [List.take_of_length_le (by simp [nats])]
theorem Counting.product_words (W : Words64) {l : List ℕ} (hl : l.length < 2 ^ 32) (h1 : ∀ x ∈ l, 0 < x ∧ x < 2 ^ 32) (h : l.prod < 2 ^ 64) :
    runs.product_of (vec (l.map word)).deref = ok (word l.prod) := by
  have e : nats (vec (l.map word)).deref.val = l := by rw [deref_val, vec_val (by simpa using hl), nats_words fun x hx => (h1 x hx).2]
  rw [productOf_eq W _ (by rw [e]; exact fun x hx => (h1 x hx).1) (by rwa [e]), e]

theorem Counting.rising_eq (W : Words64) (k : Usize) (l : ℕ) (hk : 0 < k.val ∧ k.val < 2 ^ 32) : ∀ d b, 2 ≤ b → b + d = base k.val (depth k.val l) →
    runs.least_loop0 k (vec ((List.replicate (depth k.val l) b).map word)) =
      ok (vec ((List.replicate (depth k.val l) (base k.val (depth k.val l))).map word)) := by
  have hd := depth_le_of hk.2 l
  have hp := depth_pos hk.1 l
  have h8 := base_le k.val l
  have prod (b : ℕ) (h2 : 2 ≤ b) (hb : b ≤ base k.val (depth k.val l)) :
      runs.product_of (vec ((List.replicate (depth k.val l) b).map word)).deref = ok (word (b ^ depth k.val l)) := by
    rw [product_words W (by simp; omega) (fun x hx => by rw [List.eq_of_mem_replicate hx]; omega) (by simpa using base_pow_lt hk.2 hb)]
    simp
  intro d
  induction d with
  | zero =>
    intro b h2 hb
    obtain rfl : b = base k.val (depth k.val l) := hb
    unfold runs.least_loop0
    refine loop_done ?_
    simp only [runs.least_loop0.body, prod _ h2 le_rfl, bind_tc_ok]
    rw [if_neg (by
      have := (base_mem k.val l).2
      rw [UScalar.le_equiv, word_wide W (base_pow_lt hk.2 le_rfl)]; omega)]
  | succ d ih =>
    intro b h2 hb
    have hv : (vec ((List.replicate (depth k.val l) b).map word)).val = _ := vec_val (by simp; omega)
    refine Eq.trans ?_ (ih (b + 1) (by omega) (by omega))
    unfold runs.least_loop0
    refine loop_cont ?_
    simp only [runs.least_loop0.body, prod _ h2 (by omega), bind_tc_ok]
    rw [if_pos (by
      rw [UScalar.le_equiv, word_wide W (base_pow_lt hk.2 (by omega))]; exact under_base h2 (by omega)), idx _ _ (by rw [hv]; simpa using hp),
      bind_tc_ok, hv, getElem!_pos _ _ (by simpa using hp)]
    simp only [List.map_replicate, List.getElem_replicate]
    rw [add_eq _ _ (by rw [word_val (by omega)]; simp; omega), bind_tc_ok, fromElem_eq, bind_tc_ok, word_val (by omega), len_eq,
      vec_val (by simp; omega), List.length_replicate, word_val (by omega)]
    rfl
theorem Counting.set_prod {l : List ℕ} {i : ℕ} (hi : i < l.length) (h0 : 0 < l[i]) (x : ℕ) : l.prod / l[i] * x = (l.set i x).prod := by
  have e : l.prod = l[i] * ((l.take i).prod * (l.drop (i + 1)).prod) := by
    conv_lhs => rw [← List.prod_take_mul_prod_drop l i, List.drop_eq_getElem_cons hi, List.prod_cons]
    ring
  rw [e, Nat.mul_div_cancel_left _ h0, List.prod_set, if_pos hi]
  ring
theorem Counting.falling_eq (W : Words64) (k : Usize) (l : ℕ) (hk : 0 < k.val ∧ k.val < 2 ^ 32) :
    runs.least_loop1 ⟨0#usize, word (depth k.val l)⟩ k (vec ((List.replicate (depth k.val l) (base k.val (depth k.val l))).map word)) =
      ok (vec ((least k.val l).map word)) := by
  have hd := depth_le_of hk.2 l
  have h8 := base_le k.val l
  have hw : (word (depth k.val l)).val = depth k.val l := word_val (by omega)
  unfold runs.least_loop1
  refine range_eq _ (fun i => vec (((List.range i).foldl (drop1 k.val)
    (List.replicate (depth k.val l) (base k.val (depth k.val l)))).map word)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' _ hi e
    rw [hw] at hi
    have c := (counts_start k.val l).fold (List.range i.val)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range i.val).foldl (drop1 k.val) (List.replicate (depth k.val l) (base k.val (depth k.val l))) = out at c
    have hp := c.prod_le.trans_lt (base_pow_lt hk.2 le_rfl)
    obtain ⟨c1, c2, c3⟩ := c
    have lt : i.val < out.length := by omega
    have m := c2 _ (List.getElem_mem lt)
    have hv : (vec (out.map word)).val = _ := vec_val (by simp; omega)
    have ei : (vec (out.map word)).val[i.val]! = word out[i.val] := by rw [hv, getElem!_pos _ _ (by simpa using lt)]; simp
    have ev : (word out[i.val]).val = out[i.val] := word_val (by omega)
    have hi' : i.val < (vec (out.map word)).val.length := by rw [hv]; simpa using lt
    have q : out.prod / out[i.val] * (out[i.val] - 1) ≤ out.prod :=
      (Nat.mul_le_mul_left _ (Nat.sub_le ..)).trans (Nat.div_mul_le_self ..)
    have q' : out.prod / out[i.val] ≤ out.prod := Nat.div_le_self ..
    simp only [runs.least_loop1.body, e, bind_tc_ok, uncurry_apply_pair, idx _ i hi', idxMut _ i hi', ei, drop1, show out[i.val]! = out[i.val] from getElem!_pos out _ lt]
    by_cases a : 2 < out[i.val]
    · rw [if_pos (by rw [gt_iff_lt, UScalar.lt_equiv, ev]; exact a), product_words W (by omega) (fun x hx => by have := c2 x hx; omega) hp,
        bind_tc_ok, div_eq _ _ (by omega), bind_tc_ok, sub_eq _ _ (by rw [ev]; simp; omega), bind_tc_ok, word_wide W hp, ev,
        mul_wide W _ _ (by rw [word_wide W (by omega), word_val (by simp; omega)]; simp; omega), bind_tc_ok, word_wide W (by omega),
        word_val (n := out[i.val] - _) (by simp; omega)]
      simp only [UScalar.ofNatCore_val_eq, set_prod lt (by omega)]
      rw [set_prod lt (by omega)] at q
      by_cases b : k.val < (out.set i.val (out[i.val] - 1)).prod
      · rw [if_pos (by rw [gt_iff_lt, UScalar.lt_equiv, word_wide W (by omega)]; exact b), if_pos ⟨a, b⟩, bind_tc_ok, hv, List.map_set]
      · rw [if_neg (by rw [gt_iff_lt, UScalar.lt_equiv, word_wide W (by omega)]; exact b), if_neg fun x => b x.2]
    · rw [if_neg (by rw [gt_iff_lt, UScalar.lt_equiv, ev]; exact a), if_neg fun x => a x.1]
  · intro it it' e
    simp only [runs.least_loop1.body, e, bind_tc_ok, uncurry_apply_pair, hw, least_eq]
theorem Counting.size_eq_clog (k : ℕ) : Nat.size k = Nat.clog 2 (k + 1) :=
  le_antisymm (Nat.size_le.2 (Nat.le_pow_clog (by norm_num) (k + 1))) (Nat.clog_le_of_le_pow (Nat.lt_size_self k))
theorem Counting.clog_eight (k : ℕ) : Nat.clog 8 k = (Nat.clog 2 k + 3 - 1) / 3 := by
  have key (y : ℕ) : Nat.clog 8 k ≤ y ↔ Nat.clog 2 k ≤ 3 * y := by
    rw [Nat.clog_le_iff_le_pow (by norm_num), Nat.clog_le_iff_le_pow (by norm_num), pow_mul]; norm_num
  have a := (key _).1 le_rfl
  have b := (key ((Nat.clog 2 k + 3 - 1) / 3)).2 (by omega)
  omega
theorem Counting.leading (W : Words64) (x : Usize) : (core.num.Usize.leading_zeros x).val = 64 - Nat.size x.val := by
  have w : System.Platform.numBits = 64 := W
  show (BitVec.ofNat 32 (BitVec.leadingZeros x.bv)).toNat = _
  rw [BitVec.toNat_ofNat, BitVec.leadingZeros]
  split
  · next h => rw [show x.val = 0 from congrArg BitVec.toNat h]; show System.Platform.numBits % _ = _; rw [w]; rfl
  · next h =>
    have h0 : x.val ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
    have e : Nat.size x.val = Nat.log 2 x.val + 1 := le_antisymm (Nat.size_le.2 (Nat.lt_pow_succ_log_self one_lt_two _))
      (Nat.lt_size.2 (Nat.pow_log_le_self 2 h0))
    show (System.Platform.numBits - Nat.log 2 x.val - 1) % 2 ^ 32 = _
    omega
theorem leastCode_eq (W : Words64) (k l : Usize) (hk : 0 < k.val ∧ k.val < 2 ^ 32) :
    runs.least k l = ok (vec ((least k.val l.val).map word)) := by
  have w : System.Platform.numBits = 64 := W
  have hs : Nat.size k.val ≤ 32 := Nat.size_le.2 (by omega)
  have hd := depth_le_of (show k.val < 2 ^ 32 by omega) l.val
  have b : core.num.Usize.BITS.val = 64 := by simp [UScalarTy.numBits, w]
  have e1 : core.num.Usize.BITS - core.num.Usize.leading_zeros k = ok (set (Nat.size k.val)) := by
    refine eq_ok ?_
    have := leading W k
    step as ⟨y, hy⟩
    simp only [UScalarTy.numBits, w] at hy
    exact Build.set_eq (by omega)
  have e2 : UScalar.cast .Usize (set (Nat.size k.val)) = word (Nat.size k.val) :=
    word_eq (by rw [UScalar.cast_val_eq, Build.set_val (by omega)]; exact Nat.mod_eq_of_lt (by scalar_tac))
  have e3 : (word (Nat.size k.val)).val = Nat.size k.val := word_val (by omega)
  have e4 : (if l < word (Nat.size k.val) then ok l else ok (word (Nat.size k.val)) : Result Usize) = ok (word (min l.val (Nat.size k.val))) := by
    split <;> rename_i h <;> rw [UScalar.lt_equiv, e3] at h
    · rw [min_eq_left h.le, Build.word_of_val]
    · rw [min_eq_right (by omega)]
  unfold runs.least
  simp only [lift, bind_tc_ok, e1, e2, ceil_eq _ 3#usize (by simp), e3, e4, larger_eq, fromElem_eq]
  have e5 : max (word ((Nat.size k.val + (3#usize).val - 1) / (3#usize).val)).val (word (min l.val (Nat.size k.val))).val = depth k.val l.val := by
    rw [word_val (by simp; omega), word_val (by omega), depth, clog_eight, size_eq_clog]; rfl
  rw [e5, word_val (by omega), show List.replicate (depth k.val l.val) 2#usize = (List.replicate (depth k.val l.val) 2).map word by
      rw [List.map_replicate, word_eq (x := 2#usize) (n := 2) rfl],
    rising_eq W k l.val ⟨hk.1, by omega⟩ (base k.val (depth k.val l.val) - 2) 2 le_rfl (by have := (base_mem k.val l.val).1; omega),
    bind_tc_ok, len_eq, vec_val (by simp; omega), List.length_map, List.length_replicate, falling_eq W k l.val ⟨hk.1, by omega⟩]

end Refine.SeedEngine.Batch.Full.Code
