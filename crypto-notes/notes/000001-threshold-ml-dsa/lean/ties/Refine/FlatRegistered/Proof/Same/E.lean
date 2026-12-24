-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Own.Mul
import Refine.Aggregate.Proof.Field.MathEq
import Refine.Flat.Proof.Math.Cantor
import Refine.Aggregate.Proof.Field.MathTower
import Rust.FlatVerifyRegistered.Funs.Lib
/-! # The field E: powers, inverses, tables of eq and sums -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Aggregate.Iop Refine.Aggregate Refine.Flat aggregate_flat_verify_registered
open Aggregate.Iop.Fields (K)
open Refine.Aggregate.Math.Field (eqv_low eqv_high eqv_succ eqPt_succ shift_and_one)
open Rust (range_loop)

/-- A list of the code as a function, with zero past its end. -/
def fnL (v : List e.E) : ℕ → L := fun i => (v.map toL).getD i 0
theorem pt_fnL (v : List e.E) : Pt IsL v v.length (fnL v) := ⟨rfl, fun i hi => by simp [IsL, fnL, hi]⟩

theorem clone_eq (a : e.E) : e.E.Insts.CoreCloneClone.clone a = ok a := rfl
theorem two_L' : (2 : L) = 0 := CharTwo.two_eq_zero
@[step] theorem ONE_spec : e.E.ONE ⦃ r => toL r = 1 ⦄ := by
  unfold e.E.ONE
  step as ⟨r, hr⟩
  rw [hr, toK_one, map_one]
@[step] theorem mul_spec (a b : e.E) : e.E.Insts.CoreOpsArithMulEE.mul a b ⦃ r => toL r = toL a * toL b ⦄ := by
  unfold e.E.Insts.CoreOpsArithMulEE.mul
  step as ⟨s, hs⟩
  step as ⟨t, ht⟩
  step as ⟨r, hr⟩
  rw [hr, ht, hs, zero_add]
@[step] theorem mul_assign_spec (a b : e.E) :
    e.E.Insts.CoreOpsArithMulAssignE.mul_assign a b ⦃ r => toL r = toL a * toL b ⦄ := mul_spec a b
@[step] theorem eq_spec (a b : e.E) : e.E.Insts.CoreCmpPartialEqE.eq a b ⦃ r => r = true ↔ toL a = toL b ⦄ := by
  obtain ⟨r, hr, h⟩ := WP.spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU64
    (Array.to_slice a) (Array.to_slice b) fun x y => by simp)
  have : e.E.Insts.CoreCmpPartialEqE.eq a b = ok r := by
    rw [← hr]
    simp [e.E.Insts.CoreCmpPartialEqE.eq, core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
  rw [this, WP.spec_ok, h, Slice.eq_iff, toL_inj]
  exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
@[step] theorem plus_one_spec (a : e.E) : a.plus_one ⦃ r => toL r = 1 + toL a ⦄ := by
  unfold e.E.plus_one
  step as ⟨s, hs⟩
  step as ⟨r, hr⟩
  rw [hr, hs, add_comm]
@[step] theorem E_mul_k_spec (a : e.E) (k : U64) : a.mul_k k ⦃ r => toL r = toL a * algebraMap K L (toK k) ⦄ := by
  unfold e.E.mul_k
  step as ⟨s, hs⟩
  step as ⟨t, ht⟩
  step as ⟨r, hr⟩
  rw [hr, ht, hs, zero_add]
@[step] theorem sq_spec (a : e.E) : a.sq ⦃ r => toL r = toL a ^ 2 ⦄ := by
  unfold e.E.sq
  step as ⟨s, hs⟩
  step as ⟨t, ht⟩
  step as ⟨r, hr⟩
  rw [hr, ht, hs, zero_add]

theorem BITS_spec : e.E.BITS ⦃ r => r.val = 64 * nw ⦄ := by
  unfold e.E.BITS
  have := WORDS_val
  step as ⟨r, hr⟩
  all_goals simp only [nw] at *; scalar_tac
theorem pow_card (x : L) : x ^ 2 ^ (64 * nw) = x := by
  have : Finite L := Nat.finite_of_card_ne_zero (by rw [card_L]; positivity)
  have := Fintype.ofFinite L
  rw [← card_L, Nat.card_eq_fintype_card, FiniteField.pow_card]
theorem pow_two_mod (x : L) (k : ℕ) : x ^ 2 ^ (k % (64 * nw)) = x ^ 2 ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k (64 * nw)]
  generalize k / (64 * nw) = q
  induction q with
  | zero => rfl
  | succ q ih => rw [mul_add_one, ← add_assoc, pow_add, pow_mul, pow_card, ih]
@[step] theorem frob_spec (a : e.E) (k : Usize) : a.frob k ⦃ r => toL r = toL a ^ 2 ^ k.val ⦄ := by
  unfold e.E.frob e.plain.frob e.plain.frob_loop
  step with BITS_spec as ⟨b, hb⟩
  have : b.val ≠ 0 := by rw [hb]; decide
  step as ⟨n, hn⟩
  refine range_loop _ n.val (fun i x => toL x = toL a ^ 2 ^ i) _ _ _ rfl (by simp) (by simp) ?_ ?_
  · intro i it it' x _ h hx
    simp only [e.plain.frob_loop.body, h, bind_tc_ok]
    step as ⟨y, hy⟩
    exact ⟨y, rfl, by rw [hy, hx, ← pow_mul, pow_succ]⟩
  · intro it x h hx
    simp only [e.plain.frob_loop.body, h, bind_tc_ok, WP.spec_ok]
    exact ⟨x, rfl, by rw [hx, hn, hb, pow_two_mod]⟩
@[step] theorem pow_spec (a : e.E) (k : U64) : a.pow k ⦃ r => toL r = toL a ^ k.val ⦄ := by
  unfold e.E.pow e.E.pow_loop
  step as ⟨one, h1⟩
  refine loop.spec_decr_nat (fun x => x.1.val) (fun x => toL x.2.1 * toL x.2.2 ^ x.1.val = toL a ^ k.val) _ _ _ ?_
    (by simp [h1])
  rintro ⟨n, r, b⟩ h
  dsimp only at h
  simp only [e.E.pow_loop.body]
  split
  · have h0 : n.val ≠ 0 := fun x => by simp_all [UScalar.eq_equiv]
    step as ⟨i, hi⟩
    have hi' : i.val = n.val % 2 := by rw [hi, UScalar.val_and]; exact Nat.and_one_is_mod _
    have key : (if i = 1#u64 then e.E.Insts.CoreOpsArithMulAssignE.mul_assign r b else ok r) ⦃ r' =>
        toL r' = toL r * toL b ^ (n.val % 2) ⦄ := by
      split
      · step as ⟨r', hr⟩
        rw [hr, ← hi', ‹i = _›]; exact congrArg _ (pow_one _).symm
      · have : n.val % 2 = 0 := by have : i.val ≠ 1 := fun x => ‹¬ _› (UScalar.eq_of_val_eq x); omega
        simp [this]
    step with key as ⟨r', hr⟩
    step as ⟨b', hb⟩
    step as ⟨n', hn⟩
    rw [Nat.shiftRight_eq_div_pow] at hn
    refine ⟨?_, by omega⟩
    rw [hr, hb, hn, ← h, ← pow_mul, mul_assoc, ← pow_add]
    congr 2; omega
  · have h0 : n.val = 0 := by simp_all [UScalar.eq_equiv]
    simpa [h0] using h
@[step] theorem inv_spec (a : e.E) : a.inv ⦃ r => toL r = (toL a)⁻¹ ⦄ := by
  unfold e.E.inv e.plain.inv e.plain.inv_loop
  step with BITS_spec as ⟨b, hb⟩
  have h2 : 2 ≤ b.val := by rw [hb]; decide
  refine WP.spec_bind (range_loop _ b.val (fun i x => 1 ≤ i ∧ toL x = toL a ^ (2 ^ (i - 1) - 1))
    (fun x => toL x = toL a ^ (2 ^ (b.val - 1) - 1)) _ _ rfl h2 (by simp) ?_ ?_) ?_
  · intro i it it' x _ h hx
    simp only [e.plain.inv_loop.body, h, bind_tc_ok]
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    refine ⟨z, rfl, by omega, ?_⟩
    obtain ⟨j, hj⟩ : ∃ j, i.val = j + 1 := ⟨i.val - 1, by omega⟩
    have := Nat.one_le_two_pow (n := j)
    rw [hz, hy, hx.2, ← pow_mul, ← pow_succ, hj, Nat.add_sub_cancel, Nat.add_sub_cancel, pow_succ 2 j]
    exact congrArg (toL a ^ ·) (by omega)
  · intro it x h hx
    simp only [e.plain.inv_loop.body, h, bind_tc_ok, WP.spec_ok]
    exact ⟨x, rfl, hx.2⟩
  · intro x hx
    step as ⟨y, hy⟩
    rw [hy, hx, ← pow_mul, ← Math.Field.pow_card_sub_two card_L (by decide), hb]
    congr 1
@[step] theorem CANTOR_spec : e.CANTOR ⦃ r => ∀ i < 64, toK r.val[i]! = Fields.cb i ⦄ := by
  unfold e.CANTOR e.CANTOR_loop
  step as ⟨a, ha⟩
  refine loop.spec_decr_nat (fun x => x.2.val) (fun x => x.2.val < 64 ∧ ∀ j, x.2.val ≤ j → j < 64 → toK x.1.val[j]! = Fields.cb j)
    _ _ _ ?_ ⟨show 63 < 64 by decide, fun j h1 h2 => ?_⟩
  · rintro ⟨b, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    simp only [e.CANTOR_loop.body]
    split
    · have h0 : 1 ≤ i.val := by scalar_tac
      rw [index_eq b i (by simpa using h1)]
      simp only [bind_tc_ok, lift]
      step as ⟨p, hp, _⟩
      step as ⟨q, hq⟩
      step as ⟨k, hk⟩
      step as ⟨c, hc⟩
      step as ⟨k', hk'⟩
      refine ⟨by omega, fun j g1 g2 => ?_, by omega⟩
      by_cases ej : j = k.val
      · have : c.val[j]! = q ^^^ b.val[i.val]! := by rw [hc, ej]; simp_lists
        rw [this, toK_xor, hq, hp, h2 _ le_rfl h1, ej, hk, cb_step h0 h1]
      · have : c.val[j]! = b.val[j]! := by rw [hc]; simp_lists
        rw [this, h2 j (by omega) g2]
    · exact (WP.spec_ok _).2 fun j hj => h2 j (by scalar_tac) hj
  · obtain rfl : j = 63 := by have : 63 ≤ j := h1; omega
    have : a.val[63]! = 11367992523182059956#u64 := by rw [ha]; simp_lists
    rw [this]; rfl
@[step] theorem cantor_point_spec (m : U64) : e.cantor_point m ⦃ r => toK r = Fields.cm m.val ⦄ := by
  unfold e.cantor_point e.cantor_point_loop
  refine loop.spec_decr_nat (fun x => x.1.val) (fun x => toK x.2 + Fields.cm x.1.val = Fields.cm m.val) _ _ _ ?_
    (by simp [toK_zero])
  rintro ⟨n, r⟩ h
  dsimp only at h
  simp only [e.cantor_point_loop.body]
  split
  · have h0 : n.val ≠ 0 := fun x => by simp_all [UScalar.eq_equiv]
    have hn : n.val < 2 ^ 64 := n.hBounds
    have hl := (lowest h0 hn).1
    step as ⟨a, ha⟩
    step as ⟨i, hi⟩
    have hc : (UScalar.cast .Usize i).val = i.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
    simp only [lift, bind_tc_ok]
    rw [index_eq a _ (by rw [hc, hi]; exact hl)]
    simp only [bind_tc_ok]
    step as ⟨k, hk⟩
    have hv : (n &&& k).val = n.val &&& (n.val - 1) := by rw [UScalar.val_and, hk]
    refine ⟨?_, hv ▸ Nat.and_le_right.trans_lt (by omega)⟩
    rw [toK_xor, hc, hi, ha _ hl, hv, ← h, cm_lowest h0 hn]
    ring
  · have h0 : n.val = 0 := by simp_all [UScalar.eq_equiv]
    simpa [h0, cm_zero] using h

variable {n m : ℕ} {p q : ℕ → L}
theorem slice_get {v : Slice e.E} (h : Pt IsL v.val n p) (i : Usize) (hi : i.val < n) :
    v.index_usize i ⦃ x => toL x = p i.val ⦄ := by
  have hl : i.val < v.val.length := h.1.symm ▸ hi
  step as ⟨x, hx⟩
  exact hx ▸ h.get hl
theorem eq_eval_spec (a b : Slice e.E) (ha : Pt IsL a.val n p) (hb : Pt IsL b.val n q) :
    e.eq_eval a b ⦃ r => toL r = eqPt n p q ⦄ := by
  unfold e.eq_eval e.eq_eval_loop
  have := ha.1
  have := hb.1
  step
  step as ⟨one, h1⟩
  refine range_loop _ n (fun i x => toL x = eqPt i p q) _ _ _ (by simpa) (by simp) (by simp [h1, eqPt]) ?_ ?_
  · intro i it it' x hi h hx
    simp only [e.eq_eval_loop.body, h, bind_tc_ok]
    step with slice_get ha i hi as ⟨u, hu⟩
    step with slice_get hb i hi as ⟨v, hv⟩
    step as ⟨w, hw⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    exact ⟨z, rfl, by rw [hz, hy, hw, hu, hv, hx, eqPt_succ, add_assoc]⟩
  · intro it x h hx
    simp only [e.eq_eval_loop.body, h, bind_tc_ok, WP.spec_ok]
    exact ⟨x, rfl, hx⟩
theorem eq_at_spec (a : Slice e.E) (x : Usize) (ha : Pt IsL a.val n p) (hn : n ≤ 32) :
    e.eq_at a x ⦃ r => toL r = eqv n p x.val ⦄ := by
  unfold e.eq_at e.eq_at_loop
  have := ha.1
  step as ⟨one, h1⟩
  refine range_loop _ n (fun i y => toL y = eqv i p x.val) _ _ _ (by simpa) (by simp) (by simp [h1, eqv]) ?_ ?_
  · intro i it it' y hi h hy
    simp only [e.eq_at_loop.body, h, bind_tc_ok]
    have : i.val < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
    step as ⟨s, hs⟩
    step as ⟨t, ht⟩
    have hb : t = 1#usize ↔ x.val.testBit i.val = true := by
      rw [← shift_and_one, UScalar.eq_equiv, ht, UScalar.val_and, hs]; rfl
    split
    · step with slice_get ha i hi as ⟨u, hu⟩
      step as ⟨z, hz⟩
      exact ⟨z, rfl, by rw [hz, hu, hy, eqv_succ, if_pos (hb.1 ‹_›)]⟩
    · step with slice_get ha i hi as ⟨u, hu⟩
      step as ⟨w, hw⟩
      step as ⟨z, hz⟩
      exact ⟨z, rfl, by rw [hz, hw, hu, hy, eqv_succ, if_neg fun c => ‹¬ _› (hb.2 c)]⟩
  · intro it y h hy
    simp only [e.eq_at_loop.body, h, bind_tc_ok, WP.spec_ok]
    exact ⟨y, rfl, hy⟩

theorem split_spec (t : Slice e.E) (half : Usize) (v : e.E) (f : ℕ → L) (hl : 2 * half.val ≤ t.length)
    (ht : ∀ j < half.val, toL t.val[j]! = f j) : e.plain.split t half v ⦃ r => r.length = t.length ∧
      ∀ j < half.val, toL r.val[j]! = f j * (1 + toL v) ∧ toL r.val[half.val + j]! = f j * toL v ⦄ := by
  unfold e.plain.split e.plain.split_loop
  refine range_loop _ half.val (fun i (x : Slice e.E) => x.length = t.length ∧
    (∀ j < i, toL x.val[j]! = f j * (1 + toL v) ∧ toL x.val[half.val + j]! = f j * toL v) ∧
    ∀ j, i ≤ j → j < half.val → toL x.val[j]! = f j) _ _ _ rfl (by simp) ⟨rfl, by simp, fun j _ => ht j⟩ ?_ ?_
  · rintro i it it' x hi h ⟨x1, x2, x3⟩
    simp only [e.plain.split_loop.body, h, bind_tc_ok]
    have hx : toL x.val[i.val]! = f i.val := x3 _ le_rfl hi
    have hlen : x.val.length = t.val.length := x1
    have hl' : 2 * half.val ≤ t.val.length := hl
    step as ⟨u, hu⟩
    step as ⟨u', hu'⟩
    have e1 : toL u = f i.val := by rw [← hx, hu, getElem!_pos]
    have e2 : toL u' = f i.val := by rw [← hx, hu', getElem!_pos]
    step as ⟨hv, hh⟩
    step as ⟨lo, hlo⟩
    step as ⟨y, hy⟩
    step as ⟨k, hk⟩
    step as ⟨z, hz⟩
    have hz' : z.val = (x.val.set i.val lo).set (half.val + i.val) hv := by simp [hz, hy, hk]
    refine ⟨z, rfl, by simp [hz, hy, x1], fun j hj => ?_, fun j h1 h2 => ?_⟩
    · by_cases ej : j = i.val
      · subst ej
        constructor
        · rw [hz']; simp_lists; rw [hlo, hh, e1, e2]; ring
        · rw [hz']; simp_lists; rw [hh, e2]
      · have e3 : z.val[j]! = x.val[j]! := by rw [hz']; simp_lists
        have e4 : z.val[half.val + j]! = x.val[half.val + j]! := by rw [hz']; simp_lists
        rw [e3, e4]; exact x2 j (by omega)
    · have e3 : z.val[j]! = x.val[j]! := by rw [hz']; simp_lists
      rw [e3]; exact x3 j (by omega) h2
  · rintro it x h ⟨x1, x2, _⟩
    simp only [e.plain.split_loop.body, h, bind_tc_ok, WP.spec_ok]
    exact ⟨x, rfl, x1, x2⟩
theorem eq_table_scaled_spec (a : Slice e.E) (s : e.E) (ha : Pt IsL a.val n p) (hn : n ≤ 31) :
    e.plain.eq_table_scaled a s ⦃ r => Pt IsL r.val (2 ^ n) fun j => toL s * eqv n p j ⦄ := by
  unfold e.plain.eq_table_scaled e.plain.eq_table_scaled_loop
  have hl : a.len.val = n := by simpa using ha.1
  step with one_shl a.len (by omega) as ⟨w, hw⟩
  step with alloc.vec.from_elem_spec e.E.Insts.CoreCloneClone e.E.ZERO w rfl as ⟨t, ht, ht'⟩
  have : 0 < 2 ^ n := by positivity
  have h0 : 0 < t.length := by rw [ht', hw, hl]; exact this
  step as ⟨x, back, _, hb⟩
  subst hb
  refine range_loop _ n (fun k (x : alloc.vec.Vec e.E) => x.length = 2 ^ n ∧ ∀ j < 2 ^ k, toL x.val[j]! = toL s * eqv k p j)
    _ _ _ hl (by simp) ⟨by simp [ht', hw, hl], fun j hj => ?_⟩ ?_ ?_
  · obtain rfl : j = 0 := by simpa using hj
    have : (t.set 0#usize s).val[0]! = s := by simp_lists
    rw [this, eqv]; simp
  · rintro k it it' x hk h ⟨x1, x2⟩
    simp only [e.plain.eq_table_scaled_loop.body, h, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    step with one_shl k (by omega) as ⟨i, hi⟩
    step with slice_get ha k hk as ⟨u, hu⟩
    have hp : 2 * 2 ^ k.val ≤ 2 ^ n := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hk
    step with split_spec x.slice i u (fun j => toL s * eqv k.val p j) (by rw [hi]; exact hp.trans_eq x1.symm)
      (by rw [hi]; exact x2) as ⟨y, y1, y2⟩
    refine ⟨⟨y⟩, rfl, y1.trans x1, fun j hj => ?_⟩
    rw [hi] at y2
    show toL y.val[j]! = _
    by_cases c : j < 2 ^ k.val
    · rw [(y2 j c).1, eqv_low p c, hu, mul_assoc]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
      have hj' : j < 2 ^ k.val := by rw [pow_succ] at hj; omega
      rw [(y2 j hj').2, eqv_high p hj', hu, mul_assoc]
  · rintro it x h ⟨x1, x2⟩
    simp only [e.plain.eq_table_scaled_loop.body, h, bind_tc_ok, WP.spec_ok]
    exact ⟨x, rfl, x1, x2⟩
theorem eq_table_spec (a : Slice e.E) (ha : Pt IsL a.val n p) (hn : n ≤ 31) :
    e.eq_table a ⦃ r => Pt IsL r.val (2 ^ n) (eqv n p) ⦄ := by
  unfold e.eq_table
  step as ⟨one, h1⟩
  exact WP.spec_mono (eq_table_scaled_spec a one ha hn) fun r h => h.congr fun i _ => by rw [h1, one_mul]
theorem dot_spec (a b : Slice e.E) (ha : Pt IsL a.val n p) (hb : Pt IsL b.val m q) :
    e.plain.dot a b ⦃ r => toL r = ∑ i ∈ range (min n m), p i * q i ⦄ := by
  unfold e.plain.dot e.plain.dot_loop
  step as ⟨s, hs⟩
  have hk : core.cmp.Ord.min.trait_default core.cmp.OrdUsize a.len b.len ⦃ r => r.val = min n m ⦄ := by
    refine WP.spec_mono (core.cmp.Ord.min.trait_default_Usize.spec _ _) fun r h => ?_
    have := ha.1
    have := hb.1
    rw [h]; simp only [core.cmp.impls.OrdUsize.min]; split_ifs <;> scalar_tac
  step with hk as ⟨k, hk⟩
  refine WP.spec_bind (range_loop _ (min n m) (fun i x => accL x = ∑ j ∈ range i, p j * q j)
    (fun x => accL x = ∑ j ∈ range (min n m), p j * q j) _ _ hk (by simp) (by simp [hs]) ?_ ?_) ?_
  · intro i it it' x hi h hx
    simp only [e.plain.dot_loop.body, h, bind_tc_ok]
    step with slice_get ha i (by omega) as ⟨u, hu⟩
    step with slice_get hb i (by omega) as ⟨v, hv⟩
    step as ⟨z, hz⟩
    exact ⟨z, rfl, by rw [hz, hx, hu, hv, sum_range_succ]⟩
  · intro it x h hx
    simp only [e.plain.dot_loop.body, h, bind_tc_ok, WP.spec_ok]
    exact ⟨x, rfl, hx⟩
  · intro x hx
    step as ⟨y, hy⟩
    rw [hy, hx]
theorem mle_spec (t a : Slice e.E) (ht : Pt IsL t.val m q) (ha : Pt IsL a.val n p) (hm : m ≤ 2 ^ n) (hn : n ≤ 31) :
    e.plain.mle t a ⦃ r => toL r = ∑ j ∈ range m, eqv n p j * q j ⦄ := by
  unfold e.plain.mle
  have hl : a.len.val = n := by simpa using ha.1
  have hl' : t.len.val = m := by simpa using ht.1
  step with one_shl a.len (by omega) as ⟨w, hw⟩
  have : t.len ≤ w := by rw [UScalar.le_equiv, hw, hl, hl']; exact hm
  step
  step as ⟨one, h1⟩
  step with eq_table_scaled_spec a one ha hn as ⟨v, hv⟩
  refine WP.spec_mono (dot_spec t _ ht (by simpa using hv)) fun r h => ?_
  rw [h, min_eq_left hm]
  exact sum_congr rfl fun j _ => by rw [h1, one_mul, mul_comm]
theorem products_before_spec (a : Slice e.E) (ha : Pt IsL a.val n p) : e.products_before a ⦃ v all =>
    Pt IsL v.val n (fun i => ∏ j ∈ range i, p j) ∧ toL all = ∏ j ∈ range n, p j ⦄ := by
  unfold e.products_before e.products_before_loop
  have hl : a.len.val = n := by simpa using ha.1
  step as ⟨one, h1⟩
  refine range_loop _ n (fun i (x : alloc.vec.Vec e.E × e.E) =>
    Pt IsL x.1.val i (fun i => ∏ j ∈ range i, p j) ∧ toL x.2 = ∏ j ∈ range i, p j) _ _ _ hl (by simp)
    ⟨Pt.nil, by simp [h1]⟩ ?_ ?_
  · rintro i it it' ⟨v, x⟩ hi h ⟨hv, hx⟩
    simp only [e.products_before_loop.body, h, bind_tc_ok]
    have : v.val.length < Usize.max := by have := hv.1; scalar_tac
    step as ⟨w, hw⟩
    step with slice_get ha i hi as ⟨u, hu⟩
    step as ⟨z, hz⟩
    refine ⟨(w, z), rfl, ?_, by rw [hz, hx, hu, prod_range_succ]⟩
    rw [hw]
    exact (hv.push hx).congr fun j _ => by rw [Function.update_eq_self]
  · rintro it ⟨v, x⟩ h hx
    simp only [e.products_before_loop.body, h, bind_tc_ok, WP.spec_ok]
    exact ⟨(v, x), rfl, hx⟩
theorem inverses_spec (a : Slice e.E) (ha : Pt IsL a.val n p) : e.inverses a ⦃ r =>
    match r with
    | some v => (∀ i < n, p i ≠ 0) ∧ Pt IsL v.val n fun i => (p i)⁻¹
    | none => ¬ ∀ i < n, p i ≠ 0 ⦄ := by
  unfold e.inverses e.inverses_loop
  have hl : a.len.val = n := by simpa using ha.1
  step with products_before_spec a ha as ⟨out, all, ho, hall⟩
  step as ⟨b, hb⟩
  rw [toL_ZERO, hall, prod_eq_zero_iff] at hb
  split
  · obtain ⟨i, hi, h0⟩ := hb.1 ‹_›
    exact (WP.spec_ok _).2 fun h => h i (mem_range.1 hi) h0
  have hp : ∀ i < n, p i ≠ 0 := fun i hi h0 => ‹¬ _› (hb.2 ⟨i, mem_range.2 hi, h0⟩)
  step as ⟨inv, hinv⟩
  refine WP.spec_bind (range_loop _ n (fun j (x : alloc.vec.Vec e.E × e.E) =>
    Pt IsL x.1.val n (fun i => if i < n - j then ∏ l ∈ range i, p l else (p i)⁻¹) ∧ toL x.2 = (∏ l ∈ range (n - j), p l)⁻¹)
    (fun v => Pt IsL v.val n fun i => (p i)⁻¹) _ _ hl (by simp)
    ⟨ho.congr fun i hi => by simp [hi], by simp [hinv, hall]⟩ ?_ ?_) fun v hv => (WP.spec_ok _).2 ⟨hp, hv⟩
  · rintro j it it' ⟨v, x⟩ hj h ⟨hv, hx⟩
    dsimp only at hv hx
    simp only [e.inverses_loop.body, h, bind_tc_ok, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
    have hvl : v.val.length = n := hv.1
    step as ⟨i, hi⟩
    step as ⟨k, hk⟩
    have hk' : n - j.val = k.val + 1 := by omega
    step as ⟨u, hu⟩
    have eu : toL u = ∏ l ∈ range k.val, p l := by
      have := hv.get (i := k.val) (by omega)
      rw [if_pos (by omega)] at this
      exact hu ▸ this
    step as ⟨own, hown⟩
    step as ⟨_, back, _, hback⟩
    step with slice_get ha k (by omega) as ⟨w, hw⟩
    step as ⟨y, hy⟩
    have h0 : ∏ l ∈ range k.val, p l ≠ 0 := prod_ne_zero_iff.2 fun l hl => hp l (by have := mem_range.1 hl; omega)
    have h1 := hp k.val (by omega)
    rw [hk', prod_range_succ] at hx
    refine ⟨(back own, y), rfl, ?_, ?_⟩
    · have : toL own = (p k.val)⁻¹ := by rw [hown, eu, hx]; field_simp
      rw [hback]
      show Pt IsL (v.set k own).val _ _
      rw [alloc.vec.Vec.set_val_eq]
      refine (hv.set (k := k.val) this).congr fun l _ => ?_
      by_cases c : l = k.val
      · rw [c, Function.update_self, if_neg (by omega)]
      · rw [Function.update_of_ne c]; exact if_congr (by omega) rfl rfl
    · rw [hy, hx, hw, show n - (j.val + 1) = k.val by omega]; field_simp
  · rintro it ⟨v, x⟩ h hx
    simp only [e.inverses_loop.body, h, bind_tc_ok, WP.spec_ok]
    exact ⟨v, rfl, hx.1.congr fun i _ => by simp⟩

theorem need_eq (b : Bool) (c : check.Check) : need b c = ok (if b then .Ok () else .Err c) := by
  cases b <;> rfl
theorem need_equal_spec (a b : e.E) (c : check.Check) :
    need_equal a b c ⦃ r => r = if toL a = toL b then .Ok () else .Err c ⦄ := by
  unfold need_equal
  step as ⟨x, hx⟩
  rw [need_eq, WP.spec_ok]
  exact if_congr hx rfl rfl
theorem joined_spec {T : Type} (i : core.marker.Copy T) (hi : ∀ x, i.cloneInst.clone x = ok x) (a b : Slice T)
    (h : a.length + b.length ≤ Usize.max) : joined i a b ⦃ r => r.val = a.val ++ b.val ⦄ := by
  unfold joined
  step with alloc.slice.Slice.to_vec_spec _ a (fun x _ => hi x) as ⟨v, hv⟩
  subst hv
  exact Rust.extend_spec' _ hi v b h

end Refine.FlatRegistered.Code
