import Refine.RimeOpen.Proof.Links
import Refine.Rime.Proof.Keycheck.Gram
import Refine.Rime.Proof.Arith
import Refine.Rime.Proof.Keycheck
/-! # spread.rs: the tests Short and Spread -/
noncomputable section
namespace Rime.Tie.OpenTie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Rime.Open
open Common hiding fixed
open Rime.Tie.Key (or_neg)
open Rime.Tie.Kern (index_get slice_get cast_32_64 wrapping_add_i64)

theorem mul_sparse_spec (c p : Poly) {w B : ℕ} (hc : Chal w c) (hp : In1 (-B) (B + 1) p) (h : w * B < 2 ^ 31) (hB : B < 2 ^ 31) :
    arith.mul_sparse c p ⦃ r => pz r = times (pz c) (pz p) ⦄ := by
  unfold arith.mul_sparse
  refine spec_bind (turns_spec c) fun t ht => mul_turns_spec t p ht hc.1 (fun k hk => ?_) fun k => ?_
  · have := hp k hk; omega
  · have := times_le hc.sum_le (fun k => show |pz p k| ≤ B by have := hp k k.isLt; rw [abs_le, pz]; omega) k
    push_cast at this; omega

theorem mul_sparse_sum (c p : Poly) {w B : ℕ} (hc1 : ∀ k, |pz c k| ≤ 1) (hc2 : ∑ k, |pz c k| ≤ w) (hp : In1 (-B) (B + 1) p)
    (h : w * B < 2 ^ 31) (hB : B < 2 ^ 31) : arith.mul_sparse c p ⦃ r => pz r = times (pz c) (pz p) ⦄ := by
  unfold arith.mul_sparse
  refine spec_bind (turns_spec c) fun t ht => mul_turns_spec t p ht hc1 (fun k hk => ?_) fun k => ?_
  · have := hp k hk; omega
  · have := times_le hc2 (fun k => show |pz p k| ≤ B by have := hp k k.isLt; rw [abs_le, pz]; omega) k
    push_cast at this; omega
theorem sum_abs_conj (c : Fin 256 → ℤ) : ∑ k, |conj c k| = ∑ k, |c k| := by
  have : ∀ k, |conj c k| = |c (-k)| := fun k => by unfold conj; split_ifs with h <;> simp [h, abs_neg]
  simp only [this]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun k => rfl
theorem abs_conj_le (c : Fin 256 → ℤ) (h : ∀ k, |c k| ≤ 1) (k : Fin 256) : |conj c k| ≤ 1 := by
  unfold conj; split_ifs <;> simp [abs_neg, h]
theorem wrapping_sub_i64 (x y : I64) (h : (x.val - y.val).natAbs < 2 ^ 63) : (core.num.I64.wrapping_sub x y).val = x.val - y.val := by
  rw [core.num.I64.wrapping_sub_val_eq]; exact Int.bmod_eq_of_le (by omega) (by omega)

theorem outside_poly_spec (p : Poly) (bound : I64) (hb : 0 ≤ bound.val ∧ bound.val < 2 ^ 40) :
    spread.outside_poly p bound ⦃ o => o.val < 0 ↔ ∃ k < 256, bound.val < |co1 p k| ⦄ := by
  unfold spread.outside_poly spread.outside_poly_loop
  refine range_loop _ 256 (fun i (o : I64) => o.val < 0 ↔ ∃ k < i, bound.val < |co1 p k|) _ _ _ rfl (by simp) (by simp) ?_ ?_
  · rintro i it it' o hi e h
    unfold spread.outside_poly_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (index_get p i (by simpa using hi)) fun x hx => ?_
    simp only [Std.lift, bind_tc_ok]
    have hc := cast_32_64 x
    generalize IScalar.cast .I64 x = y at hc ⊢
    have hx' : y.val = co1 p i.val := by rw [hc, hx]; rfl
    have hy : |y.val| ≤ 2 ^ 31 := by rw [hc]; have := x.hBounds; rw [abs_le]; constructor <;> scalar_tac
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [or_neg, h, or_neg, wrapping_sub_i64 _ _ (by rw [abs_le] at hy; omega), wrapping_add_i64 _ _ (by rw [abs_le] at hy; omega), hx']
    constructor
    · rintro (⟨k, hk, h1⟩ | h2 | h3)
      · exact ⟨k, by omega, h1⟩
      · exact ⟨i.val, by omega, by rw [lt_abs]; left; omega⟩
      · exact ⟨i.val, by omega, by rw [lt_abs]; right; omega⟩
    · rintro ⟨k, hk, h1⟩
      by_cases q : k = i.val
      · subst q; rw [lt_abs] at h1; omega
      · exact .inl ⟨k, by omega, h1⟩
  · intro it o e h
    unfold spread.outside_poly_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem within_spec (v : Slice Poly) (bound : I64) (hb : 0 ≤ bound.val ∧ bound.val < 2 ^ 40) :
    spread.within v bound ⦃ r => r.val = if ∀ i < 256 * v.val.length, |coef v.val i| ≤ bound.val then 1 else 0 ⦄ := by
  unfold spread.within spread.within_loop
  refine spec_bind (range_loop (post := fun o : I64 => o.val < 0 ↔ ∃ l < v.val.length, ∃ k < 256, bound.val < |co1 v.val[l]! k|) _
    v.val.length (fun i (o : I64) => o.val < 0 ↔ ∃ l < i, ∃ k < 256, bound.val < |co1 v.val[l]! k|) _ _ (by simp [Slice.len])
    (by simp) (by simp) ?_ ?_) fun o ho => ?_
  · rintro l it it' o hl e h
    unfold spread.within_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_get v l hl) fun a ha => spec_bind (outside_poly_spec a bound hb) fun d hd => ?_
    simp only [Std.lift, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [or_neg, h, hd, ha]
    constructor
    · rintro (⟨m, hm, h1⟩ | ⟨k, hk, h2⟩)
      · exact ⟨m, by omega, h1⟩
      · exact ⟨l.val, by omega, k, hk, h2⟩
    · rintro ⟨m, hm, k, hk, h1⟩
      by_cases q : m = l.val
      · subst q; exact .inr ⟨k, hk, h1⟩
      · exact .inl ⟨m, by omega, k, hk, h1⟩
  · intro it o e h
    unfold spread.within_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  · simp only [core.hint.black_box, bind_tc_ok, Std.lift]
    have hu : (IScalar.hcast .U64 o).val = (o.val % 2 ^ 64).toNat := by rw [IScalar.hcast_val_eq]; rfl
    generalize IScalar.hcast .U64 o = u at hu ⊢
    step as ⟨s, hs⟩
    have hs' : s.val = if o.val < 0 then 1 else 0 := by
      rw [hs, hu, Nat.shiftRight_eq_div_pow]
      have h1 : -2 ^ 63 ≤ o.val ∧ o.val < 2 ^ 63 := by scalar_tac
      split_ifs <;> omega
    have hc : (UScalar.cast .U8 s).val = s.val := by rw [UScalar.cast_val_eq]; split_ifs at hs' <;> simp [hs']
    rw [UScalar.val_xor, hc, hs']
    have key : (∀ i < 256 * v.val.length, |coef v.val i| ≤ bound.val) ↔ ¬ o.val < 0 := by
      rw [ho]; push_neg
      constructor
      · intro h l hl k hk
        have := h (256 * l + k) (by omega)
        rwa [coef_at _ _ hk] at this
      · intro h i hi
        unfold coef
        exact h _ (by omega) _ (by omega)
    by_cases q : o.val < 0
    · simp [q, key]
    · simp [q, key]

theorem all_small {n : ℕ} (v : List Poly) (hv : v.length = n) (B : ℕ) :
    (∀ i < 256 * v.length, |coef v i| ≤ (B : ℤ)) ↔ size (vz n v) ≤ B := by
  rw [← small_iff_size]
  constructor
  · intro h i
    have := h i.val (by rw [hv]; have := i.isLt; omega)
    have e := Int.abs_eq_natAbs (coef v i.val)
    simp only [vz]; omega
  · intro h i hi
    have := h ⟨i, by rw [← hv]; omega⟩
    have e := Int.abs_eq_natAbs (coef v i)
    simp only [vz] at this; omega

theorem short_spec {P : Place} (hP : Sane P) (v : U64) (hv : v.val = P.V) (z res : Slice Poly) (hz : z.val.length = 5)
    (hr : res.val.length = 6) : spread.short v z res ⦃ r => r.val = (short P (vz 5 z.val) (vz 6 res.val)).toNat ⦄ := by
  obtain ⟨-, hV, -⟩ := hP
  unfold spread.short
  step as ⟨a, ha⟩
  step with isqrt_spec a (by rw [ha, hv]; omega) as ⟨b, hb⟩
  try simp only [Std.lift, bind_tc_ok]
  have hb' : (UScalar.hcast .I64 b).val = (1058 * P.V).sqrt := by
    have : (1058 * P.V).sqrt < 2 ^ 20 := Nat.sqrt_lt'.2 (by omega)
    rw [UScalar.hcast_val_eq, hb, ha, hv]
    exact Int.bmod_eq_of_le (by simp only [IScalarTy.numBits]; omega) (by simp only [IScalarTy.numBits]; omega)
  have s1 : (1058 * P.V).sqrt < 2 ^ 20 := Nat.sqrt_lt'.2 (by omega)
  refine spec_bind (within_spec z _ ⟨by rw [hb']; omega, by rw [hb']; omega⟩) fun c hc => ?_
  step as ⟨d, hd⟩
  step as ⟨e, he⟩
  step with isqrt_spec e (by rw [he, hd, hv]; omega) as ⟨f, hf⟩
  try simp only [Std.lift, bind_tc_ok]
  have s2 : (529 * P.V / 16).sqrt < 2 ^ 20 := Nat.sqrt_lt'.2 (by omega)
  have hf' : (UScalar.hcast .I64 f).val = (529 * P.V / 16).sqrt := by
    rw [UScalar.hcast_val_eq, hf, he, hd, hv]
    exact Int.bmod_eq_of_le (by simp only [IScalarTy.numBits]; omega) (by simp only [IScalarTy.numBits]; omega)
  step as ⟨g, hg⟩
  refine spec_bind (within_spec res _ ⟨by rw [hg, hf']; omega, by rw [hg, hf']; omega⟩) fun w hw => (spec_ok _).2 ?_
  rw [UScalar.val_and, hc, hw, hb', hg, hf']
  have e1 := all_small z.val hz ((1058 * P.V).sqrt)
  have e2 := all_small res.val hr ((529 * P.V / 16).sqrt + 2 ^ 12)
  push_cast at e1 e2
  unfold Rime.short
  by_cases q1 : size (vz 5 z.val) ≤ (1058 * P.V).sqrt <;> by_cases q2 : size (vz 6 res.val) ≤ (529 * P.V / 16).sqrt + 4096 <;>
    simp [q1, q2, e1, e2]

theorem clone_i64 (x : I64) : core.clone.CloneI64.clone x = ok x := rfl
theorem zero_rows (n : Usize) : alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64) (Array.repeat 256#usize 0#i64) n
    ⦃ v => v.val = List.replicate n.val (Array.repeat 256#usize 0#i64) ⦄ := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI64 (Array.repeat 256#usize 0#i64)
    fun x _ => clone_i64 x)
  exact spec_mono (alloc.vec.from_elem_spec _ _ n e) fun v h => h.1
theorem zero_at (n : ℕ) (l k : ℕ) (hl : l < n) : (((List.replicate n (Array.repeat 256#usize 0#i64))[l]!).val[k]!).val = 0 := by
  rw [getElem!_pos _ l (by rw [List.length_replicate]; exact hl), List.getElem_replicate, Array.repeat_val]
  by_cases hk : k < 256
  · rw [getElem!_pos _ k (by rw [List.length_replicate]; exact hk), List.getElem_replicate]; rfl
  · rw [getElem!_neg _ k (by rw [List.length_replicate]; exact hk)]; rfl
theorem sums_new {l : params.Level} (hl : Is65 l) : spread.Sums.new l ⦃ s => IsSums s [] ⦄ := by
  unfold spread.Sums.new
  refine spec_bind (zero_rows l.l) fun v hv => spec_bind (wiped_spec _ v) fun one h1 => ?_
  refine spec_bind (zero_rows l.k) fun v' hv' => spec_bind (wiped_spec _ v') fun two h2 => ?_
  refine spec_bind (wiped_spec _ 0#u64) fun c hc => (spec_ok _).2 ⟨by rw [hc]; rfl, ⟨?_, ?_⟩, fun i => ?_, fun i => ?_, by simp⟩
  · rw [h1, hv, List.length_replicate, hl.l']
  · rw [h2, hv', List.length_replicate, hl.k]
  · rw [h1, hv, zero_at _ _ _ (by rw [hl.l']; omega)]; rfl
  · rw [h2, hv', zero_at _ _ _ (by rw [hl.k]; omega)]; rfl
/-- Entry k of row l. -/
def ent (u : List (Array I64 256#usize)) (l k : ℕ) : ℤ := ((u[l]!).val[k]!).val
theorem and_mask (x m : I64) (hm : m.val = -1 ∨ m.val = 0) : (x &&& m).val = if m.val = -1 then x.val else 0 := by
  show (x.bv &&& m.bv).toInt = _
  rcases hm with h | h
  · have hb : m.bv = BitVec.allOnes 64 := BitVec.toInt_inj.1 (by rw [show m.bv.toInt = m.val from rfl, h]; rfl)
    rw [hb, BitVec.and_allOnes, if_pos h]; rfl
  · have hb : m.bv = 0#64 := BitVec.toInt_inj.1 (by rw [show m.bv.toInt = m.val from rfl, h]; rfl)
    rw [hb, BitVec.and_zero, if_neg (by omega)]; rfl
theorem add_masked_spec (row : Array I64 256#usize) (p : Poly) (mask : I64) (hm : mask.val = -1 ∨ mask.val = 0)
    (h : ∀ k < 256, |(row.val[k]!).val + co1 p k| < 2 ^ 62 ∧ |(row.val[k]!).val| < 2 ^ 62) :
    spread.add_masked row p mask ⦃ r => ∀ k < 256, (r.val[k]!).val = (row.val[k]!).val + if mask.val = -1 then co1 p k else 0 ⦄ := by
  unfold spread.add_masked spread.add_masked_loop
  refine range_loop _ 256 (fun i (r : Array I64 256#usize) => ∀ k < 256, (r.val[k]!).val =
      (row.val[k]!).val + if mask.val = -1 ∧ k < i then co1 p k else 0) _ _ _ rfl (by simp) (fun k _ => by simp) ?_ ?_
  · rintro i it it' r hi e hr
    unfold spread.add_masked_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (index_get r i (by simpa using hi)) fun a ha => spec_bind (index_get p i (by simpa using hi)) fun x hx => ?_
    simp only [Std.lift, bind_tc_ok]
    have hc := cast_32_64 x
    generalize IScalar.cast .I64 x = y at hc ⊢
    have hy : (y &&& mask).val = if mask.val = -1 then co1 p i.val else 0 := by rw [and_mask _ _ hm, hc, hx]; rfl
    have ha' : a.val = (row.val[i.val]!).val := by rw [ha, hr i.val hi, if_neg (by omega), add_zero]
    refine spec_bind (Array.update_spec r i _ (by simpa using hi)) fun r' hr' => (spec_ok _).2 ⟨_, rfl, fun k hk => ?_⟩
    rw [hr', Kern.get_set r i _ (by simpa using hi)]
    by_cases q : k = i.val
    · rw [if_pos q]; subst q
      have hw : (core.num.I64.wrapping_add a (y &&& mask)).val = a.val + (y &&& mask).val :=
        wrapping_add_i64 _ _ (by
          obtain ⟨h1, h2⟩ := h i.val hi
          rw [abs_lt] at h1 h2; rw [hy, ha']; split_ifs <;> omega)
      rw [hw, hy, ha']
      by_cases hm' : mask.val = -1 <;> simp [hm']
    · rw [if_neg q, hr k hk]
      by_cases hm' : mask.val = -1
      · simp only [hm', true_and, show (k < i.val + 1 ↔ k < i.val) by omega]
      · simp [hm']
  · intro it r e hr
    unfold spread.add_masked_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun k hk => by rw [hr k hk]; simp [hk]⟩
theorem slice_put {T : Type} (v : Slice T) (i : Usize) (h : i.val < v.val.length) :
    Slice.index_mut_usize v i ⦃ x back => x = v.val[i.val] ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ := by
  step as ⟨x, back, h1, h2⟩
  exact ⟨h1, fun y => by rw [h2]; simp⟩
theorem add_rows_spec (u : Slice (Array I64 256#usize)) (c : Poly) (hc1 : ∀ k, |pz c k| ≤ 1) (hc2 : ∑ k, |pz c k| ≤ 49)
    (x : Slice Poly) (hx : x.val.length ≤ u.val.length) (hx' : In (-(2 ^ 25)) (2 ^ 25 + 1) x.val) (mask : I64)
    (hm : mask.val = -1 ∨ mask.val = 0) (hu : ∀ l < u.val.length, ∀ k < 256, |ent u.val l k| ≤ 2 ^ 61) :
    spread.add_rows u c x mask ⦃ r => r.val.length = u.val.length ∧ ∀ l < u.val.length, ∀ k (hk : k < 256),
      ent r.val l k = ent u.val l k + if mask.val = -1 ∧ l < x.val.length then times (pz c) (pz x.val[l]!) ⟨k, hk⟩ else 0 ⦄ := by
  unfold spread.add_rows spread.add_rows_loop
  refine spec_bind (wiped_spec _ _) fun product _ => ?_
  have bound (l : ℕ) (hl : l < x.val.length) (k : Fin 256) : |times (pz c) (pz x.val[l]!) k| ≤ 49 * 2 ^ 25 :=
    times_le hc2 (fun k => by have := hx' _ (get_mem hl) k k.isLt; rw [abs_le, pz]; push_cast at this ⊢; omega) k
  refine range_loop _ x.val.length (fun i (s : Slice (Array I64 256#usize) × wipe.Wiped Poly) => s.1.val.length = u.val.length ∧
    ∀ l < u.val.length, ∀ k (hk : k < 256), ent s.1.val l k = ent u.val l k +
      if mask.val = -1 ∧ l < i then times (pz c) (pz x.val[l]!) ⟨k, hk⟩ else 0) _ _ _ (by simp [Slice.len]) (by simp)
    ⟨rfl, fun l _ k _ => by simp⟩ ?_ ?_
  · rintro i it it' ⟨s, pr⟩ hi e ⟨h1, h2⟩
    unfold spread.add_rows_loop.body
    dsimp only at h1 h2 ⊢
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_get x i hi) fun a ha => ?_
    refine spec_bind (mul_sparse_sum c a hc1 hc2 (B := 2 ^ 25) (by rw [ha]; exact hx' _ (get_mem hi)) (by norm_num) (by norm_num))
      fun a1 h3 => ?_
    refine spec_bind (slice_put s i (by omega)) fun ⟨a2, back⟩ ⟨h4, h5⟩ => ?_
    have row_at : ∀ k < 256, (a2.val[k]!).val = ent s.val i.val k := fun k hk => by rw [h4, ent, getElem!_pos s.val i.val (by omega)]
    refine spec_bind (add_masked_spec a2 a1 mask hm fun k hk => ?_) fun a3 h6 => (spec_ok _).2 ⟨_, rfl, by rw [h5]; simp [h1], ?_⟩
    · rw [row_at k hk, h2 i.val (by omega) k hk]
      have := hu i.val (by omega) k hk
      have h7 : co1 a1 k = times (pz c) (pz x.val[i.val]!) ⟨k, hk⟩ := by rw [← ha, show co1 a1 k = pz a1 ⟨k, hk⟩ from rfl, h3]
      have := bound i.val hi ⟨k, hk⟩
      rw [h7]; rw [abs_le] at *; split_ifs <;> constructor <;> rw [abs_lt] <;> constructor <;> omega
    · intro l hl k hk
      rw [h5, ent]
      have h7 : co1 a1 k = times (pz c) (pz x.val[i.val]!) ⟨k, hk⟩ := by rw [← ha, show co1 a1 k = pz a1 ⟨k, hk⟩ from rfl, h3]
      by_cases q : l = i.val
      · subst q
        rw [Rime.Tie.get_set _ _ _ _ (by omega), if_pos rfl, h6 k hk, row_at k hk, h2 _ hl k hk, h7]
        by_cases hm' : mask.val = -1 <;> simp [hm']
      · rw [Rime.Tie.get_set _ _ _ _ (by omega), if_neg q]
        show ent s.val l k = _
        rw [h2 l hl k hk]
        by_cases hm' : mask.val = -1
        · simp only [hm', true_and, show (l < i.val + 1 ↔ l < i.val) by omega]
        · simp [hm']
  · rintro it ⟨s, pr⟩ e ⟨h1, h2⟩
    unfold spread.add_rows_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
theorem sum_abs_le {α : Type} (l : List α) (f : α → ℤ) (B : ℤ) (h : ∀ a ∈ l, |f a| ≤ B) : |(l.map f).sum| ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    have := abs_add_le (f a) (l.map f).sum
    push_cast; linarith
theorem sums_add {s : spread.Sums} {l} (hs : IsSums s l) (hl : l.length < 256) (c : Poly) (hc : Chal 49 c) (z res : Slice Poly)
    (hz : z.val.length = 5 ∧ In (-(2 ^ 25)) (2 ^ 25 + 1) z.val) (hr : res.val.length = 6 ∧ In (-(2 ^ 25)) (2 ^ 25 + 1) res.val)
    (take : U8) (ht : take.val ≤ 1) : spread.Sums.add s c z res take
      ⦃ s' => IsSums s' (if take.val = 1 then l ++ [(pz c, vz 5 z.val, vz 6 res.val)] else l) ⦄ := by
  unfold spread.Sums.add
  refine spec_bind (conj_spec c fun k hk => by have := hc.1 ⟨k, hk⟩; simp only [pz, abs_le] at this; omega) fun back hb => ?_
  have b1 : ∀ k, |pz back k| ≤ 1 := fun k => by rw [hb]; exact abs_conj_le _ hc.1 k
  have b2 : ∑ k, |pz back k| ≤ 49 := by rw [hb, sum_abs_conj]; exact_mod_cast hc.sum_le
  simp only [Std.lift, bind_tc_ok, core.hint.black_box, alloc.vec.Vec.deref_mut]
  have hi : (UScalar.hcast .I64 take).val = take.val := by
    rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp only [IScalarTy.numBits]; omega) (by simp only [IScalarTy.numBits]; omega)
  have hmask : (core.num.I64.wrapping_sub 0#i64 (UScalar.hcast .I64 take)).val = -take.val := by
    rw [wrapping_sub_i64 _ _ (by rw [hi]; simp; omega), hi]; simp
  generalize core.num.I64.wrapping_sub 0#i64 (UScalar.hcast .I64 take) = mask at hmask ⊢
  have hm : mask.val = -1 ∨ mask.val = 0 := by rw [hmask]; omega
  have v1 : s.one.slice.val = s.one.val := rfl
  have v2 : s.two.slice.val = s.two.val := rfl
  have small (n : ℕ) (u : List (Array I64 256#usize)) (f : _ → Vec n ℤ) (hu : ∀ i : Fin (n * 256), ((u[i.val / 256]!).val[i.val % 256]!).val =
      (l.map fun a => f a i).sum) (hf : ∀ a ∈ l, ∀ i, |f a i| ≤ 2 ^ 31) (hn : u.length = n) : ∀ m < u.length, ∀ k < 256, |ent u m k| ≤ 2 ^ 61 := by
    intro m hm k hk
    have e := hu ⟨256 * m + k, by rw [← hn]; omega⟩
    simp only [show (256 * m + k) / 256 = m by omega, show (256 * m + k) % 256 = k by omega] at e
    rw [ent, e]
    refine (sum_abs_le l _ (2 ^ 31) fun a ha => hf a ha _).trans ?_
    have : (l.length : ℤ) ≤ 255 := by omega
    nlinarith
  refine spec_bind (add_rows_spec _ back b1 b2 z (by rw [v1, hz.1, hs.sized.1]) hz.2 mask hm
    (by rw [v1]; exact small 5 _ _ hs.one (fun a ha i => (hs.small a ha).1 i) hs.sized.1)) fun s1 ⟨g1, g2⟩ => ?_
  refine spec_bind (add_rows_spec _ back b1 b2 res (by rw [v2, hr.1, hs.sized.2]) hr.2 mask hm
    (by rw [v2]; exact small 6 _ _ hs.two (fun a ha i => (hs.small a ha).2 i) hs.sized.2)) fun s2 ⟨g3, g4⟩ => ?_
  have hc' : (UScalar.cast .U64 take).val = take.val := by rw [UScalar.cast_val_eq]; simp; omega
  refine spec_bind (U64.add_spec (by rw [hc', hs.count]; scalar_tac)) fun cnt hcnt => (spec_ok _).2 ?_
  have e1 : ∀ i : Fin (5 * 256), (((s1.val)[i.val / 256]!).val[i.val % 256]!).val = ent s.one.val (i.val / 256) (i.val % 256) +
      if mask.val = -1 then Common.scale (conj (pz c)) (vz 5 z.val) i else 0 := fun i => by
    have := g2 (i.val / 256) (by rw [v1, hs.sized.1]; omega) (i.val % 256) (by omega)
    rw [v1, hz.1, if_congr (show mask.val = -1 ∧ i.val / 256 < 5 ↔ mask.val = -1 by omega) rfl rfl] at this
    rw [← ent, this, scale_vz, ← hb]; rfl
  have e2 : ∀ i : Fin (6 * 256), (((s2.val)[i.val / 256]!).val[i.val % 256]!).val = ent s.two.val (i.val / 256) (i.val % 256) +
      if mask.val = -1 then Common.scale (conj (pz c)) (vz 6 res.val) i else 0 := fun i => by
    have := g4 (i.val / 256) (by rw [v2, hs.sized.2]; omega) (i.val % 256) (by omega)
    rw [v2, hr.1, if_congr (show mask.val = -1 ∧ i.val / 256 < 6 ↔ mask.val = -1 by omega) rfl rfl] at this
    rw [← ent, this, scale_vz, ← hb]; rfl
  have bnd (n : ℕ) (v : List Poly) (hv : v.length = n) (hin : In (-(2 ^ 25)) (2 ^ 25 + 1) v) (i : Fin (n * 256)) :
      |Common.scale (conj (pz c)) (vz n v) i| ≤ 2 ^ 31 := by
    rw [scale_vz]
    have := times_le (w := 49) (B := 2 ^ 25) (c := conj (pz c)) (p := pz v[i.val / 256]!) (by rw [sum_abs_conj]; exact_mod_cast hc.sum_le)
      (fun k => by have := hin _ (get_mem (show i.val / 256 < v.length by rw [hv]; omega)) k k.isLt; simp only [abs_le, pz]; push_cast at this ⊢; omega) i.modNat
    push_cast at this; omega
  by_cases htk : take.val = 1
  · have hm1 : mask.val = -1 := by rw [hmask, htk]; rfl
    rw [if_pos htk]
    refine ⟨by rw [hcnt, hc', hs.count, htk]; simp, ⟨by show s1.val.length = 5; rw [g1, v1, hs.sized.1],
      by show s2.val.length = 6; rw [g3, v2, hs.sized.2]⟩, fun i => ?_, fun i => ?_, fun a ha => ?_⟩
    · show (((s1.val)[i.val / 256]!).val[i.val % 256]!).val = _
      rw [e1, if_pos hm1, List.map_append, List.sum_append, ent, hs.one i]; simp
    · show (((s2.val)[i.val / 256]!).val[i.val % 256]!).val = _
      rw [e2, if_pos hm1, List.map_append, List.sum_append, ent, hs.two i]; simp
    · rcases List.mem_append.1 ha with ha | ha
      · exact hs.small a ha
      · simp only [List.mem_singleton] at ha; subst ha
        exact ⟨bnd 5 z.val hz.1 hz.2, bnd 6 res.val hr.1 hr.2⟩
  · have hm0 : mask.val ≠ -1 := by rw [hmask]; omega
    have ht0 : take.val = 0 := by omega
    rw [if_neg htk]
    refine ⟨by rw [hcnt, hc', hs.count, ht0]; simp, ⟨by show s1.val.length = 5; rw [g1, v1, hs.sized.1],
      by show s2.val.length = 6; rw [g3, v2, hs.sized.2]⟩, fun i => ?_, fun i => ?_, hs.small⟩
    · show (((s1.val)[i.val / 256]!).val[i.val % 256]!).val = _
      rw [e1, if_neg hm0, add_zero, ent, hs.one i]
    · show (((s2.val)[i.val / 256]!).val[i.val % 256]!).val = _
      rw [e2, if_neg hm0, add_zero, ent, hs.two i]
theorem sum_rows_n {M : Type} [AddCommMonoid M] (n : ℕ) (F : ℕ → ℕ → M) :
    ∑ l ∈ Finset.range n, ∑ i ∈ Finset.range 256, F l i = ∑ p : Fin (n * 256), F p.divNat p.modNat := by
  simp only [Finset.sum_range]
  rw [← Fintype.sum_prod_type' (fun (l : Fin n) (i : Fin 256) => F l i)]
  exact (Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl).symm
theorem square_row_spec (row : Array I64 256#usize) (h : ∀ k < 256, |(row.val[k]!).val| ≤ 2 ^ 40) :
    spread.square_row row ⦃ r => (r.val : ℤ) = ∑ k ∈ Finset.range 256, (row.val[k]!).val ^ 2 ⦄ := by
  unfold spread.square_row spread.square_row_loop
  refine range_loop _ 256 (fun i (s : U128) => (s.val : ℤ) = ∑ k ∈ Finset.range i, (row.val[k]!).val ^ 2) _ _ _ rfl (by simp) (by simp) ?_ ?_
  · rintro i it it' s hi e hs
    unfold spread.square_row_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (index_get row i (by simpa using hi)) fun a ha => ?_
    try simp only [Std.lift, bind_tc_ok]
    have hc := Key.cast_64_128 a
    generalize IScalar.cast .I128 a = b at hc ⊢
    have hb : |b.val| ≤ 2 ^ 40 := by rw [hc, ha]; exact h i.val hi
    have hsq : b.val * b.val = (row.val[i.val]!).val ^ 2 := by rw [hc, ha]; ring
    refine spec_bind (index_get row i (by simpa using hi)) fun a2 ha2 => ?_
    try simp only [Std.lift, bind_tc_ok]
    have hc2 := Key.cast_64_128 a2
    generalize IScalar.cast .I128 a2 = b2 at hc2 ⊢
    have hbb : b2.val = b.val := by rw [hc2, hc, ha, ha2]
    have hs' : (s.val : ℤ) ≤ i.val * 2 ^ 80 := by
      rw [hs]
      calc ∑ k ∈ Finset.range i.val, (row.val[k]!).val ^ 2 ≤ ∑ k ∈ Finset.range i.val, (2 : ℤ) ^ 80 :=
            Finset.sum_le_sum fun k hk => by
              have := h k (by simp at hk; omega); rw [abs_le] at this; nlinarith
        _ = i.val * 2 ^ 80 := by simp
    have hb2 : 0 ≤ b.val * b.val ∧ b.val * b.val ≤ 2 ^ 80 := by rw [abs_le] at hb; constructor <;> nlinarith
    have hna : (b.val * b2.val).natAbs < 2 ^ 127 := by
      rw [hbb, Int.natAbs_mul]
      have : b.val.natAbs ≤ 2 ^ 40 := by rw [abs_le] at hb; omega
      calc b.val.natAbs * b.val.natAbs ≤ 2 ^ 40 * 2 ^ 40 := Nat.mul_le_mul this this
        _ < 2 ^ 127 := by norm_num
    refine spec_bind (Key.mul128 hna) fun m hm => ?_
    try simp only [Std.lift, bind_tc_ok]
    have hmu : (IScalar.hcast .U128 m).val = (b.val * b.val).toNat := by
      rw [IScalar.hcast_val_eq, hm, hbb, Int.emod_eq_of_lt hb2.1 (by simp only [UScalarTy.numBits]; omega)]
    refine spec_bind (U128.add_spec (by rw [hmu]; scalar_tac)) fun s' hs'' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hs'', Finset.sum_range_succ, ← hs, ← hsq]; push_cast; rw [hmu, Int.toNat_of_nonneg hb2.1]
  · intro it s e hs
    unfold spread.square_row_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
theorem square_spec (u : Slice (Array I64 256#usize)) (hu : u.val.length ≤ 6) (h : ∀ l < u.val.length, ∀ k < 256, |ent u.val l k| ≤ 2 ^ 40) :
    spread.square u ⦃ r => (r.val : ℤ) = ∑ l ∈ Finset.range u.val.length, ∑ k ∈ Finset.range 256, ent u.val l k ^ 2 ⦄ := by
  unfold spread.square spread.square_loop
  refine range_loop _ u.val.length (fun i (s : U128) => (s.val : ℤ) = ∑ l ∈ Finset.range i, ∑ k ∈ Finset.range 256, ent u.val l k ^ 2 ∧
    (s.val : ℤ) ≤ i * 2 ^ 88) _ _ _ (by simp [Slice.len]) (by simp) (by simp) ?_ ?_
  · rintro i it it' s hi e ⟨hs, hb⟩
    unfold spread.square_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_get u i hi) fun a ha => spec_bind (square_row_spec a fun k hk => by rw [ha]; exact h _ hi k hk) fun r hr => ?_
    have hr' : (r.val : ℤ) ≤ 2 ^ 88 := by
      rw [hr]
      calc ∑ k ∈ Finset.range 256, (a.val[k]!).val ^ 2 ≤ ∑ k ∈ Finset.range 256, (2 : ℤ) ^ 80 :=
            Finset.sum_le_sum fun k hk => by
              have := h i.val hi k (by simp at hk; omega); rw [ent, ← ha, abs_le] at this; nlinarith
        _ = 2 ^ 88 := by norm_num
    refine spec_bind (U128.add_spec (by scalar_tac)) fun s' hs' => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [hs', Finset.sum_range_succ]; push_cast; rw [hs, hr, ha]; rfl
    · rw [hs']; push_cast; linarith
  · intro it s e hs
    unfold spread.square_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs.1⟩
theorem IsSums.sq {s : spread.Sums} {l} (hs : IsSums s l) (hl : l.length ≤ 256) :
    (∀ m < s.one.val.length, ∀ k < 256, |ent s.one.val m k| ≤ 2 ^ 40) ∧ (∀ m < s.two.val.length, ∀ k < 256, |ent s.two.val m k| ≤ 2 ^ 40) ∧
    ∑ m ∈ Finset.range s.one.val.length, ∑ k ∈ Finset.range 256, ent s.one.val m k ^ 2 =
      ∑ i : Fin (5 * 256), (l.map fun a => scale (conj a.1) a.2.1 i).sum ^ 2 ∧
    ∑ m ∈ Finset.range s.two.val.length, ∑ k ∈ Finset.range 256, ent s.two.val m k ^ 2 =
      ∑ i : Fin (6 * 256), (l.map fun a => scale (conj a.1) a.2.2 i).sum ^ 2 := by
  have b1 (i : Fin (5 * 256)) : |(l.map fun a => scale (conj a.1) a.2.1 i).sum| ≤ 2 ^ 40 :=
    (sum_abs_le l _ (2 ^ 31) fun a ha => (hs.small a ha).1 i).trans (by have : (l.length : ℤ) ≤ 256 := by omega
                                                                        nlinarith)
  have b2 (i : Fin (6 * 256)) : |(l.map fun a => scale (conj a.1) a.2.2 i).sum| ≤ 2 ^ 40 :=
    (sum_abs_le l _ (2 ^ 31) fun a ha => (hs.small a ha).2 i).trans (by have : (l.length : ℤ) ≤ 256 := by omega
                                                                        nlinarith)
  have e1 (m k : ℕ) (hm : m < 5) (hk : k < 256) : ent s.one.val m k = (l.map fun a => scale (conj a.1) a.2.1 ⟨256 * m + k, by omega⟩).sum := by
    have := hs.one ⟨256 * m + k, by omega⟩
    simp only [show (256 * m + k) / 256 = m by omega, show (256 * m + k) % 256 = k by omega] at this
    exact this
  have e2 (m k : ℕ) (hm : m < 6) (hk : k < 256) : ent s.two.val m k = (l.map fun a => scale (conj a.1) a.2.2 ⟨256 * m + k, by omega⟩).sum := by
    have := hs.two ⟨256 * m + k, by omega⟩
    simp only [show (256 * m + k) / 256 = m by omega, show (256 * m + k) % 256 = k by omega] at this
    exact this
  rw [hs.sized.1, hs.sized.2]
  refine ⟨fun m hm k hk => by rw [e1 m k hm hk]; exact b1 _, fun m hm k hk => by rw [e2 m k hm hk]; exact b2 _, ?_, ?_⟩
  · rw [sum_rows_n 5 (fun m k => ent s.one.val m k ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    show ent s.one.val (i.val / 256) (i.val % 256) ^ 2 = _
    rw [ent, hs.one i]
  · rw [sum_rows_n 6 (fun m k => ent s.two.val m k ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    show ent s.two.val (i.val / 256) (i.val % 256) ^ 2 = _
    rw [ent, hs.two i]
theorem sums_holds {s : spread.Sums} {l} (hs : IsSums s l) (hl : l.length ≤ 256) {level : params.Level} (h : Is65 level) {P : Place}
    (hP : Sane P) (v : U64) (hv : v.val = P.V) : spread.Sums.holds s level v ⦃ r => r = sumTest P l ⦄ := by
  obtain ⟨q1, q2, q3, q4⟩ := hs.sq hl
  obtain ⟨-, hV, -⟩ := hP
  unfold spread.Sums.holds
  simp only [Std.lift, bind_tc_ok]
  have hcnt : (UScalar.cast .U128 s.count).val = l.length := by rw [UScalar.cast_val_eq, hs.count]; simp; omega
  have hv1 : (UScalar.cast .U128 v).val = P.V := by rw [UScalar.cast_val_eq, hv]; simp; omega
  have htau := h.tau
  have hl' := h.l'
  have hk := h.k
  step as ⟨a1, ha1⟩
  step as ⟨a2, ha2⟩
  step as ⟨a3, ha3⟩
  step with core.num.Usize.div_ceil_spec a3 5#usize (by simp) as ⟨a4, ha4⟩
  have one : (UScalar.cast .U128 a4).val = 75264 := by rw [UScalar.cast_val_eq, ha4, ha3, ha2, ha1, htau, hl']; simp
  step as ⟨b1, hb1⟩
  step as ⟨b2, hb2⟩
  step as ⟨b3, hb3⟩
  step with core.num.Usize.div_ceil_spec b3 5#usize (by simp) as ⟨b4, hb4⟩
  have two : (UScalar.cast .U128 b4).val = 90317 := by rw [UScalar.cast_val_eq, hb4, hb3, hb2, hb1, htau, hk]; simp
  have r1 : (alloc.vec.Vec.deref s.one).val = s.one.val := deref_val _
  have r2 : (alloc.vec.Vec.deref s.two).val = s.two.val := deref_val _
  refine spec_bind (square_spec _ (by rw [r1, hs.sized.1]; omega) (by rw [r1]; exact q1)) fun sq1 hsq1 => ?_
  rw [r1, q3] at hsq1
  refine spec_bind (U128.mul_spec (by rw [one, hcnt]; scalar_tac)) fun c1 hc1 => ?_
  refine spec_bind (U128.mul_spec (by rw [hc1, one, hcnt]; scalar_tac)) fun c2 hc2 => ?_
  have n32 : (32#u128 : U128).val = 32 := rfl
  have n5 : (5592406#u128 : U128).val = 5592406 := rfl
  have m1 : 75264 * l.length * 32 * P.V ≤ 75264 * 256 * 32 * 259000000 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hl) le_rfl) hV
  have m2 : 90317 * l.length * (P.V + 5592406) ≤ 90317 * 256 * (259000000 + 5592406) :=
    Nat.mul_le_mul (Nat.mul_le_mul le_rfl hl) (by omega)
  refine spec_bind (U128.mul_spec (by rw [hc2, hc1, one, hcnt, hv1, n32]; scalar_tac)) fun c3 hc3 => ?_
  refine spec_bind (square_spec _ (by rw [r2, hs.sized.2]) (by rw [r2]; exact q2)) fun sq2 hsq2 => ?_
  rw [r2, q4] at hsq2
  refine spec_bind (U128.mul_spec (by rw [two, hcnt]; scalar_tac)) fun d1 hd1 => ?_
  refine spec_bind (U128.add_spec (by rw [hv1, n5]; scalar_tac)) fun d2 hd2 => ?_
  refine spec_bind (U128.mul_spec (by rw [hd1, hd2, two, hcnt, hv1, n5]; scalar_tac)) fun d3 hd3 => (spec_ok _).2 ?_
  have hc3' : c3.val = 75264 * l.length * 32 * P.V := by rw [hc3, hc2, hc1, one, hcnt, hv1, n32]
  have hd3' : d3.val = 90317 * l.length * (P.V + 5592406) := by rw [hd3, hd1, hd2, two, hcnt, hv1, n5]
  have f1 : (sq1.val ≤ c3.val) ↔ ∑ i : Fin (5 * 256), (l.map fun a => scale (conj a.1) a.2.1 i).sum ^ 2 ≤ (75264 * l.length * 32 * P.V : ℕ) := by
    rw [hc3', ← hsq1]; exact Int.ofNat_le.symm
  have f2 : (sq2.val ≤ d3.val) ↔ ∑ i : Fin (6 * 256), (l.map fun a => scale (conj a.1) a.2.2 i).sum ^ 2 ≤ (90317 * l.length * (P.V + 5592406) : ℕ) := by
    rw [hd3', ← hsq2]; exact Int.ofNat_le.symm
  unfold sumTest
  rw [← decide_eq_decide.2 f1, ← decide_eq_decide.2 f2]
  rfl
end Rime.Tie.OpenTie
