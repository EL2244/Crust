import Rust.NunatakStatelessKeygen.Funs.Extension
import Refine.StatelessKeygen.Proof.Base
import Refine.Mldsa.Proof.Scalar
import Refine.Mldsa.Proof.Basic
import Refine.Nunatak.Proof.Fill
/-! # The arithmetic of K -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 str8 ascii)
open Refine.Nunatak (Rule)

open Finset ControlFlow
open Refine.Nunatak (set_at)

theorem degree : extension.DEGREE.val = 16 := by unfold extension.DEGREE; rfl
theorem branch_spec {α : Type} {c : Prop} [Decidable c] {x y : Result α} {P : α → Prop} (h : c → x ⦃ r => P r ⦄)
    (h' : ¬ c → y ⦃ r => P r ⦄) : (if c then x else y) ⦃ r => P r ⦄ := by
  split_ifs with w
  exacts [h w, h' w]
theorem q_pos : 0 < q := by norm_num [q]
theorem Low.get {l : List U32} (h : Low l) (i : ℕ) : (l[i]!).val < q := by
  by_cases c : i < l.length
  · rw [getElem!_pos l i c]; exact h _ (List.getElem_mem c)
  · rw [getElem!_neg l i c]; exact q_pos
theorem low_of_get {l : List U32} (h : ∀ i < l.length, (l[i]!).val < q) : Low l := fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [← getElem!_pos l i hi]; exact h i hi
theorem vals_get (l : List U32) (i : ℕ) : (vals l)[i]! = ((l[i]!).val : Fq) := by
  by_cases c : i < l.length
  · rw [getElem!_pos _ i (by simpa using c), getElem!_pos l i c]; simp [vals]
  · rw [getElem!_neg _ i (by simpa using c), getElem!_neg l i c]; exact Nat.cast_zero.symm
theorem first_at {α : Type} [Inhabited α] {n i : ℕ} (f : ℕ → α) (hi : i < n) : (first n f)[i]! = f i := by
  rw [getElem!_pos _ i (by simpa using hi)]; simp [first]
theorem Has.get {n l f} (h : Has n l f) {i : ℕ} (hi : i < n) : (l[i]!).val < q ∧ (((l[i]!).val : ℕ) : Fq) = f i :=
  ⟨h.1.get i, by rw [← vals_get, h.2, first_at f hi]⟩
theorem has_of_get {n : ℕ} {l : List U32} {f : ℕ → Fq} (hl : l.length = n)
    (h : ∀ i < n, (l[i]!).val < q ∧ (((l[i]!).val : ℕ) : Fq) = f i) : Has n l f := by
  refine ⟨low_of_get fun i hi => (h i (hl ▸ hi)).1, List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_⟩
  have hi : i < n := by simpa using h2
  rw [← getElem!_pos _ i h1, ← getElem!_pos _ i h2, vals_get, first_at f hi, (h i hi).2]
theorem Has.congr {n l f g} (h : Has n l f) (e : ∀ i < n, f i = g i) : Has n l g :=
  has_of_get h.length fun i hi => ⟨(h.get hi).1, (h.get hi).2.trans (e i hi)⟩

/-! ## Elements by their coefficients -/

theorem K.mk_range (c : ℕ → Fq) : K.mk c = ∑ i ∈ range 16, K.of (c i) * AdjoinRoot.root modulus ^ i :=
  Fin.sum_univ_eq_sum_range (fun i => K.of (c i) * AdjoinRoot.root modulus ^ i) 16
theorem K.mk_congr {c d : ℕ → Fq} (h : ∀ i < 16, c i = d i) : K.mk c = K.mk d := by
  rw [K.mk_range, K.mk_range]; exact sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]
theorem K.ext_coeff {a b : K} (h : ∀ i < 16, a.coeff i = b.coeff i) : a = b := by
  rw [← K.mk_coeff a, ← K.mk_coeff b]; exact K.mk_congr h
theorem K.mk_add (a b : ℕ → Fq) : K.mk (fun i => a i + b i) = K.mk a + K.mk b := by
  simp only [K.mk_range, map_add, add_mul, sum_add_distrib]
theorem K.mk_sub (a b : ℕ → Fq) : K.mk (fun i => a i - b i) = K.mk a - K.mk b := by
  simp only [K.mk_range, map_sub, sub_mul, sum_sub_distrib]
theorem K.mk_scale (a : ℕ → Fq) (b : Fq) : K.mk (fun i => a i * b) = K.mk a * K.of b := by
  simp only [K.mk_range, map_mul, sum_mul]; exact sum_congr rfl fun _ _ => by ring
theorem K.mk_const (b : Fq) : K.mk (fun i => if i = 0 then b else 0) = K.of b := by simp [K.mk_range, sum_range_succ]
theorem wrap {R : Type} [CommRing R] (r : R) (h : r ^ 16 = 10) (a b : ℕ → R) :
    ∑ k ∈ range 16, (∑ i ∈ range (k + 1), a i * b (k - i) + ∑ i ∈ Ico (k + 1) 16, a i * (10 * b (k + 16 - i))) * r ^ k =
      (∑ i ∈ range 16, a i * r ^ i) * ∑ i ∈ range 16, b i * r ^ i := by
  have h' := congrArg ((∑ k ∈ range 15, (∑ i ∈ Ico (k + 1) 16, a i * b (k + 16 - i)) * r ^ k) * ·) h
  simp only [sum_Ico_eq_sum_range, sum_range_succ, sum_range_zero, Nat.reduceAdd, Nat.reduceSub, zero_add] at h' ⊢
  linear_combination -h'
theorem K.mk_mul (a b : ℕ → Fq) :
    K.mk (fun k => ∑ i ∈ range 16, a i * if i ≤ k then b (k - i) else 10 * b (k + 16 - i)) = K.mk a * K.mk b := by
  have e : K.mk (fun k => ∑ i ∈ range 16, a i * if i ≤ k then b (k - i) else 10 * b (k + 16 - i)) =
      K.mk fun k => ∑ i ∈ range (k + 1), a i * b (k - i) + ∑ i ∈ Ico (k + 1) 16, a i * (10 * b (k + 16 - i)) := by
    refine K.mk_congr fun k hk => ?_
    rw [← sum_range_add_sum_Ico _ (show k + 1 ≤ 16 by omega)]
    congr 1
    · exact sum_congr rfl fun i hi => by rw [if_pos (by have := mem_range.1 hi; omega)]
    · exact sum_congr rfl fun i hi => by rw [if_neg (by have := (mem_Ico.1 hi).1; omega)]
  rw [e]
  simp only [K.mk_range, map_add, map_sum, map_mul, map_ofNat]
  exact wrap _ (root_pow.trans (map_ofNat _ 10)) (fun i => K.of (a i)) fun i => K.of (b i)
theorem elem_coeff (x : extension.Fq16) {i : ℕ} (hi : i < 16) : (elem x).coeff i = ((x.val[i]!).val : Fq) := K.coeff_mk _ i hi
theorem fq_length (x : extension.Fq16) : x.val.length = 16 := x.property
theorem elem_values (x : extension.Fq16) : (elem x).values = vals x.val := by
  refine List.ext_getElem (by simp [K.values, fq_length]) fun i h1 h2 => ?_
  have hi : i < 16 := by simpa [K.values] using h1
  rw [← getElem!_pos _ i h1, ← getElem!_pos _ i h2, vals_get, K.values, first_at _ hi, elem_coeff x hi]
theorem elem_inj {a b : extension.Fq16} (ha : Low a.val) (hb : Low b.val) : elem a = elem b ↔ a = b := by
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  have := congrArg K.values e
  rw [elem_values, elem_values, vals_inj ha hb] at this
  exact (Std.Array.eq_iff a b).2 this
theorem elem_of {x : extension.Fq16} {f : ℕ → Fq} (h : ∀ i < 16, (x.val[i]!).val < q ∧ (((x.val[i]!).val : ℕ) : Fq) = f i) :
    Low x.val ∧ elem x = K.mk f :=
  ⟨low_of_get fun i hi => (h i (fq_length x ▸ hi)).1, K.mk_congr fun i hi => (h i hi).2⟩
theorem elem_zero : elem extension.Fq16.ZERO = 0 ∧ Low extension.Fq16.ZERO.val := by
  have := elem_of (x := extension.Fq16.ZERO) (f := fun i => if i = 0 then 0 else 0) fun i hi => by
    unfold extension.Fq16.ZERO
    interval_cases i <;> exact ⟨q_pos, by simp⟩
  exact ⟨by rw [this.2, K.mk_const]; exact _root_.map_zero _, this.1⟩
theorem elem_one : elem extension.Fq16.ONE = 1 ∧ Low extension.Fq16.ONE.val := by
  have := elem_of (x := extension.Fq16.ONE) (f := fun i => if i = 0 then 1 else 0) fun i hi => by
    unfold extension.Fq16.ONE
    interval_cases i <;> exact ⟨by simp [q], by simp⟩
  exact ⟨by rw [this.2, K.mk_const]; exact _root_.map_one _, this.1⟩

/-! ## The calls -/

@[step] theorem fq_base_spec (x : U32) (hx : x.val < q) :
    extension.Fq16.base x ⦃ r => Low r.val ∧ elem r = K.of x.val ∧ r.val[0]! = x ⦄ := by
  unfold extension.Fq16.base
  step as ⟨c, e⟩
  have := elem_of (x := c) (f := fun i => if i = 0 then (x.val : Fq) else 0) fun i hi => by
    rw [e]
    interval_cases i <;> simp [hx, q_pos]
  exact ⟨this.1, by rw [this.2, K.mk_const], by rw [e]; simp⟩
/-- A loop that writes the 16 coefficients in turn and carries values that it does not change. -/
theorem coeff_loop {σ : Type} (body : Span × σ → Result (ControlFlow (Span × σ) (Std.Array U32 16#usize)))
    (put : Std.Array U32 16#usize → σ) (f : ℕ → Fq) (c : Std.Array U32 16#usize)
    (hs : ∀ (i : Usize) it it' x, i.val < 16 → nextOf it = ok (some i, it') → body (it, put x) ⦃ r =>
      ∃ v : U32, (v.val < q ∧ (v.val : Fq) = f i.val) ∧ r = cont (it', put (x.set i v)) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, put x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, extension.DEGREE⟩, put c) ⦃ r => Low r.val ∧ elem r = K.mk f ⦄ := by
  have hD := degree
  refine index_loop body (fun k s => ∃ x, s = put x ∧ ∀ j < k, (x.val[j]!).val < q ∧ (((x.val[j]!).val : ℕ) : Fq) = f j) _ _ _ _
    (by simp) ⟨c, rfl, by simp⟩ ?_ ?_
  · rintro i it it' _ hi e ⟨x, rfl, hx⟩
    refine spec_mono (hs i it it' x (by omega) e) ?_
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨_, rfl, _, rfl, fun j hj => ?_⟩
    rw [Std.Array.set_val_eq, set_at _ _ _ _ (by simp; omega)]
    split_ifs with c
    · rw [c]; exact hv
    · exact hx j (by omega)
  · rintro it it' _ e ⟨x, rfl, hx⟩
    exact spec_mono (hd it it' x e) fun r er => ⟨x, er, elem_of (x := x) fun j hj => hx j (by omega)⟩
@[step] theorem fq_add_spec (a b : extension.Fq16) (ha : Low a.val) (hb : Low b.val) :
    extension.Fq16.add a b ⦃ r => Low r.val ∧ elem r = elem a + elem b ⦄ := by
  unfold extension.Fq16.add extension.Fq16.add_loop
  refine spec_bind (coeff_loop _ (fun x => (a, b, x)) (fun i => (a.val[i]!).val + (b.val[i]!).val) _ ?_ ?_)
    fun r h => (spec_ok _).2 ⟨h.1, h.2.trans (K.mk_add _ _)⟩
  · intro i it it' x hi e
    simp only [extension.Fq16.add_loop.body, e, bind_tc_ok]
    step with Mldsa.read_spec as ⟨u, eu⟩
    step with Mldsa.read_spec as ⟨v, ev⟩
    step with Mldsa.add_spec u v (eu ▸ ha.get _) (ev ▸ hb.get _) as ⟨s, s1, s2⟩
    step as ⟨y, ey⟩
    exact ⟨s, s1, by rw [s2, eu, ev], by rw [ey]⟩
  · intro it it' x e
    simp only [extension.Fq16.add_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
@[step] theorem fq_sub_spec (a b : extension.Fq16) (ha : Low a.val) (hb : Low b.val) :
    extension.Fq16.sub a b ⦃ r => Low r.val ∧ elem r = elem a - elem b ⦄ := by
  unfold extension.Fq16.sub extension.Fq16.sub_loop
  refine spec_bind (coeff_loop _ (fun x => (a, b, x)) (fun i => (a.val[i]!).val - (b.val[i]!).val) _ ?_ ?_)
    fun r h => (spec_ok _).2 ⟨h.1, h.2.trans (K.mk_sub _ _)⟩
  · intro i it it' x hi e
    simp only [extension.Fq16.sub_loop.body, e, bind_tc_ok]
    step with Mldsa.read_spec as ⟨u, eu⟩
    step with Mldsa.read_spec as ⟨v, ev⟩
    step with Mldsa.sub_spec u v (eu ▸ ha.get _) (ev ▸ hb.get _) as ⟨s, s1, s2⟩
    step as ⟨y, ey⟩
    exact ⟨s, s1, by rw [s2, eu, ev], by rw [ey]⟩
  · intro it it' x e
    simp only [extension.Fq16.sub_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
@[step] theorem fq_neg_spec (a : extension.Fq16) (ha : Low a.val) :
    extension.Fq16.neg a ⦃ r => Low r.val ∧ elem r = - elem a ⦄ := by
  unfold extension.Fq16.neg
  exact spec_mono (fq_sub_spec _ a elem_zero.2 ha) fun r h => ⟨h.1, by rw [h.2, elem_zero.1, zero_sub]⟩
@[step] theorem fq_scale_spec (a : extension.Fq16) (x : U32) (ha : Low a.val) (hx : x.val < q) :
    extension.Fq16.scale a x ⦃ r => Low r.val ∧ elem r = elem a * K.of x.val ⦄ := by
  unfold extension.Fq16.scale extension.Fq16.scale_loop
  refine spec_bind (coeff_loop _ (fun c => (a, c)) (fun i => (a.val[i]!).val * x.val) _ ?_ ?_)
    fun r h => (spec_ok _).2 ⟨h.1, h.2.trans (K.mk_scale _ _)⟩
  · intro i it it' c hi e
    simp only [extension.Fq16.scale_loop.body, e, bind_tc_ok]
    step with Mldsa.read_spec as ⟨u, eu⟩
    step with Mldsa.mul_spec u x (eu ▸ ha.get _) hx as ⟨s, s1, s2⟩
    step as ⟨y, ey⟩
    exact ⟨s, s1, by rw [s2, eu], by rw [ey]⟩
  · intro it it' x e
    simp only [extension.Fq16.scale_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
theorem wide_loop (b : extension.Fq16) (hb : Low b.val) (w : Std.Array U64 32#usize) :
    extension.Fq16.mul_loop0 ⟨0#usize, extension.DEGREE⟩ b w ⦃ r => ∀ j < 16,
      ((r.val[j]!).val < q ∧ (((r.val[j]!).val : ℕ) : Fq) = 10 * (b.val[j]!).val) ∧ (r.val[16 + j]!).val = (b.val[j]!).val ⦄ := by
  have hD := degree
  have hR : extension.ROOT.val = 10 := by unfold extension.ROOT; rfl
  unfold extension.Fq16.mul_loop0
  refine index_loop _ (fun k (s : extension.Fq16 × Std.Array U64 32#usize) => s.1 = b ∧ ∀ j < k,
      ((s.2.val[j]!).val < q ∧ (((s.2.val[j]!).val : ℕ) : Fq) = 10 * (b.val[j]!).val) ∧ (s.2.val[16 + j]!).val = (b.val[j]!).val)
    _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨_, x⟩ hi e ⟨rfl, hx⟩
    simp only [extension.Fq16.mul_loop0.body, e, bind_tc_ok]
    step with Mldsa.read_spec as ⟨u, eu⟩
    step with Mldsa.mul_spec extension.ROOT u (by rw [hR]; norm_num [q]) (eu ▸ hb.get _) as ⟨s, s1, s2⟩
    step as ⟨s', es'⟩
    step as ⟨y, ey⟩
    step with Mldsa.read_spec as ⟨v, ev⟩
    step as ⟨k, ek⟩
    step as ⟨v', ev'⟩
    step as ⟨z, ez⟩
    refine ⟨_, rfl, rfl, fun j hj => ?_⟩
    have e1 : s'.val = s.val := by rw [es']; simp
    have e2 : v'.val = v.val := by rw [ev']; simp
    have ly : y.val.length = 32 := y.property
    have lx : x.val.length = 32 := x.property
    simp only [ez, Std.Array.set_val_eq]
    rw [set_at _ _ _ _ (by omega), set_at _ _ _ _ (by omega), if_neg (by omega), ey, Std.Array.set_val_eq,
      set_at _ _ _ _ (by omega), set_at _ _ _ _ (by omega)]
    by_cases c : j = i.val
    · rw [if_pos c, if_pos (by omega), e1, e2, s2, hR, eu, ev, c]
      exact ⟨s1, by norm_num, rfl⟩
    · rw [if_neg c, if_neg (by omega), if_neg (by omega)]
      exact and_assoc.1 (hx j (by omega))
  · rintro it it' ⟨_, x⟩ e ⟨rfl, hx⟩
    simp only [extension.Fq16.mul_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun j hj => hx j (by omega)⟩
theorem row_loop (a : extension.Fq16) (ha : Low a.val) (w : Std.Array U64 32#usize) (hw : ∀ j < 32, (w.val[j]!).val < q)
    (k : Usize) (hk : k.val < 16) : extension.Fq16.mul_loop1_loop0 ⟨0#usize, extension.DEGREE⟩ a w k 0#u64 ⦃ a' s =>
      a' = a ∧ s.val < 2 ^ 52 ∧ s.val = ∑ i ∈ range 16, (a.val[i]!).val * (w.val[16 + k.val - i]!).val ⦄ := by
  have hD := degree
  unfold extension.Fq16.mul_loop1_loop0
  refine index_loop _ (fun n (s : extension.Fq16 × U64) => s.1 = a ∧ s.2.val ≤ n * 2 ^ 46 ∧
      s.2.val = ∑ i ∈ range n, (a.val[i]!).val * (w.val[16 + k.val - i]!).val) _ _ _ _ (by simp) ⟨rfl, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨_, s⟩ hi e ⟨rfl, h1, h2⟩
    simp only [extension.Fq16.mul_loop1_loop0.body, e, bind_tc_ok]
    step with Mldsa.read_spec as ⟨u, eu⟩
    step as ⟨u', eu'⟩
    step as ⟨n, en⟩
    step as ⟨m, em⟩
    step with Mldsa.read_spec as ⟨v, ev⟩
    simp only [lift, bind_tc_ok]
    have e1 : u'.val = u.val := by rw [eu']; simp
    have b1 : u.val < 2 ^ 23 := lt_trans (eu ▸ ha.get _) (by norm_num [q])
    have b2 : v.val < 2 ^ 23 := lt_trans (ev ▸ hw _ (by omega)) (by norm_num [q])
    have b3 : u.val * v.val ≤ 2 ^ 46 := by nlinarith
    have p : (core.num.U64.wrapping_mul u' v).val = u.val * v.val := by
      rw [core.num.U64.wrapping_mul_val_eq, e1, Mldsa.size64]; omega
    dsimp only at h1 h2
    have t : (core.num.U64.wrapping_add s (core.num.U64.wrapping_mul u' v)).val = s.val + u.val * v.val := by
      rw [core.num.U64.wrapping_add_val_eq, p, Mldsa.size64]; omega
    refine (spec_ok _).2 ⟨_, rfl, rfl, by dsimp only; rw [t]; omega, ?_⟩
    dsimp only
    rw [t, sum_range_succ, ← h2, eu, ev, show m.val = 16 + k.val - i.val by omega]
  · rintro it it' ⟨_, s⟩ e ⟨rfl, h1, h2⟩
    simp only [extension.Fq16.mul_loop1_loop0.body, e, bind_tc_ok]
    dsimp only at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, rfl, by omega, by rw [h2, hD]⟩
@[step] theorem fq_mul_spec (a b : extension.Fq16) (ha : Low a.val) (hb : Low b.val) :
    extension.Fq16.mul a b ⦃ r => Low r.val ∧ elem r = elem a * elem b ⦄ := by
  unfold extension.Fq16.mul
  refine spec_bind (wide_loop b hb _) fun w hw => ?_
  have low : ∀ j < 32, (w.val[j]!).val < q := fun j hj => by
    by_cases c : j < 16
    · exact (hw j c).1.1
    · rw [show j = 16 + (j - 16) by omega, (hw _ (by omega)).2]; exact hb.get _
  unfold extension.Fq16.mul_loop1
  refine spec_bind (coeff_loop _ (fun x => (a, x)) (fun k => ∑ i ∈ range 16, ((a.val[i]!).val : Fq) *
      if i ≤ k then ((b.val[k - i]!).val : Fq) else 10 * (b.val[k + 16 - i]!).val) _ ?_ ?_)
    fun r h => (spec_ok _).2 ⟨h.1, h.2.trans (K.mk_mul (fun i => (a.val[i]!).val) fun i => (b.val[i]!).val)⟩
  · intro k it it' x hk e
    simp only [extension.Fq16.mul_loop1.body, e, bind_tc_ok]
    step with row_loop a ha w low k hk as ⟨a', s, ea, s1, s2⟩
    step with Mldsa.reduce_spec s s1 as ⟨v, ev⟩
    step as ⟨y, ey⟩
    refine ⟨v, by rw [ev]; exact Nat.mod_lt _ q_pos, ?_, by rw [ey, ea]⟩
    rw [ev, ZMod.natCast_mod, s2, Nat.cast_sum]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [Nat.cast_mul]
    split_ifs with c
    · rw [show 16 + k.val - i = 16 + (k.val - i) by omega, (hw _ (by omega)).2]
    · rw [show 16 + k.val - i = k.val + 16 - i by omega, (hw _ (by omega)).1.2]
  · intro it it' x e
    simp only [extension.Fq16.mul_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
@[step] theorem fq_to_values_spec (a : extension.Fq16) (out : alloc.vec.Vec U32) (h : out.val.length + 16 ≤ Usize.max) :
    extension.Fq16.to_values a out ⦃ r => r.val = out.val ++ a.val ⦄ := by
  unfold extension.Fq16.to_values
  step as ⟨s, es⟩
  have : s.val = a.val := by rw [es]; simp
  exact spec_mono (extend_spec' _ (fun _ => rfl) out s (by rw [this, fq_length]; exact h)) fun r e => by rw [e, this]
@[step] theorem fq_from_values_spec (v : Slice U32) (hv : Low v.val) :
    extension.Fq16.from_values v ⦃ r => Low r.val ∧ elem r = K.mk fun i => ((v.val[i]!).val : Fq) ⦄ := by
  have hD := degree
  unfold extension.Fq16.from_values extension.Fq16.from_values_loop
  refine spec_bind (index_loop _ (fun k (x : Std.Array U32 16#usize) => ∀ j < 16, x.val[j]! = if j < k then v.val[j]! else 0#u32)
    (fun x => ∀ j < 16, x.val[j]! = v.val[j]!) _ _ _ (by simp) (fun j hj => by interval_cases j <;> rfl) ?_ ?_)
    fun r h => (spec_ok _).2 (elem_of (x := r) fun i hi => by rw [h i hi]; exact ⟨hv.get i, rfl⟩)
  · intro i it it' x hi e hx
    simp only [extension.Fq16.from_values_loop.body, e, bind_tc_ok]
    refine branch_spec (fun c => ?_) fun c => ?_
    · step with Nunatak.slice_read as ⟨u, eu⟩
      step as ⟨y, ey⟩
      refine ⟨_, rfl, fun j hj => ?_⟩
      rw [ey, Std.Array.set_val_eq, set_at _ _ _ _ (by simp; omega)]
      split_ifs with c1 c2 c3
      · rw [c1, eu]
      · omega
      · rw [hx j hj, if_pos (by omega)]
      · rw [hx j hj, if_neg (by omega)]
    · refine (spec_ok _).2 ⟨_, rfl, fun j hj => ?_⟩
      rw [hx j hj]
      by_cases d : j = i.val
      · rw [if_neg (by omega), if_pos (by omega), getElem!_neg v.val j (by scalar_tac)]; rfl
      · split_ifs <;> first | rfl | omega
  · intro it it' x e hx
    simp only [extension.Fq16.from_values_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun j hj => by rw [hx j hj, if_pos (by omega)]⟩
theorem fq_clone (a : extension.Fq16) : extension.Fq16.Insts.CoreCloneClone.clone a = ok a := rfl
theorem fq_eq (a b : extension.Fq16) : extension.Fq16.Insts.CoreCmpPartialEqFq16.eq a b = ok (decide (a = b)) := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU32
    (Std.Array.to_slice a) (Std.Array.to_slice b) fun x y => by simp)
  have : Std.Array.to_slice a = Std.Array.to_slice b ↔ a = b := by
    rw [Slice.eq_iff]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
  have e' : r = decide (a = b) := by rw [Bool.eq_iff_iff, h, this]; simp
  rw [← e', ← e]
  simp [extension.Fq16.Insts.CoreCmpPartialEqFq16.eq, core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
@[step] theorem fq_eq_spec (a b : extension.Fq16) (ha : Low a.val) (hb : Low b.val) :
    extension.Fq16.Insts.CoreCmpPartialEqFq16.eq a b ⦃ r => r = true ↔ elem a = elem b ⦄ := by
  rw [fq_eq, elem_inj ha hb]; simp
theorem serves_mono {f : Nunatak.Flow} {i m n : ℕ} (h : Rule.modq.Serves f i n) (hm : m ≤ n) : Rule.modq.Serves f i m :=
  fun k hk => h k (by omega)
theorem kept_lt {f : Nunatak.Flow} {i n k : ℕ} (h : Rule.modq.Serves f i n) (hk : k < n) : Rule.modq.kept f i k < q := by
  have := h k hk
  unfold Rule.kept Rule.refused
  rw [dif_pos this]
  exact Nat.find_spec this
/-- What the sampler writes, as values below q. -/
theorem has_kept {f : Nunatak.Flow} {n : ℕ} {w : List U32} (hf : Rule.modq.Serves f 0 n)
    (e : nats w = .ofFn fun k : Fin n => Rule.modq.kept f 0 k) : Has n w fun i => (Rule.modq.kept f 0 i : ℕ) := by
  have l : w.length = n := by simpa using congrArg List.length e
  refine has_of_get l fun i hi => ?_
  have : (w[i]!).val = Rule.modq.kept f 0 i := by
    have := congrArg (·[i]?) e
    simp only [nats, List.getElem?_map, List.getElem?_eq_getElem (l ▸ hi : i < w.length), Option.map_some,
      List.getElem?_ofFn, dif_pos hi, Option.some.injEq] at this
    rw [getElem!_pos w i (l ▸ hi), this]
  rw [this]; exact ⟨kept_lt hf hi, rfl⟩
theorem fq_draw_spec [Outside] {C : Calls} (law : Laws C) (s : mldsa.keccak.Stream) (f : Nunatak.Flow)
    (hs : Mldsa.Gives s f 0) (hf : Rule.modq.Serves f 0 16) :
    extension.Fq16.draw s ⦃ r _ => Low r.val ∧ elem r = K.mk fun i => (Rule.modq.kept f 0 i : ℕ) ⦄ := by
  unfold extension.Fq16.draw
  step as ⟨c, back, ec, eb⟩
  have lc : c.val.length = 16 := by rw [ec]; simp
  step with law.uniform s f 0 c hs (lc ▸ hf) as ⟨s', w, ew, _⟩
  have h := has_kept (n := c.val.length) (lc ▸ hf) ew
  rw [lc] at h
  have e : (back w).val = w.val := by rw [eb]; exact Array.from_slice_val _ _ h.length
  exact elem_of (x := back w) fun i hi => by rw [e]; exact h.get hi

end Refine.StatelessKeygen
