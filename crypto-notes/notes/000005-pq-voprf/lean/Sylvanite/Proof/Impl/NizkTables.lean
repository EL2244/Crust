import Sylvanite.Proof.Impl.NizkCube
import Sylvanite.Proof.Impl.NizkWf
import Sylvanite.Proof.Impl.NizkKAcc
/-! The two tables of the sumcheck and the operations on them. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk
variable {q : ℕ} [Fact q.Prime] {z : zq.Zq} {e : ℕ} [NeZero e] {β : ZMod q}

abbrev VecK := alloc.vec.Vec VecU

/-- `v` holds `n` vectors of length `k` over `K`. -/
structure IsCube (n k : ℕ) (v : List VecK) (T : ℕ → ℕ → Kx e β) : Prop where
  len : v.length = n
  row : ∀ i < n, IsKVec k v[i]!.val (T i)

theorem IsCube.congr {n k v} {T U : ℕ → ℕ → Kx e β} (h : IsCube n k v T)
    (hT : ∀ i < n, ∀ c < k, T i c = U i c) : IsCube n k v U :=
  ⟨h.len, fun i hi => (h.row i hi).congr (hT i hi)⟩

theorem isKVec_nil (n : ℕ) : IsKVec (e := e) (β := β) n [] fun _ => 0 :=
  ⟨by simp, by simp, fun i _ _ _ => by simp [kco]⟩

theorem IsCube.push {n k} {v : List VecK} {T : ℕ → ℕ → Kx e β} (h : IsCube n k v T) {x : VecK}
    (hx : IsKVec k x.val (T n)) : IsCube (n + 1) k (v ++ [x]) T := by
  refine ⟨by simp [h.len], fun i hi => ?_⟩
  have := h.len
  by_cases c : i < n
  · rw [show (v ++ [x])[i]! = v[i]! by simp_lists]; exact h.row i c
  · obtain rfl : i = n := by omega
    rw [show (v ++ [x])[i]! = x by simp_lists]; exact hx

theorem IsCube.set {n k} {v : List VecK} {T : ℕ → ℕ → Kx e β} (h : IsCube n k v T) (j : ℕ) {x : VecK} {f}
    (hx : IsKVec k x.val f) : IsCube n k (v.set j x) (Function.update T j f) := by
  refine ⟨by simp [h.len], fun i hi => ?_⟩
  have := h.len
  by_cases c : i = j
  · subst c; rw [Merkle.set_get _ _ _ (by omega)]; simpa using hx
  · rw [Function.update_of_ne c, show (v.set j x)[i]! = v[i]! by simp_lists]; exact h.row i hi

theorem isCube_nil (k) (T : ℕ → ℕ → Kx e β) : IsCube 0 k [] T := ⟨rfl, by simp⟩

theorem cube_units_spec (h : Zq.WF z q) (β : ZMod q) (mu : U32) (k : Usize) (h1 : 1 ≤ mu.val) (h2 : mu.val ≤ 11)
    (hk : 2 * mu.val ≤ k.val) :
    nizk_a.cube_units mu k ⦃ r => IsCube (e := e) (β := β) (2 ^ mu.val) k.val r.val
      fun i c => if reserved mu.val i = some c then 1 else 0 ⦄ := by
  unfold nizk_a.cube_units nizk_a.cube_units_loop
  have hp := pow_le_2048 h2
  have := usize_max_ge
  have hc := cast_u32 mu
  step with shl32 as ⟨n, hn⟩
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec VecK × Usize) => 2 ^ mu.val - p.2.val)
    (fun p => p.2.val ≤ 2 ^ mu.val ∧ IsCube (e := e) (β := β) p.2.val k.val p.1.val
      fun i c => if reserved mu.val i = some c then 1 else 0)
  · rintro ⟨out, i⟩ ⟨a1, a2⟩
    dsimp only at a1 a2 ⊢
    have hl := a2.len
    unfold nizk_a.cube_units_loop.body
    step with shl32 as ⟨n', hn'⟩
    split
    · have hi : i.val < 2 ^ mu.val := by scalar_tac
      simp only [lift, bind_tc_ok]
      step as ⟨c, hc'⟩
      step as ⟨t, ht⟩
      split
      · have hlt : c.val < 2 * mu.val := by scalar_tac
        simp only [bind_assoc]
        step with kv_unit_spec (e := e) h β as ⟨v, hv⟩
        step as ⟨o1, ho1⟩
        step as ⟨i1, hi1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hi1, ho1]
        refine a2.push (hv.congr fun j _ => ?_)
        cases hr : reserved mu.val i.val with
        | none => rw [hr] at hc'; simp at hc'; omega
        | some c' => rw [hr] at hc'; simp at hc'; simp [hc', eq_comm]
      · have hlt : ¬ c.val < 2 * mu.val := by scalar_tac
        step as ⟨o1, ho1⟩
        step as ⟨i1, hi1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hi1, ho1]
        refine a2.push ((isKVec_nil _).congr fun j _ => ?_)
        cases hr : reserved mu.val i.val with
        | none => simp
        | some c' => have := reserved_lt h1 hr; rw [hr] at hc'; simp at hc'; omega
    · have : i.val = 2 ^ mu.val := by scalar_tac
      simp only [WP.spec_ok]
      exact this ▸ a2
  · exact ⟨by simp, isCube_nil _ _⟩

/-- The table `T` with entry `slot r` replaced by `a r` for `r < j`. -/
noncomputable def placeTo {α : Type} (μ : ℕ) (T a : ℕ → α) : ℕ → ℕ → α
  | 0 => T
  | j + 1 => Function.update (placeTo μ T a j) (slot μ j) (a j)

theorem placeTo_eq {α : Type} [AddCommMonoid α] {μ m : ℕ} (hμ : 1 ≤ μ) (hm : m + 2 * μ ≤ 2 ^ μ) (T a : ℕ → α)
    (h0 : ∀ i, reserved μ i = none → T i = 0) (i : ℕ) :
    placeTo μ T a m i = if (reserved μ i).isSome then T i else ∑ r : Fin m, if slot μ r = i then a r else 0 := by
  induction m with
  | zero => cases hr : reserved μ i <;> simp [placeTo, hr, h0]
  | succ m ih =>
    have hs := slot_reserved hμ hm (Fin.last m)
    rw [placeTo, Fin.sum_univ_castSucc]
    by_cases c : i = slot μ m
    · subst c
      simp only [Fin.val_last] at hs
      rw [Function.update_self, hs]
      simp only [Option.isSome_none, Bool.false_eq_true, if_false, Fin.val_last, if_true, Fin.val_castSucc]
      rw [sum_eq_zero, zero_add]
      intro r _
      refine if_neg fun h => ?_
      have := slot_injective hμ hm (a₁ := r.castSucc) (a₂ := Fin.last m) h
      exact absurd this (Fin.castSucc_lt_last r).ne
    · rw [Function.update_of_ne c, ih (by omega)]
      simp [Ne.symm c]

variable {B : ℕ} {p : nizk_a.ParamsA} [NeZero p.e.val]
  [Fact (Irreducible (Polynomial.X ^ p.e.val - Polynomial.C (p.beta.val : ZMod q)))]

omit [NeZero p.e.val] [Fact (Irreducible (Polynomial.X ^ p.e.val - Polynomial.C (p.beta.val : ZMod q)))] in
theorem ParamsA.WF.mk_le (hp : ParamsA.WF q p B) : p.m.val ≤ 2048 ∧ p.m.val * p.k.val ≤ 2 ^ 21 := by
  have := pow_le_2048 hp.mu.2
  have h1 : p.m.val ≤ 2048 := by have := hp.cube.1; omega
  exact ⟨h1, (Nat.mul_le_mul h1 hp.sizes.2).trans (by norm_num)⟩

theorem cube_a_spec (h : Zq.WF z q) (hp : ParamsA.WF q p B) (sl : Slice Usize) (a : Slice VecU)
    (hl : sl.val.length = p.m.val) (hs : ∀ i < p.m.val, sl.val[i]!.val = slot p.mu.val i)
    {g : ℕ → Kx p.e.val (p.beta.val : ZMod q)}
    (ha : IsMat q p.e.val (p.m.val * p.k.val) a.val fun c i => kco (g i) c) :
    nizk_a.cube_a p sl a ⦃ r => IsCube (2 ^ p.mu.val) p.k.val r.val fun i =>
      ext0 (TailA.tabA p.mu.val (fun (r : Fin p.m.val) (c : Fin p.k.val) => g (r * p.k.val + c)) i) ⦄ := by
  unfold nizk_a.cube_a nizk_a.cube_a_loop
  have := usize_max_ge
  have hm := hp.mk_le
  step with cube_units_spec (e := p.e.val) h (p.beta.val : ZMod q) p.mu p.k hp.mu.1 hp.mu.2 hp.cube.2 as ⟨o, ho⟩
  apply loop.spec_decr_nat (fun (x : alloc.vec.Vec VecK × Usize) => p.m.val - x.2.val)
    (fun x => x.2.val ≤ p.m.val ∧ IsCube (2 ^ p.mu.val) p.k.val x.1.val
      (placeTo p.mu.val (fun i c => if reserved p.mu.val i = some c then 1 else 0)
        (fun r c => g (r * p.k.val + c)) x.2.val))
  · rintro ⟨out, i⟩ ⟨a1, a2⟩
    dsimp only at a1 a2 ⊢
    have hl' := a2.len
    unfold nizk_a.cube_a_loop.body
    split
    · have hi : i.val < p.m.val := by scalar_tac
      have b1 : (i.val + 1) * p.k.val ≤ p.m.val * p.k.val := Nat.mul_le_mul_right _ hi
      have b2 : (i.val + 1) * p.k.val = i.val * p.k.val + p.k.val := by ring
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      rw [e4] at e5
      step with window_spec (hM := ha) as ⟨v, hv⟩
      step with idx_spec as ⟨s, es⟩
      have hs' : s.val = slot p.mu.val i.val := es ▸ hs i hi
      have := slot_lt hp.mu.1 hp.cube.1 ⟨i.val, hi⟩
      step with vmut_spec as ⟨_, back, hb⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hb, e4, placeTo, hs']
      refine a2.set _ ((isKVec_iff hv.len).2 ?_)
      rw [show i5.val - i3.val = p.k.val by omega, e3] at hv
      exact hv
    · have : i.val = p.m.val := by scalar_tac
      simp only [WP.spec_ok]
      refine (this ▸ a2).congr fun j _ c hc => ?_
      rw [placeTo_eq hp.mu.1 hp.cube.1 _ _ (fun i hi => by funext c; simp [hi])]
      unfold TailA.tabA ext0
      rw [dif_pos hc]
      cases hr : reserved p.mu.val j with
      | some c' => simp [eq_comm]
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, if_false, Finset.sum_apply]
        exact sum_congr rfl fun r _ => by split_ifs <;> rfl
  · exact ⟨by simp, ho⟩

theorem cube_w_spec (hp : ParamsA.WF q p B) (sl : Slice Usize) (rows : Slice VecU)
    (hl : sl.val.length = p.m.val) (hs : ∀ i < p.m.val, sl.val[i]!.val = slot p.mu.val i)
    {r c : ℕ} {R : ℕ → ℕ → ZMod q} (hR : IsMat q r c rows.val R) (hr : p.m.val + p.e.val + p.e.val ≤ r)
    (hc : p.k.val ≤ c) {P : Fin p.m.val → Polynomial (ZMod q)}
    {u₀ u₁ : Polynomial (Kx p.e.val (p.beta.val : ZMod q))}
    (hP : ∀ i : Fin p.m.val, ∀ j < c, R i j = (P i).coeff j)
    (h1 : ∀ t < p.e.val, ∀ j < c, R (p.m.val + t) j = kco (u₁.coeff j) t)
    (h0 : ∀ t < p.e.val, ∀ j < c, R (p.m.val + p.e.val + t) j = kco (u₀.coeff j) t) :
    nizk_a.cube_w p sl rows ⦃ o => IsCube (2 ^ p.mu.val) p.k.val o.val fun i j =>
      (TailA.tabW p.mu.val P u₀ u₁ i).coeff j ⦄ := by
  unfold nizk_a.cube_w nizk_a.cube_w_loop
  have := usize_max_ge
  have hm := hp.mk_le
  have he := hp.ext.le
  have hR' := hR.len
  have hmu := hp.mu.2
  have hpw := pow_le_2048 hmu
  have hp0 : 0 < 2 ^ p.mu.val := by positivity
  step with shl32 as ⟨n, hn⟩
  step with alloc.vec.from_elem_spec (core.clone.CloneallocvecVec (core.clone.CloneallocvecVec core.clone.CloneU64))
    _ n (clone_vec_eq _ clone_vecU _) as ⟨o, ho, hol⟩
  have c0 : IsCube (e := p.e.val) (β := p.beta.val) (2 ^ p.mu.val) p.k.val o.val fun _ _ => 0 :=
    ⟨by rw [ho]; simp [hn], fun i hi => by rw [ho, get_replicate _ (by omega)]; exact isKVec_nil (q := q) _⟩
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step with range_spec as ⟨s, es⟩
  have m0 := es ▸ hR.slice (lo := i.val) (hi := i2.val) (by omega)
  step with window_spec (hM := m0) as ⟨v, hv⟩
  have k0 : IsKVec p.k.val v.val fun j => u₀.coeff j := (isKVec_iff (by rw [hv.len]; omega)).2
    ((hv.cast (by omega) (by simp)).congr fun t ht j hj => by
      simpa [ei] using h0 t ht j (by omega))
  step with vmut_spec as ⟨_, back, hb⟩
  step with range_spec as ⟨s1, es1⟩
  have m1 := es1 ▸ hR.slice (lo := p.m.val) (hi := i.val) (by omega)
  step with window_spec (hM := m1) as ⟨v1, hv1⟩
  have k1 : IsKVec p.k.val v1.val fun j => u₁.coeff j := (isKVec_iff (by rw [hv1.len]; omega)).2
    ((hv1.cast (by omega) (by simp)).congr fun t ht j hj => by
      simpa using h1 t ht j (by omega))
  step as ⟨i3, e3⟩
  have c1 := c0.set 0 k0
  rw [← hb v] at c1
  have := c1.len
  step with vmut_spec as ⟨_, back1, hb1⟩
  have c2 := c1.set i3.val k1
  rw [← hb1 v1, e3, hn] at c2
  apply loop.spec_decr_nat (fun (x : alloc.vec.Vec VecK × Usize) => p.m.val - x.2.val)
    (fun x => x.2.val ≤ p.m.val ∧ IsCube (2 ^ p.mu.val) p.k.val x.1.val
      (placeTo p.mu.val (Function.update (Function.update (fun _ _ => 0) 0 fun j => u₀.coeff j) (2 ^ p.mu.val - 1)
        fun j => u₁.coeff j) (fun r j => algebraMap (ZMod q) _ (R r j)) x.2.val))
  · rintro ⟨out, i⟩ ⟨a1, a2⟩
    dsimp only at a1 a2 ⊢
    have hl' := a2.len
    unfold nizk_a.cube_w_loop.body
    split
    · have hi : i.val < p.m.val := by scalar_tac
      step as ⟨i4, e4⟩
      step with range_spec as ⟨s, es⟩
      have m := es ▸ hR.slice (lo := i.val) (hi := i4.val) (by omega)
      step with window_spec (hM := m) as ⟨v, hv⟩
      step with idx_spec as ⟨x, ex⟩
      have hs' : x.val = slot p.mu.val i.val := ex ▸ hs i hi
      have := slot_lt hp.mu.1 hp.cube.1 ⟨i.val, hi⟩
      step with vmut_spec as ⟨_, back, hb⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hb, e4, placeTo, hs']
      have hvl : v.val.length = 1 := by rw [hv.len]; omega
      refine a2.set _ ⟨hvl ▸ hp.ext.pos, fun t ht => ?_, fun t ht j _ => ?_⟩
      · obtain rfl : t = 0 := by omega
        exact ((hv.row 0 (by omega)).cast (by simp)).congr fun j _ => by rw [kco_algebraMap]; simp
      · rw [kco_algebraMap, if_neg (by omega)]
    · have : i.val = p.m.val := by scalar_tac
      simp only [WP.spec_ok]
      refine (this ▸ a2).congr fun j _ t ht => ?_
      have top := top_ne_zero hp.mu.1
      rw [placeTo_eq hp.mu.1 hp.cube.1 _ _ (fun i hi => by
        rw [Function.update_of_ne (by rintro rfl; simp [reserved_top hp.mu.1] at hi),
          Function.update_of_ne (by rintro rfl; simp [reserved_zero] at hi)]; rfl)]
      unfold TailA.tabW
      by_cases j0 : j = 0
      · subst j0; simp [reserved_zero, Function.update_of_ne top.symm]
      by_cases j1 : j = 2 ^ p.mu.val - 1
      · subst j1; simp [reserved_top hp.mu.1, top]
      rw [if_neg j0, if_neg j1, Function.update_of_ne j1, Function.update_of_ne j0,
        Polynomial.finsetSum_coeff]
      split_ifs with hr
      · refine (sum_eq_zero fun r _ => ?_).symm
        rw [if_neg]; · rfl
        rintro rfl; simp [slot_reserved hp.mu.1 hp.cube.1 r] at hr
      · rw [Finset.sum_apply]
        refine sum_congr rfl fun r _ => ?_
        split_ifs
        · rw [Polynomial.coeff_map, ← hP r t (by omega)]
        · rfl
  · exact ⟨by simp, c2⟩

theorem diffs_spec (h : Zq.WF z q) (v : Slice VecK) (n : Usize) {k} {T : ℕ → ℕ → Kx e β}
    (hv : IsCube (n.val + n.val) k v.val T) :
    nizk_a.diffs z v n ⦃ o => IsCube n.val k o.val fun i c => T (i + n.val) c - T i c ⦄ := by
  unfold nizk_a.diffs nizk_a.diffs_loop
  have hl := hv.len
  have := v.property
  apply loop.spec_decr_nat (fun (x : alloc.vec.Vec VecK × Usize) => n.val - x.2.val)
    (fun x => x.2.val ≤ n.val ∧ IsCube x.2.val k x.1.val fun i c => T (i + n.val) c - T i c)
  · rintro ⟨out, i⟩ ⟨a1, a2⟩
    dsimp only at a1 a2 ⊢
    have hl' := a2.len
    unfold nizk_a.diffs_loop.body
    split
    · have hi : i.val < n.val := by scalar_tac
      step as ⟨i1, e1⟩
      step with idx_spec as ⟨x, ex⟩
      step with idx_spec as ⟨y, ey⟩
      have hx : IsKVec k x.deref.val (T i1.val) := by rw [deref_val, ex]; exact hv.row _ (by omega)
      have hy : IsKVec k y.deref.val (T i.val) := by rw [deref_val, ey]; exact hv.row _ (by omega)
      step with kv_sub_spec h _ _ hx hy as ⟨d, _, hd⟩
      step as ⟨o, ho⟩
      step as ⟨j, ej⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ej, ho]
      exact a2.push (by rwa [e1, add_comm] at hd)
    · have : i.val = n.val := by scalar_tac
      simp only [WP.spec_ok]
      exact this ▸ a2
  · exact ⟨by simp, isCube_nil _ _⟩

theorem folds_spec (h : Zq.WF z q) (he : e ≤ 8) (mr : Slice VecU) (v d : Slice VecK) (len : Usize) {n n'}
    {r : Kx e β} {T D : ℕ → ℕ → Kx e β} (hr : IsKMul mr.val r) (hv : IsCube n' len.val v.val T)
    (hd : IsCube n len.val d.val D) (hn : n ≤ n') :
    nizk_a.folds z mr v d len ⦃ o => IsCube n len.val o.val fun i c => T i c + r * D i c ⦄ := by
  unfold nizk_a.folds nizk_a.folds_loop
  have hl := hv.len
  have hl2 := hd.len
  have := d.property
  apply loop.spec_decr_nat (fun (x : alloc.vec.Vec VecK × Usize) => n - x.2.val)
    (fun x => x.2.val ≤ n ∧ IsCube x.2.val len.val x.1.val fun i c => T i c + r * D i c)
  · rintro ⟨out, i⟩ ⟨a1, a2⟩
    dsimp only at a1 a2 ⊢
    have hl' := a2.len
    unfold nizk_a.folds_loop.body
    dsimp only
    split
    · have hi : i.val < n := by scalar_tac
      step with idx_spec as ⟨x, ex⟩
      step with idx_spec as ⟨y, ey⟩
      have hx : IsKVec len.val x.deref.val (T i.val) := by rw [deref_val, ex]; exact hv.row _ (by omega)
      have hy : IsKVec len.val y.deref.val (D i.val) := by rw [deref_val, ey]; exact hd.row _ (by omega)
      step with kv_fold_spec h he _ _ _ len hr hx hy as ⟨d, hd⟩
      step as ⟨o, ho⟩
      step as ⟨j, ej⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ej, ho]
      exact a2.push hd
    · have : i.val = n := by scalar_tac
      simp only [WP.spec_ok]
      exact this ▸ a2
  · exact ⟨by simp, isCube_nil _ _⟩

theorem cube_dot_spec (h : Zq.WF z q) (hp : ParamsA.WF q p B) (a b : Slice VecK) (n : Usize) {na nb}
    {A W : ℕ → ℕ → Kx p.e.val (p.beta.val : ZMod q)} (ha : IsCube na p.k.val a.val A)
    (hb : IsCube nb p.k.val b.val W) (h1 : n.val ≤ na) (h2 : n.val ≤ nb) (hn : n.val ≤ 2048) :
    nizk_a.cube_dot z p a b n ⦃ o => IsK o.val (∑ i ∈ range n.val, ∑ c ∈ range p.k.val, A i c * W i c) ⦄ := by
  unfold nizk_a.cube_dot nizk_a.cube_dot_loop
  have hl := ha.len
  have hl2 := hb.len
  have he := hp.ext.le
  step with kacc_new_spec (p.beta.val : ZMod q) p.e p.k rfl he as ⟨acc, hacc⟩
  have : loop (fun (x : alloc.vec.Vec zq.AccVec × Usize) => nizk_a.cube_dot_loop.body z a b n x.1 x.2) (acc, 0#usize)
      ⦃ s => KAcc s.val p.k.val (n.val * p.e.val) fun c => ∑ i ∈ range n.val, A i c * W i c ⦄ := by
    apply loop.spec_decr_nat (fun (x : alloc.vec.Vec zq.AccVec × Usize) => n.val - x.2.val)
      (fun x => x.2.val ≤ n.val ∧
        KAcc x.1.val p.k.val (x.2.val * p.e.val) fun c => ∑ i ∈ range x.2.val, A i c * W i c)
    · rintro ⟨out, i⟩ ⟨a1, a2⟩
      dsimp only at a1 a2 ⊢
      unfold nizk_a.cube_dot_loop.body
      split
      · have hi : i.val < n.val := by scalar_tac
        step with idx_spec as ⟨x, ex⟩
        step with idx_spec as ⟨y, ey⟩
        have hx : IsKVec p.k.val x.deref.val (A i.val) := by rw [deref_val, ex]; exact ha.row _ (by omega)
        have hy : IsKVec p.k.val y.deref.val (W i.val) := by rw [deref_val, ey]; exact hb.row _ (by omega)
        have : i.val * p.e.val ≤ 2048 * 8 := Nat.mul_le_mul (by omega) he
        step with kacc_mac_spec h he _ _ _ a2 (by omega) hx hy as ⟨d, hd⟩
        step as ⟨j, ej⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [ej, add_mul, one_mul]
        simpa only [sum_range_succ] using hd
      · have : i.val = n.val := by scalar_tac
        simp only [WP.spec_ok]
        exact this ▸ a2
    · exact ⟨by simp, by simpa using hacc⟩
  step with this as ⟨s, hs⟩
  have : n.val * p.e.val ≤ 2048 * 8 := Nat.mul_le_mul hn he
  step with kacc_finish_spec h he p.e p.beta s.deref rfl hp.beta rfl (by rw [deref_val]; exact hs) (by omega)
    as ⟨v, hvl, hv⟩
  step with kv_sum_spec h v.deref ((deref_val v).symm ▸ hvl) ((deref_val v).symm ▸ hv) as ⟨o, ho⟩
  rwa [sum_comm]

end Sylvanite.Impl
