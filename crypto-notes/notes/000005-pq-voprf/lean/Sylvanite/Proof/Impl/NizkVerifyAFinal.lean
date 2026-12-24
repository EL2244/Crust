import Sylvanite.Proof.Impl.NizkEq
import Sylvanite.Proof.Impl.NizkCube
/-! The two sides of the verifier's last test. -/
open Aeneas Aeneas.Std sylvanite_core Finset

set_option linter.unusedSectionVars false
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk
variable {q : ℕ} {z : zq.Zq} [Fact q.Prime]

theorem IsVec.slice' {n l} {f : ℕ → ZMod q} (h : IsVec q n l f) {a b : ℕ} (hb : b ≤ n) :
    IsVec q (b - a) (l.slice a b) fun i => f (a + i) := by
  have hl := h.len
  have g : ∀ i < b - a, (l.slice a b)[i]! = l[a + i]! := fun i hi => by
    simp only [List.slice]; simp_lists
  have len : (l.slice a b).length = b - a := by simp only [List.slice, List.length_take, List.length_drop]; omega
  refine ⟨len, fun i hi => ?_, fun i hi => ?_⟩
  · rw [len] at hi; rw [g i hi]; exact h.bd _ (by omega)
  · unfold vw; rw [g i hi]; exact h.val _ (by omega)

theorem range_isVec (s : Slice U64) (r : core.ops.range.Range Usize) {n f} (h : IsVec q n s.val f)
    (h0 : r.start.val ≤ r.end.val) (h1 : r.end.val ≤ n) :
    core.slice.index.SliceIndexRangeUsizeSlice.index r s
      ⦃ o => IsVec q (r.end.val - r.start.val) o.val fun i => f (r.start.val + i) ⦄ := by
  have := h.len
  step as ⟨o, ho, _⟩
  rw [ho]; exact h.slice' h1

theorem IsVec.drf {n f} {v : VecU} (h : IsVec q n v.val f) : IsVec q n v.deref.val f := by rwa [deref_val]
theorem IsMat.drf {r c f} {v : alloc.vec.Vec VecU} (h : IsMat q r c v.val f) : IsMat q r c v.deref.val f := by
  rwa [deref_val]

section
variable {e : ℕ} [NeZero e] {β : ZMod q}

theorem IsK.drf {x : Kx e β} {v : VecU} (h : IsK v.val x) : IsK v.deref.val x := by rwa [deref_val]
theorem IsKMul.drf {x : Kx e β} {v : alloc.vec.Vec VecU} (h : IsKMul v.val x) : IsKMul v.deref.val x := by
  rwa [deref_val]
theorem IsKVec.drf {n} {x : ℕ → Kx e β} {v : alloc.vec.Vec VecU} (h : IsKVec n v.val x) :
    IsKVec n v.deref.val x := by rwa [deref_val]
theorem KAcc.drf {n k} {x : ℕ → Kx e β} {v : alloc.vec.Vec zq.AccVec} (h : KAcc v.val n k x) :
    KAcc v.deref.val n k x := by rwa [deref_val]

theorem kadd_spec' (h : Zq.WF z q) (a b : Slice U64) {x y : Kx e β} (ha : IsK a.val x) (hb : IsK b.val y) :
    nizk_vec.vadd z a b ⦃ r => IsK r.val (x + y) ⦄ :=
  WP.spec_mono (nvadd_spec h a b ha hb) fun _ hr => hr.congr fun i _ => (kco_add x y i).symm

theorem ksub_spec' (h : Zq.WF z q) (a b : Slice U64) {x y : Kx e β} (ha : IsK a.val x) (hb : IsK b.val y) :
    nizk_vec.vsub z a b ⦃ r => IsK r.val (x - y) ⦄ :=
  WP.spec_mono (nvsub_spec h a b ha hb) fun _ hr => hr.congr fun i _ => (kco_sub x y i).symm

theorem kdots_spec (h : Zq.WF z q) (he : e ≤ 8) (m : Slice VecU) (E : Usize) (a : Slice U64) {r x : Kx e β}
    (hE : E.val = e) (hm : IsKMul m.val r) (ha : IsK a.val x) :
    nizk_vec.dots z m E a ⦃ o => IsK o.val (r * x) ⦄ :=
  WP.spec_mono (dots_spec h m E a hm ha hE.le le_rfl (by omega)) fun _ hr =>
    (hE ▸ hr : IsVec q e _ _).congr fun i _ => (kco_mul r x i).symm

theorem kco_expand (x : Kx e β) : x = ∑ i ∈ range e, kco x i • Kx.y e β ^ i := by
  conv_lhs => rw [← (Kx.basis e β).sum_repr x]
  rw [← Fin.sum_univ_eq_sum_range (fun i => kco x i • Kx.y e β ^ i)]
  refine sum_congr rfl fun i _ => ?_
  simp [kco, i.2]

end

theorem vrange_isVec (s : VecU) (r : core.ops.range.Range Usize) {n f} (h : IsVec q n s.val f)
    (h0 : r.start.val ≤ r.end.val) (h1 : r.end.val ≤ n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U64) s r
      ⦃ o => IsVec q (r.end.val - r.start.val) o.val fun i => f (r.start.val + i) ⦄ :=
  range_isVec s.slice r h h0 h1

theorem AccVec.Rep.weaken {s len k k'} {f g : ℕ → ZMod q} (h : AccVec.Rep q s len k f) (hk : k ≤ k')
    (hf : ∀ i < len, f i = g i) : AccVec.Rep q s len k' g := by
  refine ⟨h.lo, h.mid, h.hi, fun i hi => ?_⟩
  have a := h.val i hi
  have b : 2 * k * accB q ≤ 2 * k' * accB q := Nat.mul_le_mul_right _ (by omega)
  exact ⟨a.lo.trans b, a.mid.trans b, a.hi.trans b, a.val.trans (hf i hi)⟩

theorem axpy_rows_spec (h : Zq.WF z q) (acc : zq.AccVec) (x a : Slice U64) (k : Usize) {m c N f g F}
    (hs : AccVec.Rep q acc k.val c F) (hx : IsVec q m x.val f) (ha : IsVec q N a.val g) (hN : m * k.val ≤ N)
    (hc : c + m ≤ 2 ^ 15) :
    nizk_a.axpy_rows z acc x a k ⦃ o => AccVec.Rep q o k.val (c + m)
      fun j => F j + ∑ i ∈ range m, f i * g (i * k.val + j) ⦄ := by
  unfold nizk_a.axpy_rows nizk_a.axpy_rows_loop
  have hxl := hx.len
  have hal := ha.len
  apply loop.spec_decr_nat (fun (s : zq.AccVec × Usize) => m - s.2.val)
    (fun s => s.2.val ≤ m ∧ AccVec.Rep q s.1 k.val (c + s.2.val)
      fun j => F j + ∑ i ∈ range s.2.val, f i * g (i * k.val + j))
  · rintro ⟨s, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold nizk_a.axpy_rows_loop.body
    dsimp only
    split
    · have hi : i.val < m := by scalar_tac
      have hk : (i.val + 1) * k.val ≤ N := le_trans (Nat.mul_le_mul_right _ hi) hN
      have hk' : (i.val + 1) * k.val = i.val * k.val + k.val := by ring
      have hmax : N ≤ Usize.max := by scalar_tac
      step with idx_spec as ⟨v, hv⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      rw [hi4] at hi5
      step with range_isVec a { start := i3, «end» := i5 } ha (by dsimp only; omega) (by dsimp only; omega) as ⟨w, hw⟩
      have e : i5.val - i3.val = k.val := by omega
      simp only [e] at hw
      step with AccVec.axpy_spec h h2 (by omega) v w (hv ▸ hx.bd _ (by omega)) hw.bd hw.len.le as ⟨o, ho⟩
      refine ⟨by omega, ?_, by omega⟩
      refine ho.weaken (by omega) fun j hj => ?_
      rw [hi4, sum_range_succ, add_assoc, hw.val j hj, hi3, hv, ← hx.val _ hi]; rfl
    · have : i.val = m := by scalar_tac
      simp only [WP.spec_ok]
      exact this ▸ h2
  · exact ⟨by simp, by simpa using hs⟩

theorem axpy_planes_spec (h : Zq.WF z q) (acc : alloc.vec.Vec zq.AccVec) (c : Usize) (x : Slice U64) (a : Slice VecU)
    (k : Usize) {m n e W N f G} {F : ℕ → ℕ → ZMod q} (hl : acc.val.length = W) (hW : c.val + e ≤ W)
    (hs : ∀ i < W, AccVec.Rep q acc.val[i]! k.val n (F i)) (hx : IsVec q m x.val f) (ha : IsMat q e N a.val G)
    (hN : m * k.val ≤ N) (hc : n + m ≤ 2 ^ 15) :
    nizk_a.axpy_planes z acc c x a k ⦃ o => o.val.length = W ∧ ∀ i < W, AccVec.Rep q o.val[i]! k.val (n + m)
      fun j => F i j + if c.val ≤ i ∧ i < c.val + e then ∑ t ∈ range m, f t * G (i - c.val) (t * k.val + j) else 0 ⦄ := by
  unfold nizk_a.axpy_planes nizk_a.axpy_planes_loop
  have hal := ha.len
  apply loop.spec_decr_nat (fun (s : alloc.vec.Vec zq.AccVec × Usize) => e - s.2.val)
    (fun s => s.2.val ≤ e ∧ s.1.val.length = W ∧ ∀ i < W, AccVec.Rep q s.1.val[i]! k.val
      (if c.val ≤ i ∧ i < c.val + s.2.val then n + m else n)
      fun j => F i j + if c.val ≤ i ∧ i < c.val + s.2.val then ∑ t ∈ range m, f t * G (i - c.val) (t * k.val + j) else 0)
  · rintro ⟨s, u⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold nizk_a.axpy_planes_loop.body
    dsimp only
    split
    · have hu : u.val < e := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨av, back, hav, hback⟩
      step with idx_spec as ⟨v, hv⟩
      have r0 := h3 i1.val (by omega)
      rw [if_neg (by omega), getElem!_pos s.val i1.val (by omega), ← hav] at r0
      step with axpy_rows_spec h av x v.deref k r0 hx (IsVec.drf (hv ▸ ha.row _ hu)) hN hc as ⟨o, ho⟩
      step as ⟨j1, hj1⟩
      subst hback
      refine ⟨by omega, by simpa using h2, fun i hi => ?_, by omega⟩
      by_cases e1 : i = i1.val
      · subst e1
        have : (s.set i1 o).val[i1.val]! = o := by simp_lists
        rw [this, if_pos (by omega)]
        refine ho.weaken le_rfl fun j _ => ?_
        rw [if_neg (by omega), if_pos (by omega), add_zero, hi1, Nat.add_sub_cancel_left]
      · have : (s.set i1 o).val[i]! = s.val[i]! := by simp_lists
        rw [this]
        have e2 : (c.val ≤ i ∧ i < c.val + j1.val) ↔ (c.val ≤ i ∧ i < c.val + u.val) := by omega
        simp only [e2]; exact h3 i hi
    · have : u.val = e := by scalar_tac
      simp only [WP.spec_ok]
      subst this
      exact ⟨h2, fun i hi => (h3 i hi).weaken (by split <;> omega) fun _ _ => rfl⟩
  · refine ⟨by simp, hl, fun i hi => ?_⟩
    have e2 : ¬(c.val ≤ i ∧ i < c.val + (0#usize).val) := by simp
    simp only [e2, if_false, add_zero]; exact hs i hi

/-- Planes shifted by `c` and summed against the powers of `Y`. -/
theorem shift_sum {e : ℕ} {β : ZMod q} {c W : ℕ} (hW : c + e ≤ W) (g : ℕ → ZMod q) :
    ∑ i ∈ range W, (if c ≤ i ∧ i < c + e then g (i - c) else 0) • Kx.y e β ^ i =
      Kx.y e β ^ c * ∑ i ∈ range e, g i • Kx.y e β ^ i := by
  simp only [ite_smul, zero_smul]
  rw [← sum_filter, mul_sum]
  have : (range W).filter (fun i => c ≤ i ∧ i < c + e) = Ico c (c + e) := by
    ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.add_sub_cancel_left, pow_add, mul_smul_comm]

/-- `⟨a(r), V_low⟩` split into the rows and the unit vectors. -/
theorem dot_foldAll_tabA {K : Type} [Field K] [DecidableEq K] {m k d μ : ℕ} (h1 : 1 ≤ μ) (hm : m + 2 * μ ≤ 2 ^ μ) (hk : 2 * μ ≤ k)
    (hd : k ≤ d) {r : List K} (hr : r.length = μ) (A : ℕ → K) (V : Fin d → K) :
    TailA.dot (foldAll μ r (TailA.tabA μ fun (i : Fin m) (c : Fin k) => A (i * k + c)) 0) (Polynomial.ofFn _ V) =
      ∑ j ∈ range k, (∑ i ∈ range m, eqv μ r (slot μ i) * A (i * k + j)) * ext0 V j +
        ∑ j ∈ range (2 * μ), eqv μ r (resPoint μ j) * ext0 V j := by
  have col : ∀ c : Fin k, foldAll μ r (TailA.tabA μ fun (i : Fin m) (c : Fin k) => A (i * k + c)) 0 c =
      ∑ i ∈ range m, eqv μ r (slot μ i) * A (i * k + c) + if c.val < 2 * μ then eqv μ r (resPoint μ c) else 0 := by
    intro c
    have t : ∀ i, TailA.tabA μ (fun (i : Fin m) (c : Fin k) => A (i * k + c)) i c =
        (∑ u : Fin m, if slot μ u = i then A (u * k + c) else 0) +
          if c.val < 2 * μ ∧ i = resPoint μ c then 1 else 0 := by
      intro i
      unfold TailA.tabA
      rcases hc' : reserved μ i with _ | c'
      · dsimp only
        rw [if_neg (by rw [← reserved_iff h1, hc']; simp), add_zero, Finset.sum_apply]
        exact sum_congr rfl fun u _ => by split <;> rfl
      · dsimp only
        rw [sum_eq_zero fun u _ => if_neg fun e => by
          have := slot_reserved h1 hm u; rw [e, hc'] at this; cases this]
        rw [zero_add]
        refine if_congr ?_ rfl rfl
        rw [← reserved_iff h1, hc', Option.some.injEq, eq_comm]
    rw [foldAll_eq_sum hr, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, t, mul_add, sum_add_distrib, mul_sum, mul_ite, mul_zero, mul_one]
    congr 1
    · rw [sum_comm, ← Fin.sum_univ_eq_sum_range (fun i => eqv μ r (slot μ i) * A (i * k + c))]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_ite_eq, if_pos (mem_range.2 (slot_lt h1 hm u))]
    · by_cases hc : c.val < 2 * μ
      · simp only [hc, true_and, if_true]
        rw [sum_ite_eq', if_pos (mem_range.2 (resPoint_lt h1 hc))]
      · simp [hc]
  unfold TailA.dot
  simp only [col]
  have co : ∀ c : Fin k, (Polynomial.ofFn d V).coeff c = ext0 V c := fun c => by
    have : c.val < d := by omega
    rw [Polynomial.ofFn_coeff_eq_val_of_lt _ this, ext0, dif_pos this]
  simp only [co, add_mul, sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun j => (∑ i ∈ range m, eqv μ r (slot μ i) * A (i * k + j)) * ext0 V j),
    Fin.sum_univ_eq_sum_range (fun j => (if j < 2 * μ then eqv μ r (resPoint μ j) else 0) * ext0 V j)]
  congr 1
  simp only [ite_mul, zero_mul]
  rw [← sum_filter]
  congr 1
  ext j; simp only [mem_filter, mem_range]; omega

variable {p : nizk_a.ParamsA} {B : ℕ} [NeZero p.e.val]
  [Fact (Irreducible (Polynomial.X ^ p.e.val - Polynomial.C (p.beta.val : ZMod q)))]

@[step] theorem chain_spec (h : Zq.WF z q) (hp : ParamsA.WF q p B) (t : VecU) (ms rs : Slice VecU) {k l η nz : ℕ}
    {τ : Kx p.e.val (p.beta.val : ZMod q)} {msgs : List (TailA.Msg (ZMod q) (Kx p.e.val (p.beta.val : ZMod q)) (k + l) η nz)}
    {r : List (Kx p.e.val (p.beta.val : ZMod q))} (ht : IsK t.val τ) (hl : ms.val.length = p.mu.val)
    (hm : ∀ j < p.mu.val, IsVec q (p.e.val + p.e.val) ms.val[j]!.val fun i =>
      if i < p.e.val then kco (TailA.getS msgs j).1 i else kco (TailA.getS msgs j).2 (i - p.e.val))
    (hr : IsKList rs.val r) (hrl : r.length = p.mu.val) :
    nizk_a.chain z p t ms rs ⦃ o => IsK o.val (TailA.claim τ msgs r p.mu.val) ⦄ := by
  unfold nizk_a.chain nizk_a.chain_loop
  have he := hp.ext.le
  apply loop.spec_decr_nat (fun (s : VecU × Usize) => p.mu.val - s.2.val)
    (fun s => s.2.val ≤ p.mu.val ∧ IsK s.1.val (TailA.claim τ msgs r s.2.val))
  · rintro ⟨c, j⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold nizk_a.chain_loop.body
    dsimp only
    split
    · have hj : j.val < p.mu.val := by scalar_tac
      step with idx_spec as ⟨v, hv⟩
      have hm' := hv ▸ hm _ hj
      have a0 := vrange_isVec v { start := 0#usize, «end» := p.e } hm' (by simp) (by simp)
      step with a0 as ⟨m0, hm0⟩
      step as ⟨i1, hi1⟩
      have a2 := vrange_isVec v { start := p.e, «end» := i1 } hm' (by simp; omega) (by simp; omega)
      step with a2 as ⟨m2, hm2⟩
      have k0 : IsK m0.val (TailA.getS msgs j.val).1 := by
        simp only [Nat.sub_zero, zero_add] at hm0
        exact hm0.congr fun i hi => if_pos hi
      have k2 : IsK m2.val (TailA.getS msgs j.val).2 := by
        have e2 : i1.val - p.e.val = p.e.val := by omega
        simp only [e2] at hm2
        exact hm2.congr fun i hi => by rw [if_neg (by omega), Nat.add_sub_cancel_left]
      have hrl' := hr.1
      step with idx_spec as ⟨v1, hv1⟩
      have kr : IsK v1.deref.val (r.getD j.val 0) := by rw [deref_val, hv1]; exact hr.2 _ (by omega)
      step with kmat_spec h hp.ext _ kr as ⟨mr, hmr⟩
      step with ksub_spec' h c.deref m0 h2.drf k0 as ⟨v2, hv2⟩
      step with ksub_spec' h v2.deref m0 hv2.drf k0 as ⟨v3, hv3⟩
      step with ksub_spec' h v3.deref m2 hv3.drf k2 as ⟨m1, hm1⟩
      step with kdots_spec h he mr.deref p.e m2 rfl hmr.drf k2 as ⟨v4, hv4⟩
      step with kadd_spec' h m1.deref v4.deref hm1.drf hv4.drf as ⟨inner, hin⟩
      step with kdots_spec h he mr.deref p.e inner.deref rfl hmr.drf hin.drf as ⟨v5, hv5⟩
      step with kadd_spec' h m0 v5.deref k0 hv5.drf as ⟨c1, hc1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hj1, TailA.claim, chainStep]
      convert hc1 using 1; ring
    · have : j.val = p.mu.val := by scalar_tac
      simp only [WP.spec_ok]
      exact this ▸ h2
  · exact ⟨by simp, ht⟩

theorem mix_rows_spec (h : Zq.WF z q) (hp : ParamsA.WF q p B) (es a : Slice VecU)
    {E A : ℕ → Kx p.e.val (p.beta.val : ZMod q)} (he : IsMat q p.e.val p.m.val es.val fun c i => kco (E i) c)
    (ha : IsMat q p.e.val (p.m.val * p.k.val) a.val fun c i => kco (A i) c) :
    nizk_a.mix_rows z p es a ⦃ o => o.val.length = p.e.val ∧
      IsKVec p.k.val o.val fun j => ∑ i ∈ range p.m.val, E i * A (i * p.k.val + j) ⦄ := by
  unfold nizk_a.mix_rows
  have h8 := hp.ext.le
  have hm : p.m.val ≤ 2 ^ 12 := by have := hp.nr; have := hp.decs.rows; omega
  step with kacc_new_spec (p.beta.val : ZMod q) p.e p.k rfl h8 as ⟨acc, hacc⟩
  have loop : nizk_a.mix_rows_loop z p.k p.e es a acc 0#usize ⦃ o => KAcc o.val p.k.val (p.e.val * p.m.val)
      fun j => ∑ c ∈ range p.e.val, ∑ i ∈ range p.m.val,
        kco (E i) c • Kx.y p.e.val (p.beta.val : ZMod q) ^ c * A (i * p.k.val + j) ⦄ := by
    unfold nizk_a.mix_rows_loop
    have hel := he.len
    apply loop.spec_decr_nat (fun (s : alloc.vec.Vec zq.AccVec × Usize) => p.e.val - s.2.val)
      (fun s => s.2.val ≤ p.e.val ∧ KAcc s.1.val p.k.val (s.2.val * p.m.val)
        fun j => ∑ c ∈ range s.2.val, ∑ i ∈ range p.m.val,
          kco (E i) c • Kx.y p.e.val (p.beta.val : ZMod q) ^ c * A (i * p.k.val + j))
    · rintro ⟨s, c⟩ ⟨h1, h2, F, h3, h4⟩
      dsimp only at h1 h2 h3 h4 ⊢
      unfold nizk_a.mix_rows_loop.body
      split
      · have hc : c.val < p.e.val := by scalar_tac
        have hb : c.val * p.m.val + p.m.val ≤ 2 ^ 15 := by nlinarith
        step with idx_spec as ⟨v, hv⟩
        step with axpy_planes_spec h s c v.deref a p.k h2 (by omega) h3 (IsVec.drf (hv ▸ he.row _ hc)) ha le_rfl hb as ⟨o, ho, ho'⟩
        step as ⟨c1, hc1⟩
        refine ⟨by omega, ⟨ho, _, fun i hi => (ho' i hi).weaken (by rw [hc1, add_mul]; omega) fun _ _ => rfl, fun j hj => ?_⟩, by omega⟩
        simp only [add_smul, sum_add_distrib]
        rw [hc1, sum_range_succ, h4 j hj, shift_sum (by omega)
          (fun u => ∑ t ∈ range p.m.val, kco (E t) c.val * kco (A (t * p.k.val + j)) u)]
        congr 1
        have x : ∑ u ∈ range p.e.val, (∑ t ∈ range p.m.val, kco (E t) c.val * kco (A (t * p.k.val + j)) u) •
            Kx.y p.e.val (p.beta.val : ZMod q) ^ u = ∑ t ∈ range p.m.val, kco (E t) c.val • A (t * p.k.val + j) := by
          simp only [sum_smul]
          rw [sum_comm]
          refine sum_congr rfl fun t _ => ?_
          conv_rhs => rw [kco_expand (A (t * p.k.val + j))]
          simp only [smul_sum, mul_smul]
        rw [x, mul_sum]
        exact sum_congr rfl fun t _ => by rw [smul_mul_assoc, mul_smul_comm]
      · have : c.val = p.e.val := by scalar_tac
        simp only [WP.spec_ok]
        rw [this] at h3 h4
        exact ⟨h2, F, h3, h4⟩
    · exact ⟨by simp, by simpa using hacc⟩
  step with loop as ⟨acc1, h1⟩
  refine WP.spec_mono (kacc_finish_spec h h8 p.e p.beta acc1.deref rfl hp.beta rfl h1.drf (by nlinarith)) fun o ho => ⟨ho.1, ?_⟩
  convert ho.2 using 2 with j
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul, ← kco_expand]

theorem kv_dot_spec (h : Zq.WF z q) (hp : ParamsA.WF q p B) (a b : Slice VecU) (len : Usize) {n}
    {f g : ℕ → Kx p.e.val (p.beta.val : ZMod q)} (ha : IsKVec len.val a.val f)
    (hb : IsMat q p.e.val n b.val fun c j => kco (g j) c) (hn : len.val ≤ n) :
    nizk_a.kv_dot z p a b len ⦃ o => IsK o.val (∑ j ∈ range len.val, f j * g j) ⦄ := by
  unfold nizk_a.kv_dot
  have h8 := hp.ext.le
  step with kacc_new_spec (p.beta.val : ZMod q) p.e len rfl h8 as ⟨acc, hacc⟩
  step with window_spec b 0#usize len hb (by simp) hn as ⟨w, hw⟩
  have hw' : IsKVec len.val w.deref.val g := IsKVec.drf ((isKVec_iff hw.len).2 (by simpa using hw))
  step with kacc_mac_spec h h8 acc a w.deref hacc (by omega) ha hw' as ⟨a1, h1⟩
  step with kacc_finish_spec h h8 p.e p.beta a1.deref rfl hp.beta rfl h1.drf (by omega) as ⟨v, hv, hv'⟩
  simpa using kv_sum_spec h v.deref (by rwa [deref_val]) hv'.drf

@[step] theorem final_value_spec (h : Zq.WF z q) (hp : ParamsA.WF q p B) (eq : Slice VecU) (sl : Slice Usize)
    (a v : Slice VecU) {r : List (Kx p.e.val (p.beta.val : ZMod q))} {A : ℕ → Kx p.e.val (p.beta.val : ZMod q)}
    {V : Fin (p.k.val + p.decs.ell.val + 1) → Kx p.e.val (p.beta.val : ZMod q)} (hrl : r.length = p.mu.val)
    (he : IsMat q p.e.val (2 ^ p.mu.val) eq.val fun c i => kco (eqv p.mu.val r i) c)
    (hl : sl.val.length = p.m.val) (hs : ∀ i < p.m.val, sl.val[i]!.val = slot p.mu.val i)
    (ha : IsMat q p.e.val (p.m.val * p.k.val) a.val fun c i => kco (A i) c)
    (hv : IsMat q p.e.val (p.k.val + p.decs.ell.val + 1) v.val fun c j => kco (ext0 V j) c) :
    nizk_a.final_value z p eq sl a v ⦃ o => IsK o.val (TailA.dot (foldAll p.mu.val r (TailA.tabA p.mu.val
      fun (i : Fin p.m.val) (c : Fin p.k.val) => A (i * p.k.val + c)) 0) (Polynomial.ofFn _ V)) ⦄ := by
  unfold nizk_a.final_value
  obtain ⟨m1, m2⟩ := hp.mu
  obtain ⟨c1, c2⟩ := hp.cube
  step with picks_spec eq sl he (fun i hi => by
    rw [hs i (hl ▸ hi)]; exact slot_lt m1 c1 ⟨i, hl ▸ hi⟩) as ⟨v1, hv1⟩
  have hv1' : IsMat q p.e.val p.m.val v1.deref.val fun c i => kco (eqv p.mu.val r (slot p.mu.val i)) c := by
    rw [hl] at hv1; rw [deref_val]; exact hv1.congr fun c _ i hi => by rw [hs i hi]
  step with mix_rows_spec h hp v1.deref a hv1' ha as ⟨v2, _, hv2⟩
  step with kv_dot_spec h hp v2.deref v p.k hv2.drf hv (by omega) as ⟨rows, hrows⟩
  step with reserved_points_spec p.mu m1 m2 as ⟨v3, l3, hv3⟩
  step with picks_spec eq v3.deref he (fun i hi => by
    have hi' : i < 2 * p.mu.val := by rwa [deref_val, l3] at hi
    rw [deref_val, hv3 i hi']; exact resPoint_lt m1 hi') as ⟨v4, hv4⟩
  step as ⟨i, hi⟩
  have hi' : i.val = p.mu.val := by scalar_tac
  step as ⟨i1, hi1⟩
  have e1 : i1.val = 2 * p.mu.val := by omega
  have hv4' : IsKVec i1.val v4.deref.val fun j => eqv p.mu.val r (resPoint p.mu.val j) := by
    refine IsKVec.drf ((isKVec_iff hv4.len).2 ?_)
    rw [deref_val, l3] at hv4
    rw [e1]; exact hv4.congr fun c _ j hj => by rw [hv3 j hj]
  step with kv_dot_spec h hp v4.deref v i1 hv4' hv (by omega) as ⟨u, hu⟩
  rw [dot_foldAll_tabA m1 c1 c2 (by omega) hrl, ← e1]
  exact kadd_spec' h rows.deref u.deref hrows.drf hu.drf

end Sylvanite.Impl
