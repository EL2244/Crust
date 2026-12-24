import Sylvanite.Proof.Impl.RingNtt
import Sylvanite.Proof.Impl.ZqAcc
/-! ring.rs: products on values, over `Neg (ZMod q) N` and `Matrix.mulVec`. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl
section
variable {r : ring.Ring} {q : ℕ}

theorem inner_blocks (h : Zq.WF r.zq q) (hn : 0 < r.n.val) (m v : Slice U64) (first step k : Usize)
    (hm : Bd q m.val) (hv : Bd q v.val) (hk : k.val ≤ 2 ^ 15)
    (lm : ∀ j < k.val, (first.val + j * step.val + 1) * r.n.val ≤ m.val.length)
    (lv : k.val * r.n.val ≤ v.val.length) :
    r.inner m first step v k ⦃ o => o.val.length = r.n.val ∧ Bd q o.val ∧ ∀ c < r.n.val,
      vw q o.val c = ∑ j ∈ Finset.range k.val,
        vw q m.val ((first.val + j * step.val) * r.n.val + c) * vw q v.val (j * r.n.val + c) ⦄ := by
  unfold ring.Ring.inner
  step with AccVec.new_spec q as ⟨a0, h0⟩
  have : ring.Ring.inner_loop r r.zq m first step v k a0 0#usize ⦃ a => ∃ f,
      AccVec.Rep q a r.n.val k.val f ∧ ∀ c < r.n.val, f c = ∑ j ∈ Finset.range k.val,
        vw q m.val ((first.val + j * step.val) * r.n.val + c) * vw q v.val (j * r.n.val + c) ⦄ := by
    unfold ring.Ring.inner_loop
    apply loop.spec_decr_nat (fun p : zq.AccVec × Usize => k.val - p.2.val)
      (fun p => p.2.val ≤ k.val ∧ ∃ f, AccVec.Rep q p.1 r.n.val p.2.val f ∧
        ∀ c < r.n.val, f c = ∑ j ∈ Finset.range p.2.val,
        vw q m.val ((first.val + j * step.val) * r.n.val + c) * vw q v.val (j * r.n.val + c))
    · rintro ⟨x, j⟩ ⟨h1, f, h2, h3⟩
      dsimp only at h1 h2 h3 ⊢
      unfold ring.Ring.inner_loop.body
      split
      · have hj : j.val < k.val := by scalar_tac
        have b1 := blk_le (N := r.n.val) hj
        have b2 := lm _ hj
        have b3 : first.val + j.val * step.val ≤ (first.val + j.val * step.val) * r.n.val :=
          Nat.le_mul_of_pos_right _ hn
        rw [add_mul _ 1, one_mul] at b2
        have := m.property
        have := v.property
        step as ⟨i, hi⟩
        step as ⟨i1, hi1⟩
        rw [hi] at hi1
        rw [← hi1] at b2 b3
        step as ⟨s, hs⟩
        step as ⟨t, ht⟩
        step as ⟨e, he⟩
        step as ⟨s1, a1, a2⟩
        step as ⟨e2, he2⟩
        step as ⟨s2, a3, a4⟩
        have := AccVec.mac_spec h h2 (by omega) s1 s2 (a1 ▸ hm.slice (by scalar_tac))
          (a3 ▸ hv.slice (by scalar_tac)) (by scalar_tac) (by scalar_tac)
        step with this as ⟨y, hy⟩
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ⟨_, hj1 ▸ hy, fun c hc => ?_⟩, by omega⟩
        rw [hj1, Finset.sum_range_succ, h3 c hc, a1, a3, vw_slice q (by scalar_tac) (by scalar_tac),
          vw_slice q (by scalar_tac) (by scalar_tac), hs, ht, hi1]
      · have : j.val = k.val := by scalar_tac
        simp only [WP.spec_ok]
        exact ⟨f, this ▸ h2, this ▸ h3⟩
    · exact ⟨by simp, _, h0, by simp⟩
  step with this as ⟨a, f, h1, h2⟩
  apply WP.spec_mono (AccVec.finish_spec h h1 hk)
  rintro o ⟨o1, o2, o3⟩
  exact ⟨o1, o2, fun c hc => (o3 c hc).trans (h2 c hc)⟩

theorem matvec_blocks (h : Zq.WF r.zq q) (hn : 0 < r.n.val) (m v : Slice U64) (rows cols : Usize)
    (hm : Bd q m.val) (hv : Bd q v.val) (hk : cols.val ≤ 2 ^ 15)
    (lm : rows.val * cols.val * r.n.val ≤ m.val.length) (lv : cols.val * r.n.val ≤ v.val.length)
    (ho : rows.val * r.n.val ≤ Usize.max) :
    r.matvec m rows cols v ⦃ o => Blocks q r.n.val rows.val o.val fun i c =>
      ∑ j ∈ Finset.range cols.val,
        vw q m.val ((i * cols.val + j) * r.n.val + c) * vw q v.val (j * r.n.val + c) ⦄ := by
  unfold ring.Ring.matvec ring.Ring.matvec_loop
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec U64 × Usize => rows.val - p.2.val)
    (fun p => p.2.val ≤ rows.val ∧ Blocks q r.n.val p.2.val p.1.val fun i c =>
      ∑ j ∈ Finset.range cols.val,
        vw q m.val ((i * cols.val + j) * r.n.val + c) * vw q v.val (j * r.n.val + c))
  · rintro ⟨x, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold ring.Ring.matvec_loop.body
    split
    · have hi : i.val < rows.val := by scalar_tac
      have b1 := blk_le (N := r.n.val) hi
      have b2 := blk_le (N := cols.val) hi
      have b3 : rows.val * cols.val ≤ rows.val * cols.val * r.n.val := Nat.le_mul_of_pos_right _ hn
      have := m.property
      step as ⟨s, hs⟩
      have := inner_blocks h hn m v s 1#usize cols hm hv hk (fun j hj =>
        (Nat.mul_le_mul_right _ (by scalar_tac)).trans lm) lv
      step with this as ⟨y, y1, y2, y3⟩
      have := extend_spec x y (by rw [h2.len, y1]; exact b1.trans ho)
      step with this as ⟨o, ho⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ho, hi1]
      exact h2.append y1 y2 fun c hc => by simpa [hs] using y3 c hc
    · have : i.val = rows.val := by scalar_tac
      simp only [WP.spec_ok]
      exact this ▸ h2
  · exact ⟨by simp, Blocks.nil _ _ _⟩

theorem matvec_t_blocks (h : Zq.WF r.zq q) (hn : 0 < r.n.val) (m v : Slice U64) (rows cols : Usize)
    (hm : Bd q m.val) (hv : Bd q v.val) (hk : rows.val ≤ 2 ^ 15)
    (lm : rows.val * cols.val * r.n.val ≤ m.val.length) (lv : rows.val * r.n.val ≤ v.val.length)
    (ho : cols.val * r.n.val ≤ Usize.max) :
    r.matvec_t m rows cols v ⦃ o => Blocks q r.n.val cols.val o.val fun j c =>
      ∑ i ∈ Finset.range rows.val,
        vw q m.val ((i * cols.val + j) * r.n.val + c) * vw q v.val (i * r.n.val + c) ⦄ := by
  unfold ring.Ring.matvec_t ring.Ring.matvec_t_loop
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec U64 × Usize => cols.val - p.2.val)
    (fun p => p.2.val ≤ cols.val ∧ Blocks q r.n.val p.2.val p.1.val fun j c =>
      ∑ i ∈ Finset.range rows.val,
        vw q m.val ((i * cols.val + j) * r.n.val + c) * vw q v.val (i * r.n.val + c))
  · rintro ⟨x, j⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold ring.Ring.matvec_t_loop.body
    split
    · have hj : j.val < cols.val := by scalar_tac
      have b1 := blk_le (N := r.n.val) hj
      have := inner_blocks h hn m v j cols rows hm hv hk (fun i hi =>
        (Nat.mul_le_mul_right _ (by have := blk_le (N := cols.val) hi; omega)).trans lm) lv
      step with this as ⟨y, y1, y2, y3⟩
      have := extend_spec x y (by rw [h2.len, y1]; exact b1.trans ho)
      step with this as ⟨o, ho⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ho, hi1]
      exact h2.append y1 y2 fun c hc => by simpa [add_comm j.val] using y3 c hc
    · have : j.val = cols.val := by scalar_tac
      simp only [WP.spec_ok]
      exact this ▸ h2
  · exact ⟨by simp, Blocks.nil _ _ _⟩

theorem scale_blocks (h : Zq.WF r.zq q) (hn : 0 < r.n.val) (a v : Slice U64) (k : ℕ)
    (ha : Bd q a.val) (hv : Bd q v.val) (la : r.n.val ≤ a.val.length)
    (lv : v.val.length = k * r.n.val) :
    r.scale a v ⦃ o => Blocks q r.n.val k o.val fun i c =>
      vw q a.val c * vw q v.val (i * r.n.val + c) ⦄ := by
  unfold ring.Ring.scale
  step as ⟨kk, hk⟩
  have hk' : k = kk.val := by rw [hk]; simp [lv, Nat.mul_div_cancel _ hn]
  clear hk
  subst hk'
  unfold ring.Ring.scale_loop
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec U64 × Usize => kk.val - p.2.val)
    (fun p => p.2.val ≤ kk.val ∧ Blocks q r.n.val p.2.val p.1.val fun i c =>
      vw q a.val c * vw q v.val (i * r.n.val + c))
  · rintro ⟨x, j⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold ring.Ring.scale_loop.body
    split
    · have hj : j.val < kk.val := by scalar_tac
      have b1 := blk_le (N := r.n.val) hj
      have := v.property
      have := inner_blocks h hn v a j 0#usize 1#usize hv ha (by simp) (fun i hi => by
        simpa [add_mul, lv] using b1) (by simpa using la)
      step with this as ⟨y, y1, y2, y3⟩
      have := extend_spec x y (by rw [h2.len, y1]; omega)
      step with this as ⟨o, ho⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ho, hi1]
      exact h2.append y1 y2 fun c hc => by simpa [mul_comm (vw q a.val c)] using y3 c hc
    · have : j.val = kk.val := by scalar_tac
      simp only [WP.spec_ok]
      exact this ▸ h2
  · exact ⟨by simp, Blocks.nil _ _ _⟩

end

variable {r : ring.Ring} {q N logn : ℕ} {ψ : ZMod q}

theorem matvec_spec (h : Ring.WF r q N logn ψ) (m a : Slice U64) (rows cols : Usize)
    {M : Matrix (Fin rows.val) (Fin cols.val) (Neg (ZMod q) N)} {v : Fin cols.val → Neg (ZMod q) N}
    (hm : MatVals h m.val M) (ha : Vals h a.val v) (hk : cols.val ≤ 2 ^ 15)
    (ho : rows.val * N ≤ Usize.max) :
    r.matvec m rows cols a ⦃ o => Vals h o.val (M.mulVec v) ⦄ := by
  have hp := h.pos
  obtain rfl := h.n_eq
  apply WP.spec_mono (matvec_blocks h.zq hp m a rows cols hm.red ha.red hk hm.len.ge ha.len.ge ho)
  refine fun o ho => ⟨ho.len, ho.red, fun i => funext fun c => (ho.eq i i.2 c c.2).trans ?_⟩
  rw [Finset.sum_range, show M.mulVec v i = ∑ j, M i j * v j from rfl, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul, ← hm.eq, ← ha.eq]; rfl

theorem matvec_t_spec (h : Ring.WF r q N logn ψ) (m a : Slice U64) (rows cols : Usize)
    {M : Matrix (Fin rows.val) (Fin cols.val) (Neg (ZMod q) N)} {v : Fin rows.val → Neg (ZMod q) N}
    (hm : MatVals h m.val M) (ha : Vals h a.val v) (hk : rows.val ≤ 2 ^ 15)
    (ho : cols.val * N ≤ Usize.max) :
    r.matvec_t m rows cols a ⦃ o => Vals h o.val (M.transpose.mulVec v) ⦄ := by
  have hp := h.pos
  obtain rfl := h.n_eq
  apply WP.spec_mono (matvec_t_blocks h.zq hp m a rows cols hm.red ha.red hk hm.len.ge ha.len.ge ho)
  refine fun o ho => ⟨ho.len, ho.red, fun j => funext fun c => (ho.eq j j.2 c c.2).trans ?_⟩
  rw [Finset.sum_range, show M.transpose.mulVec v j = ∑ i, M i j * v i from rfl, map_sum,
    Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, ← hm.eq, ← ha.eq]; rfl

theorem scale_spec (h : Ring.WF r q N logn ψ) {k : ℕ} (c a : Slice U64) {t : Neg (ZMod q) N}
    {v : Fin k → Neg (ZMod q) N} (hc : Vals h c.val fun _ : Fin 1 => t) (ha : Vals h a.val v) :
    r.scale c a ⦃ o => Vals h o.val fun i => t * v i ⦄ := by
  have hp := h.pos
  obtain rfl := h.n_eq
  apply WP.spec_mono (scale_blocks h.zq hp c a k hc.red ha.red (by rw [hc.len, one_mul]) ha.len)
  refine fun o ho => ⟨ho.len, ho.red, fun i => funext fun x => (ho.eq i i.2 x x.2).trans ?_⟩
  rw [map_mul, ← hc.eq 0, ← ha.eq]; simp [blk]

end Sylvanite.Impl
