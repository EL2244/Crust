import Sylvanite.Proof.Impl.NizkKco
import Sylvanite.Proof.Impl.NizkVecF
import Sylvanite.Proof.Impl.ExtMul
import Sylvanite.Proof.Impl.Ntt
/-! The helpers of nizk_vec.rs over `K`. -/
open Aeneas Aeneas.Std sylvanite_core Finset

namespace Sylvanite.Impl
variable {q : ℕ} {z : zq.Zq}

namespace VecK

theorem get_push {α} [Inhabited α] (l : List α) (x : α) (i : ℕ) (hi : i ≤ l.length) :
    (l ++ [x])[i]! = if i < l.length then l[i]! else x := by
  split
  · rename_i h; simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]
  · obtain rfl : i = l.length := by omega
    simp

theorem kget_set {α} [Inhabited α] (l : List α) {i : ℕ} (x : α) (hi : i < l.length) (j : ℕ) :
    (l.set i x)[j]! = if j = i then x else l[j]! := by
  split_ifs with h
  · subst h; simp [hi]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem mat_push {r c M} {f : ℕ → ℕ → ZMod q} (h : IsMat q r c M f) {v : VecU} (hv : IsVec q c v.val (f r)) :
    IsMat q (r + 1) c (M ++ [v]) f :=
  ⟨by simp [h.len], fun i hi => by
    rw [get_push _ _ _ (by rw [h.len]; omega), h.len]
    split
    · exact h.row i ‹_›
    · obtain rfl : i = r := by omega
      exact hv⟩

theorem mat_nil {c} {f : ℕ → ℕ → ZMod q} : IsMat q 0 c [] f := ⟨rfl, by simp⟩

theorem vec_push {n l} {f : ℕ → ZMod q} (h : IsVec q n l f) {x : U64} (hx : x.val < q) (hv : (x.val : ZMod q) = f n) :
    IsVec q (n + 1) (l ++ [x]) f := by
  have g := fun i (hi : i < n + 1) => get_push l x i (by rw [h.len]; omega)
  refine ⟨by simp [h.len], fun i hi => ?_, fun i hi => ?_⟩
  · rw [g i (by simpa [h.len] using hi)]
    split
    · exact h.bd i ‹_›
    · exact hx
  · unfold vw
    rw [g i hi, h.len]
    split
    · exact h.val i ‹_›
    · obtain rfl : i = n := by omega
      exact hv

theorem vec_prefix {n m l} {f : ℕ → ZMod q} (h : Bd q l) (hl : l.length = n) (hm : m ≤ n)
    (hf : ∀ i < m, vw q l i = f i) : IsVec q m (l.slice 0 m) f := by
  have g : ∀ i < m, (l.slice 0 m)[i]! = l[i]! := fun i hi => by
    simp [List.slice, List.getElem!_eq_getElem?_getD, hi]
  have hlen : (l.slice 0 m).length = m := by simp [List.slice]; omega
  exact ⟨hlen, fun i hi => by rw [g i (hlen ▸ hi)]; exact h i (by omega),
    fun i hi => by unfold vw; rw [g i hi]; exact hf i hi⟩

theorem clone_spec (v : VecU) : alloc.vec.CloneVec.clone core.clone.CloneU64 v ⦃ r => r.val = v.val ⦄ := by
  unfold alloc.vec.CloneVec.clone
  apply WP.spec_bind (Slice.clone_spec (by intros; rfl))
  rintro s rfl
  simp [alloc.vec.Vec.val]

theorem kto_vec_spec (s : Slice U64) : alloc.slice.Slice.to_vec core.clone.CloneU64 s ⦃ r => r.val = s.val ⦄ := by
  apply WP.spec_mono (alloc.slice.Slice.to_vec_spec _ s (by intros; rfl))
  rintro r rfl
  rfl

theorem acc_mono {s len k k'} {f : ℕ → ZMod q} (h : AccVec.Rep q s len k f) (hk : k ≤ k') : AccVec.Rep q s len k' f :=
  ⟨h.lo, h.mid, h.hi, fun i hi => (h.val i hi).mono (by omega)⟩

theorem acc_congr {s len k} {f g : ℕ → ZMod q} (h : AccVec.Rep q s len k f) (hfg : ∀ i < len, f i = g i) :
    AccVec.Rep q s len k g :=
  ⟨h.lo, h.mid, h.hi, fun i hi => hfg i hi ▸ h.val i hi⟩

end VecK
open VecK

variable [Fact q.Prime] {e : ℕ} [NeZero e] {β : ZMod q}

@[step] theorem kv_sub_spec (h : Zq.WF z q) (hi lo : Slice VecU) {n} {f g : ℕ → Kx e β} (hf : IsKVec n hi.val f)
    (hg : IsKVec n lo.val g) :
    nizk_vec.kv_sub z hi lo ⦃ o => o.val.length = max hi.val.length lo.val.length ∧ IsKVec n o.val fun c => f c - g c ⦄ := by
  have key : ∀ (N : Usize) (out : alloc.vec.Vec VecU), N.val = max hi.val.length lo.val.length → out.val = [] →
      nizk_vec.kv_sub_loop z hi lo N out 0#usize ⦃ o => IsMat q N.val n o.val fun i c => kco (f c - g c) i ⦄ := by
    intro N out hN ho
    unfold nizk_vec.kv_sub_loop
    apply loop.spec_decr_nat (fun (p : zq.Zq × alloc.vec.Vec VecU × Usize) => N.val - p.2.2.val)
      (fun p => p.1 = z ∧ p.2.2.val ≤ N.val ∧ IsMat q p.2.2.val n p.2.1.val fun i c => kco (f c - g c) i)
    · rintro ⟨z1, y, i⟩ ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3 ⊢
      subst h1
      unfold nizk_vec.kv_sub_loop.body
      have hq := h.gt
      have hq' := h.lt
      have hz := h.q_eq
      have hl := h3.len
      split
      · have hi' : i.val < N.val := by scalar_tac
        apply WP.spec_bind (Pₘ := fun p : zq.Zq × alloc.vec.Vec VecU =>
          p.1 = z1 ∧ IsMat q (i.val + 1) n p.2.val fun i c => kco (f c - g c) i)
        · dsimp only
          split
          · have a1 : lo.val.length ≤ i.val := by scalar_tac
            have a2 : i.val < hi.val.length := by omega
            step with idx_spec as ⟨v, hv⟩
            step with clone_spec as ⟨v1, hv1⟩
            step as ⟨o, ho⟩
            refine ho ▸ mat_push h3 ?_
            rw [hv1, hv]
            exact (hf.row _ (by omega)).congr fun c hc => by rw [kco_sub, hg.zero _ a1 c hc, sub_zero]
          · have a1 : i.val < lo.val.length := by scalar_tac
            split
            · have a2 : hi.val.length ≤ i.val := by scalar_tac
              step with idx_spec as ⟨v, hv⟩
              step as ⟨x, hx⟩
              have r1 : IsVec q n (alloc.vec.Vec.deref v).val fun c => kco (g c) i.val := by
                rw [deref_val, hv]; exact hg.row _ a1
              step with nvscale_spec h _ x r1 (by omega) as ⟨v1, hv1⟩
              step as ⟨o, ho⟩
              refine ho ▸ mat_push h3 (hv1.congr fun c hc => ?_)
              rw [kco_sub, hf.zero _ a2 c hc, hx, hz, Nat.cast_sub (by omega)]
              simp
            · have a2 : i.val < hi.val.length := by scalar_tac
              step with idx_spec as ⟨v, hv⟩
              step with idx_spec as ⟨w, hw⟩
              have r1 : IsVec q n (alloc.vec.Vec.deref v).val fun c => kco (f c) i.val := by
                rw [deref_val, hv]; exact hf.row _ a2
              have r2 : IsVec q n (alloc.vec.Vec.deref w).val fun c => kco (g c) i.val := by
                rw [deref_val, hw]; exact hg.row _ a1
              step with nvsub_spec h _ _ r1 r2 as ⟨v1, hv1⟩
              step as ⟨o, ho⟩
              exact ho ▸ mat_push h3 (hv1.congr fun c _ => (kco_sub _ _ _).symm)
        · rintro ⟨z2, o⟩ ⟨rfl, ho⟩
          step as ⟨i1, hi1⟩
          exact ⟨by omega, hi1 ▸ ho, by omega⟩
      · obtain e : i.val = N.val := by scalar_tac
        simpa [e] using h3
    · exact ⟨rfl, by simp, ho ▸ mat_nil⟩
  have fin : ∀ (N : Usize) (o : alloc.vec.Vec VecU), N.val = max hi.val.length lo.val.length →
      IsMat q N.val n o.val (fun i c => kco (f c - g c) i) →
      o.val.length = max hi.val.length lo.val.length ∧ IsKVec n o.val fun c => f c - g c := fun N o hN ho =>
    ⟨ho.len.trans hN, by rw [ho.len, hN]; exact max_le hf.le hg.le, fun i hi => ho.row i (ho.len ▸ hi),
      fun i hi c hc => by
        rw [ho.len, hN] at hi
        rw [kco_sub, hf.zero i (by omega) c hc, hg.zero i (by omega) c hc, sub_zero]⟩
  unfold nizk_vec.kv_sub
  dsimp only
  split
  · have : lo.len.val = max hi.val.length lo.val.length := by scalar_tac
    simp only [bind_tc_ok]
    exact WP.spec_mono (key lo.len _ this rfl) fun o => fin _ o this
  · have : hi.len.val = max hi.val.length lo.val.length := by scalar_tac
    simp only [bind_tc_ok]
    exact WP.spec_mono (key hi.len _ this rfl) fun o => fin _ o this

theorem kv_fold_loop_spec (h : Zq.WF z q) (he : e ≤ 8) (mr lo d : Slice VecU) (len : Usize) {r : Kx e β}
    {f g : ℕ → Kx e β} (hr : IsKMul mr.val r) (hf : IsKVec len.val lo.val f) (hg : IsKVec len.val d.val g)
    (out : alloc.vec.Vec VecU) (ho : out.val = []) :
    nizk_vec.kv_fold_loop0 z mr lo d len out 0#usize ⦃ o => IsKVec len.val o.val fun c => f c + r * g c ⦄ := by
  have hm := hr.len
  have hd := hg.le
  unfold nizk_vec.kv_fold_loop0
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec VecU × Usize) => e - p.2.val)
    (fun p => p.2.val ≤ e ∧ IsMat q p.2.val len.val p.1.val fun i c => kco (f c + r * g c) i)
  · rintro ⟨y, i⟩ ⟨h2, h3⟩
    dsimp only at h2 h3 ⊢
    unfold nizk_vec.kv_fold_loop0.body
    have hl := h3.len
    dsimp only
    split
    · have hi' : i.val < e := by scalar_tac
      have row := hr.row _ hi'
      have rl := row.len
      step with idx_spec as ⟨v, hv⟩
      subst hv
      step as ⟨s, hs, _⟩
      have hs' : IsVec q d.val.length s.val fun j => kco (r * Kx.y e β ^ j) i.val := by
        rw [hs]; exact vec_prefix row.bd row.len hd fun j hj => row.val j (by omega)
      step with lincomb_spec h _ _ _ hs' hg.mat as ⟨t, ht⟩
      have ht' : IsVec q len.val t.val fun c => kco (r * g c) i.val := ht.congr fun c hc => by
        rw [kco_mul]
        exact sum_subset (range_subset_range.2 hd) fun j _ hj => by
          rw [hg.zero j (by simpa using hj) c hc, mul_zero]
      apply WP.spec_bind (Pₘ := fun o : alloc.vec.Vec VecU =>
        IsMat q (i.val + 1) len.val o.val fun i c => kco (f c + r * g c) i)
      · split
        · have a1 : i.val < lo.val.length := by scalar_tac
          step with idx_spec as ⟨w, hw⟩
          have r1 : IsVec q len.val (alloc.vec.Vec.deref w).val fun c => kco (f c) i.val := by
            rw [deref_val, hw]; exact hf.row _ a1
          step with nvadd_spec h _ (alloc.vec.Vec.deref t) r1 (by rw [deref_val]; exact ht') as ⟨v1, hv1⟩
          step as ⟨o, ho⟩
          exact ho ▸ mat_push h3 (hv1.congr fun c _ => (kco_add _ _ _).symm)
        · have a1 : lo.val.length ≤ i.val := by scalar_tac
          step as ⟨o, ho⟩
          exact ho ▸ mat_push h3 (ht'.congr fun c hc => by rw [kco_add, hf.zero _ a1 c hc, zero_add])
      · intro o ho
        step as ⟨i1, hi1⟩
        exact ⟨by omega, hi1 ▸ ho, by omega⟩
    · have e' : i.val = e := by scalar_tac
      simp only [WP.spec_ok]
      exact (isKVec_iff (hl.trans e')).2 (e' ▸ h3)
  · exact ⟨by simp, ho ▸ mat_nil⟩

@[step] theorem kv_fold_spec (h : Zq.WF z q) (he : e ≤ 8) (mr lo d : Slice VecU) (len : Usize) {r : Kx e β} {f g : ℕ → Kx e β}
    (hr : IsKMul mr.val r) (hf : IsKVec len.val lo.val f) (hg : IsKVec len.val d.val g) :
    nizk_vec.kv_fold z mr lo d len ⦃ o => IsKVec len.val o.val fun c => f c + r * g c ⦄ := by
  unfold nizk_vec.kv_fold
  dsimp only
  split
  · split
    · have a1 : d.val.length = 0 := by scalar_tac
      have a2 : lo.val.length = 0 := by scalar_tac
      simp only [WP.spec_ok]
      refine (IsKVec.nil _).congr fun c hc => ?_
      rw [hf.comb hc, hg.comb hc, a1, a2]; simp
    · exact kv_fold_loop_spec h he mr lo d len hr hf hg _ rfl
  · exact kv_fold_loop_spec h he mr lo d len hr hf hg _ rfl

@[step] theorem kv_sum_spec (h : Zq.WF z q) (v : Slice VecU) {n} {f : ℕ → Kx e β} (hl : v.val.length = e)
    (hf : IsKVec n v.val f) : nizk_vec.kv_sum z v ⦃ o => IsK o.val (∑ c ∈ range n, f c) ⦄ := by
  unfold nizk_vec.kv_sum nizk_vec.kv_sum_loop
  dsimp only
  apply loop.spec_decr_nat (fun (p : VecU × Usize) => e - p.2.val)
    (fun p => p.2.val ≤ e ∧ IsVec q p.2.val p.1.val (kco (∑ c ∈ range n, f c)))
  · rintro ⟨y, i⟩ ⟨h2, h3⟩
    dsimp only at h2 h3 ⊢
    unfold nizk_vec.kv_sum_loop.body
    have hl' := h3.len
    dsimp only
    split
    · have hi' : i.val < e := by scalar_tac
      step with idx_spec as ⟨w, hw⟩
      have r1 : IsVec q n (alloc.vec.Vec.deref w).val fun c => kco (f c) i.val := by
        rw [deref_val, hw]; exact hf.row _ (by omega)
      step with vsum_spec h _ r1 as ⟨x, hx, hx'⟩
      step as ⟨o, ho⟩
      step as ⟨i1, hi1⟩
      exact ⟨by omega, by rw [hi1, ho]; exact vec_push h3 hx (by rw [hx', kco_sum]), by omega⟩
    · have e' : i.val = e := by scalar_tac
      simp only [WP.spec_ok]
      exact e' ▸ h3
  · exact ⟨by simp, rfl, by simp [Bd, alloc.vec.Vec.with_capacity], by simp⟩

theorem kv_unit_spec (h : Zq.WF z q) (β : ZMod q) (len c : Usize) (hc : c.val < len.val) :
    nizk_vec.kv_unit len c ⦃ o => IsKVec (e := e) (β := β) len.val o.val fun j => if j = c.val then 1 else 0 ⦄ := by
  unfold nizk_vec.kv_unit
  have hq := h.gt
  step with zeros_spec as ⟨v, hl, hv⟩
  step with vmut_spec as ⟨_, back, hb⟩
  step as ⟨o, ho⟩
  · simp [alloc.vec.Vec.with_capacity]; scalar_tac
  have ho' : o.val = [back 1#u64] := by simpa [alloc.vec.Vec.with_capacity] using ho
  have hl' : v.val.length = len.val := hl
  rw [ho']
  refine ⟨Nat.pos_of_ne_zero (NeZero.ne e), fun i hi => ?_, fun i hi j _ => ?_⟩
  · obtain rfl : i = 0 := by simpa using hi
    have : [back 1#u64][0]! = back 1#u64 := rfl
    rw [this, hb]
    refine ⟨by simp [hl'], Bd.set (fun j _ => by rw [hv]; simp; omega) _ (by simp; omega), fun j _ => ?_⟩
    rw [vw_set _ _ _ (by omega)]
    split
    · simp [kco_one]
    · simp [vw, hv, kco_zero]
  · split
    · rw [kco_one, if_neg (by simp at hi; omega)]
    · exact kco_zero _

theorem to_k_spec (h : Zq.WF z q) (he : e ≤ 8) (r : Slice U64) {a : Kx e β} (hr : IsK r.val a) :
    nizk_vec.to_k r ⦃ o => KOk q e o ∧ kv e β o = a ⦄ := by
  have hl := hr.len
  unfold nizk_vec.to_k nizk_vec.to_k_loop
  apply loop.spec_decr_nat (fun (p : KA × Usize) => e - p.2.val)
    (fun p => p.2.val ≤ e ∧ KOk q e p.1 ∧ ∀ j < p.2.val, vw q p.1.val j = kco a j)
  · rintro ⟨y, i⟩ ⟨h2, h3, h4⟩
    dsimp only at h2 h3 h4 ⊢
    unfold nizk_vec.to_k_loop.body
    dsimp only
    have l8 : y.val.length = 8 := by simp
    split
    · have hi' : i.val < e := by scalar_tac
      step with idx_spec as ⟨x, hx⟩
      step with aupd_spec as ⟨o, ho⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ⟨ho ▸ h3.bd.set _ (hx ▸ hr.bd _ (by omega)), fun j hj => ?_⟩, fun j hj => ?_, by omega⟩
      · rw [ho, vw_set _ _ _ (by omega), if_neg (by omega)]; exact h3.zero j hj
      · rw [ho, vw_set _ _ _ (by omega)]
        split
        · subst_vars; exact hr.val _ hi'
        · exact h4 j (by omega)
    · have e' : i.val = e := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨h3, kco_ext fun j hj => by rw [kco_kv _ hj, h4 j (by omega)]⟩
  · exact ⟨by simp, k0_ok h e, by simp⟩

@[step] theorem kmat_spec (h : Zq.WF z q) {x : ext.Ext} (hx : Ext.WF q x e β) (r : Slice U64) {a : Kx e β}
    (hr : IsK r.val a) : nizk_vec.kmat z x r ⦃ o => IsKMul o.val a ⦄ := by
  have he := hx.le
  have hE := hx.e_eq
  unfold nizk_vec.kmat
  step with to_k_spec h he r hr as ⟨k, hk, hk'⟩
  step with mulmat_spec h hx k hk as ⟨m, hm⟩
  unfold nizk_vec.kmat_loop
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec VecU × Usize) => e - p.2.val)
    (fun p => p.2.val ≤ e ∧ IsMat q p.2.val e p.1.val fun k i => kco (a * Kx.y e β ^ i) k)
  · rintro ⟨y, i⟩ ⟨h2, h3⟩
    dsimp only at h2 h3 ⊢
    unfold nizk_vec.kmat_loop.body
    have hl := h3.len
    split
    · have hi' : i.val < e := by scalar_tac
      step with aidx_spec as ⟨w, hw⟩
      step as ⟨s, hs, _⟩
      step with kto_vec_spec as ⟨v, hv⟩
      step as ⟨o, ho⟩
      step as ⟨i1, hi1⟩
      obtain ⟨b1, b2⟩ := hm ⟨_, hi'⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hi1, ho]
      refine mat_push h3 ?_
      rw [hv, hs, hw]
      simp only [hE, Array.val_to_slice]
      refine vec_prefix (n := 8) b1.bd (by simp) he fun j hj => ?_
      have := b2 (Kx.y e β ^ j)
      rw [hk', ← kco_fin] at this
      simp only [← kco_fin, kco_pow hj] at this
      rw [this, Finset.sum_eq_single ⟨j, hj⟩ (fun b _ hb => by rw [if_neg (fun c => hb (Fin.ext c)), mul_zero]) (by simp)]
      simp
    · have e' : i.val = e := by scalar_tac
      simp only [WP.spec_ok]
      exact e' ▸ h3
  · exact ⟨by simp, mat_nil⟩

@[step] theorem nkinv_spec [Fact (Irreducible (Polynomial.X ^ e - Polynomial.C β))] (h : Zq.WF z q) {x : ext.Ext}
    (hx : Ext.WF q x e β) (r : Slice U64) {a : Kx e β} (hr : IsK r.val a) :
    nizk_vec.kinv z x r ⦃ o => IsK o.val a⁻¹ ⦄ := by
  have he := hx.le
  have hE := hx.e_eq
  unfold nizk_vec.kinv
  step with to_k_spec h he r hr as ⟨k, hk, hk'⟩
  step with kinv_spec h hx k hk as ⟨m, hm, hm'⟩
  step as ⟨s, hs, _⟩
  step with kto_vec_spec as ⟨v, hv⟩
  rw [hv, hs]
  simp only [hE, Array.val_to_slice]
  exact vec_prefix (n := 8) hm.bd (by simp) he fun j hj => by rw [← kco_kv (β := β) _ hj, hm', hk']

end Sylvanite.Impl
