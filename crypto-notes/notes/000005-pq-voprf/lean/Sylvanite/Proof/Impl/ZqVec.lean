import Sylvanite.Proof.Impl.ZqNew
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl
variable {z : zq.Zq} {q : ℕ}

theorem idx_spec {α : Type} [Inhabited α] (s : Slice α) (i : Usize) (h : i.val < s.length) :
    s.index_usize i ⦃ x => x = s.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos]

theorem upd_spec {α : Type} (s : Slice α) (i : Usize) (x : α) (h : i.val < s.length) :
    s.update i x ⦃ r => r.val = s.val.set i.val x ⦄ := by
  step as ⟨r, hr⟩
  simp [hr]

theorem vidx_spec {α : Type} [Inhabited α] (s : alloc.vec.Vec α) (i : Usize) (h : i.val < s.length) :
    s.index_usize i ⦃ x => x = s.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos]

theorem vmut_spec {α : Type} (s : alloc.vec.Vec α) (i : Usize) (h : i.val < s.length) :
    s.index_mut_usize i
      ⦃ _ back => ∀ x, (back x).val = s.val.set i.val x ⦄ := by
  step as ⟨x, b, _, hb⟩
  simp [hb]

theorem prefix_spec {α : Type} [Inhabited α] (s : Slice α) (n : Usize) (h : n.val ≤ s.length) :
    core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := n } s
      ⦃ r => r.length = n.val ∧ ∀ i < n.val, r.val[i]! = s.val[i]! ⦄ := by
  step as ⟨r, h1, h2⟩
  exact ⟨h2, fun i hi => by rw [h1]; simp_lists⟩

theorem zeros_spec (n : Usize) :
    alloc.vec.from_elem core.clone.CloneU64 0#u64 n ⦃ r => r.length = n.val ∧ ∀ i : ℕ, r.val[i]! = 0#u64 ⦄ := by
  step as ⟨r, h1, h2⟩
  refine ⟨h2, fun i => ?_⟩
  rw [h1, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl

@[step]
theorem vadd_spec (h : Zq.WF z q) (a b : Slice U64) (hl : a.length ≤ b.length) (ha : Bd q a.val)
    (hb : Bd q b.val) :
    z.vadd a b ⦃ r => r.length = a.length ∧ Bd q r.val ∧
      ∀ i < a.length, vw q r.val i = vw q a.val i + vw q b.val i ⦄ := by
  unfold zq.Zq.vadd
  step with prefix_spec as ⟨c, lc, hc⟩
  unfold zq.Zq.vadd_loop
  apply loop.spec_decr_nat (fun (p : Slice U64 × Usize) => a.length - p.2.val)
    (fun p => p.1.length = a.length ∧ Bd q p.1.val ∧ ∀ j < a.length,
      vw q p.1.val j = if j < p.2.val then vw q a.val j + vw q b.val j else vw q a.val j)
  · rintro ⟨x, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold zq.Zq.vadd_loop.body
    split
    · have hi : i.val < a.length := by scalar_tac
      step with idx_spec as ⟨u, hu⟩
      step with idx_spec as ⟨v, hv⟩
      rw [hc _ hi] at hv
      have bu : u.val < q := hu ▸ h2 _ (by scalar_tac)
      have bv : v.val < q := hv ▸ hb _ (by scalar_tac)
      step with add_spec h as ⟨t, ht, ht'⟩
      step with upd_spec as ⟨y, hy⟩
      step as ⟨i1, hi1⟩
      refine ⟨by simp [Slice.length, hy, h1], hy ▸ h2.set _ ht, fun j hj => ?_, by omega⟩
      have := h3 _ hi
      rw [hy, vw_set _ _ _ (by scalar_tac), ht', hu, hv, h3 j hj, hi1]
      unfold vw at *
      split_ifs at * <;> first | omega | rfl | simp_all
    · simp only [WP.spec_ok]
      exact ⟨h1, h2, fun j hj => by rw [h3 j hj, if_pos (by scalar_tac)]⟩
  · exact ⟨rfl, ha, by simp⟩

@[step]
theorem vsub_spec (h : Zq.WF z q) (a b : Slice U64) (hl : a.length ≤ b.length) (ha : Bd q a.val)
    (hb : Bd q b.val) :
    z.vsub a b ⦃ r => r.length = a.length ∧ Bd q r.val ∧
      ∀ i < a.length, vw q r.val i = vw q a.val i - vw q b.val i ⦄ := by
  unfold zq.Zq.vsub
  step with prefix_spec as ⟨c, lc, hc⟩
  unfold zq.Zq.vsub_loop
  apply loop.spec_decr_nat (fun (p : Slice U64 × Usize) => a.length - p.2.val)
    (fun p => p.1.length = a.length ∧ Bd q p.1.val ∧ ∀ j < a.length,
      vw q p.1.val j = if j < p.2.val then vw q a.val j - vw q b.val j else vw q a.val j)
  · rintro ⟨x, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold zq.Zq.vsub_loop.body
    split
    · have hi : i.val < a.length := by scalar_tac
      step with idx_spec as ⟨u, hu⟩
      step with idx_spec as ⟨v, hv⟩
      rw [hc _ hi] at hv
      have bu : u.val < q := hu ▸ h2 _ (by scalar_tac)
      have bv : v.val < q := hv ▸ hb _ (by scalar_tac)
      step with sub_spec h as ⟨t, ht, ht'⟩
      step with upd_spec as ⟨y, hy⟩
      step as ⟨i1, hi1⟩
      refine ⟨by simp [Slice.length, hy, h1], hy ▸ h2.set _ ht, fun j hj => ?_, by omega⟩
      have := h3 _ hi
      rw [hy, vw_set _ _ _ (by scalar_tac), ht', hu, hv, h3 j hj, hi1]
      unfold vw at *
      split_ifs at * <;> first | omega | rfl | simp_all
    · simp only [WP.spec_ok]
      exact ⟨h1, h2, fun j hj => by rw [h3 j hj, if_pos (by scalar_tac)]⟩
  · exact ⟨rfl, ha, by simp⟩

@[step]
theorem vscale_spec (h : Zq.WF z q) (a : Slice U64) (x : U64) (ha : Bd (2 ^ 53) a.val)
    (hx : x.val < 2 ^ 53) :
    z.vscale a x ⦃ r => r.length = a.length ∧ Bd q r.val ∧
      ∀ i < a.length, vw q r.val i = x.val * vw q a.val i ⦄ := by
  unfold zq.Zq.vscale
  step with tw_spec h as ⟨w, hw⟩
  unfold zq.Zq.vscale_loop
  apply loop.spec_decr_nat (fun (p : Slice U64 × Usize) => a.length - p.2.val)
    (fun p => p.1.length = a.length ∧ ∀ j < a.length,
      if j < p.2.val then p.1.val[j]!.val < q ∧ vw q p.1.val j = x.val * vw q a.val j
      else p.1.val[j]! = a.val[j]!)
  · rintro ⟨y, i⟩ ⟨h1, h3⟩
    dsimp only at h1 h3 ⊢
    unfold zq.Zq.vscale_loop.body
    dsimp only
    split
    · have hi : i.val < a.length := by scalar_tac
      step with idx_spec as ⟨u, hu⟩
      have e := h3 _ hi
      rw [if_neg (by omega), ← hu] at e
      have bu : u.val < 2 ^ 53 := e ▸ ha _ hi
      step with mul_tw_spec h hw as ⟨t, ht, ht'⟩
      step with upd_spec as ⟨s, hs⟩
      step as ⟨i1, hi1⟩
      refine ⟨by simp [Slice.length, hs, h1], fun j hj => ?_, by omega⟩
      have := h3 _ hj
      rw [hs, vw_set _ _ _ (by scalar_tac), get_set _ _ (by scalar_tac), ht', e, hi1]
      unfold vw at *
      split_ifs at * <;> first | omega | assumption | simp_all
    · simp only [WP.spec_ok]
      refine ⟨h1, fun j hj => ?_, fun j hj => ?_⟩
      · have := h3 j (h1 ▸ hj); rw [if_pos (by scalar_tac)] at this; exact this.1
      · have := h3 j hj; rw [if_pos (by scalar_tac)] at this; exact this.2
  · exact ⟨rfl, by simp⟩

@[step]
theorem vfrom_i64_spec (h : Zq.WF z q) (a : Slice I64) :
    z.vfrom_i64 a ⦃ r => r.length = a.length ∧ Bd q r.val ∧
      ∀ i < a.length, vw q r.val i = (a.val[i]!.val : ZMod q) ⦄ := by
  unfold zq.Zq.vfrom_i64
  have := h.gt
  step with zeros_spec as ⟨r0, l0, h0⟩
  unfold zq.Zq.vfrom_i64_loop
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec U64 × Usize) => a.length - p.2.val)
    (fun p => p.1.length = a.length ∧ Bd q p.1.val ∧ ∀ j < p.2.val, vw q p.1.val j = (a.val[j]!.val : ZMod q))
  · rintro ⟨y, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold zq.Zq.vfrom_i64_loop.body
    split
    · have hi : i.val < a.length := by scalar_tac
      step with idx_spec as ⟨u, hu⟩
      step with from_i64_spec h as ⟨t, ht, ht'⟩
      step with vmut_spec as ⟨_, back, hb⟩
      step as ⟨i1, hi1⟩
      refine ⟨by simp [alloc.vec.Vec.length, hb, h1], hb t ▸ h2.set _ ht, fun j hj => ?_, by omega⟩
      rw [hb, vw_set _ _ _ (by scalar_tac), ht', hu]
      split_ifs with e
      · rw [e]
      · exact h3 j (by omega)
    · simp only [WP.spec_ok]
      exact ⟨h1, h2, fun j hj => h3 j (by scalar_tac)⟩
  · exact ⟨l0, fun j _ => by rw [h0]; simp; omega, by simp⟩

@[step]
theorem vcentre_spec (h : Zq.WF z q) (a : Slice U64) (ha : Bd q a.val) :
    z.vcentre a ⦃ r => r.length = a.length ∧
      ∀ i < a.length, r.val[i]!.val = (vw q a.val i).valMinAbs ⦄ := by
  unfold zq.Zq.vcentre
  step as ⟨r0, _, l0⟩
  unfold zq.Zq.vcentre_loop
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec I64 × Usize) => a.length - p.2.val)
    (fun p => p.1.length = a.length ∧ ∀ j < p.2.val, p.1.val[j]!.val = (vw q a.val j).valMinAbs)
  · rintro ⟨y, i⟩ ⟨h1, h3⟩
    dsimp only at h1 h3 ⊢
    unfold zq.Zq.vcentre_loop.body
    split
    · have hi : i.val < a.length := by scalar_tac
      step with idx_spec as ⟨u, hu⟩
      have bu : u.val < q := hu ▸ ha _ hi
      step with centre_spec h as ⟨t, ht⟩
      step with vmut_spec as ⟨_, back, hb⟩
      step as ⟨i1, hi1⟩
      refine ⟨by simp [alloc.vec.Vec.length, hb, h1], fun j hj => ?_, by omega⟩
      rw [hb]
      by_cases e : j = i.val
      · rw [e, show (y.val.set i.val t)[i.val]! = t by simp_lists, ht, hu]; rfl
      · rw [show (y.val.set i.val t)[j]! = y.val[j]! by simp_lists]; exact h3 j (by omega)
    · simp only [WP.spec_ok]
      exact ⟨h1, fun j hj => h3 j (by scalar_tac)⟩
  · exact ⟨l0, by simp⟩

@[step]
theorem powers_spec (h : Zq.WF z q) (x : U64) (n : Usize) (hx : x.val < 2 ^ 53) :
    z.powers x n ⦃ r => r.length = n.val ∧ Bd q r.val ∧ ∀ i < n.val, vw q r.val i = (x.val : ZMod q) ^ i ⦄ := by
  unfold zq.Zq.powers
  have := h.gt; have := h.lt
  step with tw_spec h as ⟨w, hw⟩
  step with zeros_spec as ⟨r0, l0, h0⟩
  unfold zq.Zq.powers_loop
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec U64 × U64 × Usize) => n.val - p.2.2.val)
    (fun p => p.1.length = n.val ∧ Bd q p.1.val ∧ p.2.1.val < q ∧
      (p.2.1.val : ZMod q) = (x.val : ZMod q) ^ p.2.2.val ∧
      ∀ j < p.2.2.val, vw q p.1.val j = (x.val : ZMod q) ^ j)
  · rintro ⟨y, p, i⟩ ⟨h1, h2, h4, h5, h3⟩
    dsimp only at h1 h2 h3 h4 h5 ⊢
    unfold zq.Zq.powers_loop.body
    split
    · have hi : i.val < n.val := by scalar_tac
      step with vmut_spec as ⟨_, back, hb⟩
      step with mul_tw_spec h hw as ⟨t, ht, ht'⟩
      step as ⟨i1, hi1⟩
      refine ⟨by simp [alloc.vec.Vec.length, hb, h1], hb p ▸ h2.set _ h4, ht,
        by rw [ht', h5, hi1, pow_succ'], fun j hj => ?_, by omega⟩
      rw [hb, vw_set _ _ _ (by scalar_tac), h5]
      split_ifs with e
      · rw [e]
      · exact h3 j (by omega)
    · simp only [WP.spec_ok]
      exact ⟨h1, h2, fun j hj => h3 j (by scalar_tac)⟩
  · exact ⟨l0, fun j _ => by rw [h0]; simp; omega, by simp; omega, by simp, by simp⟩

theorem eval_poly (q : ℕ) (l : List U64) (x : ZMod q) :
    (poly q l).eval x = ∑ i ∈ Finset.range l.length, vw q l i * x ^ i := by
  simp [poly, Polynomial.eval_finsetSum]

@[step]
theorem dot_spec (h : Zq.WF z q) (a b : Slice U64) (hl : a.length ≤ b.length) (hn : a.length ≤ 2 ^ 15)
    (ha : Bd q a.val) (hb : Bd q b.val) :
    z.dot a b ⦃ r => r.val < q ∧
      (r.val : ZMod q) = ∑ i ∈ Finset.range a.length, vw q a.val i * vw q b.val i ⦄ := by
  unfold zq.Zq.dot
  step with prefix_spec as ⟨c, lc, hc⟩
  have : zq.Zq.dot_loop z a a.len c zq.ACC0 0#usize ⦃ s =>
      Acc.Rep q s (2 * a.length) (∑ i ∈ Finset.range a.length, vw q a.val i * vw q b.val i) ⦄ := by
    unfold zq.Zq.dot_loop
    apply loop.spec_decr_nat (fun (p : zq.Acc × Usize) => a.length - p.2.val)
      (fun p => p.2.val ≤ a.length ∧
        Acc.Rep q p.1 (2 * p.2.val) (∑ i ∈ Finset.range p.2.val, vw q a.val i * vw q b.val i))
    · rintro ⟨s, i⟩ ⟨h1, h2⟩
      dsimp only at h1 h2 ⊢
      unfold zq.Zq.dot_loop.body
      split
      · have hi : i.val < a.length := by scalar_tac
        step with idx_spec as ⟨u, hu⟩
        step with idx_spec as ⟨v, hv⟩
        rw [hc _ hi] at hv
        have bu : u.val < q := hu ▸ ha _ hi
        have bv : v.val < q := hv ▸ hb _ (by scalar_tac)
        step with mac_spec h h2 as ⟨t, ht⟩
        step as ⟨i1, hi1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hi1, Finset.sum_range_succ]
        rw [hu, hv] at ht; exact ht
      · simp only [WP.spec_ok]
        rwa [show i.val = a.length by scalar_tac] at h2
    · exact ⟨by simp, by simpa using acc0_rep q⟩
  step with this as ⟨s, hs⟩
  step with fin_spec h hs as ⟨r, h1, h2⟩
  exact ⟨h1, h2⟩

end Sylvanite.Impl
