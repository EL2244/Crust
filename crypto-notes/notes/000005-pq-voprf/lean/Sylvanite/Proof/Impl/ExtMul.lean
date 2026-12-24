import Sylvanite.Proof.Impl.Ext
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl
variable {z : zq.Zq} {q : ℕ}

/-- Coefficient `k` of `b * Y^i` is `spreadF e β b (e + k - i)`. -/
def spreadF {F : Type} [Mul F] (e : ℕ) (β : F) (b : ℕ → F) (j : ℕ) : F := if j < e then β * b j else b (j - e)

theorem spread_pow {F : Type} [Field F] (e : ℕ) (β : F) (b : ℕ → F) (i : ℕ) (hi : i < e) :
    Kx.y e β ^ i * ∑ k ∈ Finset.range e, b k • Kx.y e β ^ k =
      ∑ k ∈ Finset.range e, spreadF e β b (e + k - i) • Kx.y e β ^ k := by
  induction i with
  | zero => simp [spreadF]
  | succ i ih =>
    have hy := Kx.y_pow e β
    generalize Kx.y e β = y at *
    rw [pow_succ', mul_assoc, ih (by omega), Finset.mul_sum]
    obtain ⟨n, hn⟩ : ∃ n, e = n + 1 := ⟨e - 1, by omega⟩
    rw [show Finset.range e = Finset.range (n + 1) by rw [hn], Finset.sum_range_succ, Finset.sum_range_succ']
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_smul_comm, ← pow_succ', show e + (k + 1) - (i + 1) = e + k - i by omega]
    · rw [mul_smul_comm, ← pow_succ', ← hn, hy, spreadF, spreadF, if_neg (by omega), if_pos (by omega),
        show e + n - i - e = e + 0 - (i + 1) by omega, Algebra.algebraMap_eq_smul_one, smul_smul,
        mul_comm, pow_zero]

theorem spread_mul {F : Type} [Field F] (e : ℕ) (β : F) (a b : ℕ → F) :
    (∑ i ∈ Finset.range e, a i • Kx.y e β ^ i) * ∑ k ∈ Finset.range e, b k • Kx.y e β ^ k =
      ∑ k ∈ Finset.range e, (∑ i ∈ Finset.range e, a i * spreadF e β b (e + k - i)) • Kx.y e β ^ k := by
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [smul_mul_assoc, spread_pow e β b i (Finset.mem_range.1 hi), Finset.smul_sum]
  simp only [mul_smul]

variable {x : ext.Ext} {e : ℕ} {β : ZMod q}

@[step]
theorem Ext.new_spec (h : Zq.WF z q) (e : Usize) (β : U64) (h1 : 1 ≤ e.val) (h2 : e.val ≤ 8)
    (hβ : β.val < q) : ext.Ext.new z e β ⦃ x => Ext.WF q x e.val β.val ⦄ := by
  unfold ext.Ext.new
  have := h.lt
  step with tw_spec h as ⟨t, ht⟩
  exact ⟨rfl, h1, h2, ht⟩

theorem spread_spec (h : Zq.WF z q) (hx : Ext.WF q x e β) (b : KA) (hb : KOk q e b) :
    x.spread z b ⦃ t => Bd q t.val ∧ ∀ j < 2 * e, vw q t.val j = spreadF e β (vw q b.val) j ⦄ := by
  unfold ext.Ext.spread ext.Ext.spread_loop
  have := h.lt; have := h.gt; have := hx.e_eq; have := hx.le
  apply loop.spec_decr_nat (fun (p : Array U64 16#usize × Usize) => e - p.2.val)
    (fun p => Bd q p.1.val ∧ ∀ j < p.2.val, vw q p.1.val j = β * vw q b.val j ∧
      vw q p.1.val (e + j) = vw q b.val j)
  · rintro ⟨y, i⟩ ⟨h2, h3⟩
    dsimp only at h2 h3 ⊢
    unfold ext.Ext.spread_loop.body
    split
    · have hi : i.val < e := by scalar_tac
      step with aidx_spec as ⟨u, hu⟩
      have bu : u.val < q := hu ▸ hb.bd _ (by scalar_tac)
      step with mul_tw_spec h hx.tb as ⟨t, ht, ht'⟩
      step with aupd_spec as ⟨s, hs⟩
      step as ⟨k, hk⟩
      step with aupd_spec as ⟨s', hs'⟩
      step as ⟨i1, hi1⟩
      refine ⟨by rw [hs', hs]; exact (h2.set _ ht).set _ bu, fun j hj => ?_, by omega⟩
      rw [hs', vw_set _ _ _ (by scalar_tac), vw_set _ _ _ (by scalar_tac), hs, vw_set _ _ _ (by scalar_tac),
        vw_set _ _ _ (by scalar_tac), ht', hu]
      by_cases c : j = i.val
      · rw [if_neg (by omega), if_pos c, if_pos (by omega), c]; exact ⟨rfl, rfl⟩
      · rw [if_neg (by omega), if_neg c, if_neg (by omega), if_neg (by omega)]; exact h3 j (by omega)
    · simp only [WP.spec_ok]
      have : e ≤ i.val := by scalar_tac
      refine ⟨h2, fun j hj => ?_⟩
      unfold spreadF
      split_ifs with c
      · exact (h3 j (by omega)).1
      · rw [← (h3 (j - e) (by omega)).2]; congr 1; omega
  · exact ⟨fun i hi => by rw [rep_get _ _ (by scalar_tac)]; simp; omega, by simp⟩

theorem column_spec (h : Zq.WF z q) (hx : Ext.WF q x e β) (a : KA) (t : Array U64 16#usize) (k : Usize)
    (ha : KOk q e a) (ht : Bd q t.val) (hk : k.val < e) :
    x.column z a t k ⦃ r => r.val < q ∧
      (r.val : ZMod q) = ∑ i ∈ Finset.range e, vw q a.val i * vw q t.val (e + k.val - i) ⦄ := by
  unfold ext.Ext.column
  have := hx.e_eq; have := hx.le
  have : x.column_loop z a t k zq.ACC0 0#usize ⦃ s =>
      Acc.Rep q s (2 * e) (∑ i ∈ Finset.range e, vw q a.val i * vw q t.val (e + k.val - i)) ⦄ := by
    unfold ext.Ext.column_loop
    apply loop.spec_decr_nat (fun (p : zq.Acc × Usize) => e - p.2.val)
      (fun p => p.2.val ≤ e ∧
        Acc.Rep q p.1 (2 * p.2.val) (∑ i ∈ Finset.range p.2.val, vw q a.val i * vw q t.val (e + k.val - i)))
    · rintro ⟨s, i⟩ ⟨h1, h2⟩
      dsimp only at h1 h2 ⊢
      unfold ext.Ext.column_loop.body
      split
      · have hi : i.val < e := by scalar_tac
        step with aidx_spec as ⟨u, hu⟩
        step as ⟨m, hm⟩
        step as ⟨n, hn, _⟩
        step with aidx_spec as ⟨v, hv⟩
        have bu : u.val < q := hu ▸ ha.bd _ (by scalar_tac)
        have bv : v.val < q := hv ▸ ht _ (by scalar_tac)
        step with mac_spec h h2 as ⟨r, hr⟩
        step as ⟨i1, hi1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hi1, Finset.sum_range_succ, show e + k.val - i.val = n.val by omega]
        rw [hu, hv] at hr; exact hr
      · simp only [WP.spec_ok]
        rwa [show i.val = e by scalar_tac] at h2
    · exact ⟨by simp, by simpa using acc0_rep q⟩
  step with this as ⟨s, hs⟩
  step with fin_spec h hs as ⟨r, h1, h2⟩
  exact ⟨h1, h2⟩

theorem matrow_spec (h : Zq.WF z q) (hx : Ext.WF q x e β) (t : Array U64 16#usize) (k : Usize)
    (ht : Bd q t.val) (hk : k.val < e) :
    x.matrow t k ⦃ r => KOk q e r ∧ ∀ i < e, vw q r.val i = vw q t.val (e + k.val - i) ⦄ := by
  unfold ext.Ext.matrow ext.Ext.matrow_loop
  have := hx.e_eq; have := hx.le
  apply loop.spec_decr_nat (fun (p : KA × Usize) => e - p.2.val)
    (fun p => KOk q e p.1 ∧ ∀ j < p.2.val, vw q p.1.val j = vw q t.val (e + k.val - j))
  · rintro ⟨y, i⟩ ⟨h2, h3⟩
    dsimp only at h2 h3 ⊢
    unfold ext.Ext.matrow_loop.body
    split
    · have hi : i.val < e := by scalar_tac
      step as ⟨m, hm⟩
      step as ⟨n, hn, _⟩
      step with aidx_spec as ⟨v, hv⟩
      have bv : v.val < q := hv ▸ ht _ (by scalar_tac)
      step with aupd_spec as ⟨s, hs⟩
      step as ⟨i1, hi1⟩
      refine ⟨⟨hs ▸ h2.bd.set _ bv, fun j hj => ?_⟩, fun j hj => ?_, by omega⟩
      · rw [hs, vw_set _ _ _ (by scalar_tac), if_neg (by omega), h2.zero j hj]
      · rw [hs, vw_set _ _ _ (by scalar_tac), hv]
        split_ifs with c
        · rw [c, show e + k.val - i.val = n.val by omega]; rfl
        · exact h3 j (by omega)
    · simp only [WP.spec_ok]
      exact ⟨h2, fun j hj => h3 j (by scalar_tac)⟩
  · exact ⟨k0_ok h e, by simp⟩

variable [Fact q.Prime]

@[step]
theorem kmul_spec (h : Zq.WF z q) (hx : Ext.WF q x e β) (a b : KA) (ha : KOk q e a) (hb : KOk q e b) :
    x.kmul z a b ⦃ r => KOk q e r ∧ kv e β r = kv e β a * kv e β b ⦄ := by
  unfold ext.Ext.kmul
  have := hx.e_eq; have := hx.le
  step with spread_spec h hx as ⟨t, t1, t2⟩
  unfold ext.Ext.kmul_loop
  apply loop.spec_decr_nat (fun (p : KA × Usize) => e - p.2.val)
    (fun p => KOk q e p.1 ∧ ∀ j < p.2.val,
      vw q p.1.val j = ∑ i ∈ Finset.range e, vw q a.val i * vw q t.val (e + j - i))
  · rintro ⟨y, i⟩ ⟨h2, h3⟩
    dsimp only at h2 h3 ⊢
    unfold ext.Ext.kmul_loop.body
    split
    · have hi : i.val < e := by scalar_tac
      step with column_spec h hx as ⟨v, v1, v2⟩
      step with aupd_spec as ⟨s, hs⟩
      step as ⟨i1, hi1⟩
      refine ⟨⟨hs ▸ h2.bd.set _ v1, fun j hj => ?_⟩, fun j hj => ?_, by omega⟩
      · rw [hs, vw_set _ _ _ (by scalar_tac), if_neg (by omega), h2.zero j hj]
      · rw [hs, vw_set _ _ _ (by scalar_tac), v2]
        split_ifs with c
        · rw [c]
        · exact h3 j (by omega)
    · simp only [WP.spec_ok]
      refine ⟨h2, ?_⟩
      unfold kv
      rw [spread_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk := Finset.mem_range.1 hk
      rw [h3 k (by scalar_tac)]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [t2 _ (by omega)]
  · exact ⟨k0_ok h e, by simp⟩

/-- Row `k` of the matrix gives coordinate `k` of `r * a` from the coordinates of `a`. -/
@[step]
theorem mulmat_spec [NeZero e] (h : Zq.WF z q) (hx : Ext.WF q x e β) (r : KA) (hr : KOk q e r) :
    x.mulmat z r ⦃ m => ∀ k : Fin e, KOk q e m.val[k.val]! ∧ ∀ a : Kx e β,
      (Kx.basis e β).repr (kv e β r * a) k =
        ∑ i : Fin e, vw q m.val[k.val]!.val i * (Kx.basis e β).repr a i ⦄ := by
  unfold ext.Ext.mulmat
  have := hx.e_eq; have := hx.le
  step with spread_spec h hx as ⟨t, t1, t2⟩
  unfold ext.Ext.mulmat_loop
  apply loop.spec_decr_nat (fun (p : Array KA 8#usize × Usize) => e - p.2.val)
    (fun p => ∀ j < p.2.val, KOk q e p.1.val[j]! ∧ ∀ i < e, vw q p.1.val[j]!.val i = vw q t.val (e + j - i))
  · rintro ⟨y, i⟩ h3
    dsimp only at h3 ⊢
    unfold ext.Ext.mulmat_loop.body
    split
    · have hi : i.val < e := by scalar_tac
      step with matrow_spec h hx as ⟨v, v1, v2⟩
      step with aupd_spec as ⟨s, hs⟩
      step as ⟨i1, hi1⟩
      refine ⟨fun j hj => ?_, by omega⟩
      rw [hs]
      by_cases c : j = i.val
      · rw [c, show (y.val.set i.val v)[i.val]! = v by simp_lists]; exact ⟨v1, v2⟩
      · rw [show (y.val.set i.val v)[j]! = y.val[j]! by simp_lists]; exact h3 j (by omega)
    · simp only [WP.spec_ok]
      intro k
      have hk := k.2
      obtain ⟨m1, m2⟩ := h3 k (by scalar_tac)
      refine ⟨m1, fun a => ?_⟩
      conv_lhs => rw [← (Kx.basis e β).sum_repr a, Finset.mul_sum, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := j.2
      rw [mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm, Kx.basis_apply, mul_comm (kv _ _ _),
        kv, spread_pow e β _ j hj, Finset.sum_range, m2 j hj, t2 _ (by omega)]
      simp only [← Kx.basis_apply, Module.Basis.repr_sum_self]
  · simp

@[step]
theorem kpow_spec (h : Zq.WF z q) (hx : Ext.WF q x e β) (a : KA) (n : U64) (ha : KOk q e a) :
    x.kpow z a n ⦃ r => KOk q e r ∧ kv e β r = kv e β a ^ n.val ⦄ := by
  unfold ext.Ext.kpow ext.Ext.kpow_loop
  apply loop.spec_decr_nat (fun (p : KA × KA × U64) => p.2.2.val)
    (fun p => KOk q e p.1 ∧ KOk q e p.2.1 ∧ kv e β p.1 * kv e β p.2.1 ^ p.2.2.val = kv e β a ^ n.val)
  · rintro ⟨r, y, k⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold ext.Ext.kpow_loop.body
    split
    · have hk : 0 < k.val := by scalar_tac
      step with and_spec' 1 as ⟨i, hi⟩
      have : (if i = 1#u64 then x.kmul z r y else Result.ok r) ⦃ r1 => KOk q e r1 ∧
          kv e β r1 = kv e β r * kv e β y ^ (k.val % 2) ⦄ := by
        split
        · step with kmul_spec h hx as ⟨r1, a1, a2⟩
          exact ⟨a1, by rw [a2, show k.val % 2 = 1 by scalar_tac, pow_one]⟩
        · simp only [WP.spec_ok]
          exact ⟨h1, by rw [show k.val % 2 = 0 by scalar_tac, pow_zero, mul_one]⟩
      step with this as ⟨r1, a1, a2⟩
      step with kmul_spec h hx as ⟨x1, b1, b2⟩
      step with shr_spec 1 as ⟨k1, hk1⟩
      refine ⟨a1, b1, ?_, by omega⟩
      rw [a2, b2, ← h3, ← sq, ← pow_mul, mul_assoc, ← pow_add]
      congr 2; omega
    · simp only [WP.spec_ok]
      rw [show k.val = 0 by scalar_tac, pow_zero, mul_one] at h3
      exact ⟨h1, h3⟩
  · exact ⟨k1_ok h hx.pos, ha, by simp [kv_k1 hx.pos]⟩

theorem kinv_pow (h : Zq.WF z q) (hx : Ext.WF q x e β) (a : KA) (ha : KOk q e a) :
    x.kinv z a ⦃ r => KOk q e r ∧ kv e β r = kv e β a ^ (q ^ e - 2) ⦄ := by
  unfold ext.Ext.kinv
  have := h.gt; have hq := h.q_eq; have := hx.e_eq; have := hx.le; have := hx.pos
  step as ⟨i, hi, _⟩
  step with kpow_spec h hx as ⟨u, u1, u2⟩
  have : x.kinv_loop z.q z.bits z.small z.c z.qi z.mu z.t24 z.t32 z.t58 z.t64 u ext.K1 1#usize
      ⦃ e' t s => e' = x.e ∧ t = x.tb ∧ KOk q e s ∧ kv e β s = kv e β a ^ (q ^ e - q) ⦄ := by
    unfold ext.Ext.kinv_loop
    apply loop.spec_decr_nat (fun (p : KA × Usize) => e - p.2.val)
      (fun p => 1 ≤ p.2.val ∧ p.2.val ≤ e ∧ KOk q e p.1 ∧ kv e β p.1 = kv e β a ^ (q ^ p.2.val - q))
    · rintro ⟨s, j⟩ ⟨h0, h1, h2, h3⟩
      dsimp only at h0 h1 h2 h3 ⊢
      unfold ext.Ext.kinv_loop.body
      split
      · have hj : j.val < e := by scalar_tac
        step with kmul_spec h hx as ⟨v, v1, v2⟩
        step with kpow_spec h hx as ⟨w, w1, w2⟩
        step as ⟨j1, hj1⟩
        refine ⟨by omega, by omega, w1, ?_, by omega⟩
        rw [w2, v2, h3, u2, ← pow_add, ← pow_mul, hj1, pow_succ, hq]
        have : q ≤ q ^ j.val := Nat.le_self_pow (by omega) q
        rw [show q ^ j.val - q + i.val = q ^ j.val - 1 by omega, Nat.sub_one_mul]
      · simp only [WP.spec_ok]
        exact ⟨rfl, rfl, h2, by rwa [show j.val = e by scalar_tac] at h3⟩
    · exact ⟨by simp, by simpa using hx.pos, k1_ok h hx.pos, by simp [kv_k1 hx.pos]⟩
  step with this as ⟨e', t, s, s1, s2, s3, s4⟩
  subst s1 s2
  step as ⟨j, hj, _⟩
  step with kpow_spec h hx as ⟨v, v1, v2⟩
  step with kmul_spec h hx as ⟨r, r1, r2⟩
  refine ⟨r1, ?_⟩
  have : q ≤ q ^ e := Nat.le_self_pow (by omega) q
  rw [r2, s4, v2, ← pow_add]; congr 1; omega

theorem card_Kx [NeZero e] : Nat.card (Kx e β) = q ^ e := by
  rw [Nat.card_congr (Kx.basis e β).equivFun.toEquiv]; simp

/-- When `Y^e - β` is irreducible, kinv is the field inverse (and maps 0 to 0). -/
@[step]
theorem kinv_spec [Fact (Irreducible (Polynomial.X ^ e - Polynomial.C β))] (h : Zq.WF z q)
    (hx : Ext.WF q x e β) (a : KA) (ha : KOk q e a) :
    x.kinv z a ⦃ r => KOk q e r ∧ kv e β r = (kv e β a)⁻¹ ⦄ := by
  apply WP.spec_mono (kinv_pow h hx a ha)
  rintro r ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  have := h.gt; have := hx.pos
  have : NeZero e := ⟨by omega⟩
  have : q ≤ q ^ e := Nat.le_self_pow (by omega) q
  have : Finite (Kx e β) := Finite.of_equiv _ (Kx.basis e β).equivFun.toEquiv.symm
  have := Fintype.ofFinite (Kx e β)
  rw [h2]
  by_cases h0 : kv e β a = 0
  · rw [h0, inv_zero, zero_pow (by omega)]
  · apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, show q ^ e - 2 + 1 = q ^ e - 1 by omega, ← card_Kx (β := β), Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one _ h0

end Sylvanite.Impl
