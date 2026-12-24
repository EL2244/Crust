import Sylvanite.Proof.Impl.ReduceExtDefs
import Sylvanite.Proof.Impl.NizkBAux
/-! The Lagrange basis of the extractor. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce Finset Polynomial

namespace Sylvanite.Impl
variable {q : ℕ} [Fact q.Prime] {z : zq.Zq}

theorem nodal_coeff_zero {F : Type} [Field F] (s : Finset ℕ) (x : ℕ → F) {i : ℕ} (h : s.card < i) :
    (Lagrange.nodal s x).coeff i = 0 :=
  coeff_eq_zero_of_natDegree_lt (by rwa [Lagrange.natDegree_nodal])

theorem basis_eq_nodal {F : Type} [Field F] (s : Finset ℕ) (x : ℕ → F) (j : ℕ) :
    Lagrange.basis s x j =
      C ((Lagrange.nodal (s.erase j) x).eval (x j))⁻¹ * Lagrange.nodal (s.erase j) x := by
  rw [Lagrange.eval_nodal, ← prod_inv_distrib, map_prod, Lagrange.nodal_eq, ← prod_mul_distrib]
  rfl

theorem nodal_spec (h : Zq.WF z q) (xs : Slice U64) {s x} (hx : IsVec q s xs.val x) (hs : s ≤ 2 ^ 15) :
    extract.nodal z xs ⦃ r => IsVec q (s + 1) r.val (Lagrange.nodal (range s) x).coeff ⦄ := by
  have hl := hx.len
  have q1 := h.lt48
  have um := usize_max_ge
  have q2 : 1 < q := (Fact.out : q.Prime).one_lt
  unfold extract.nodal extract.nodal_loop
  step as ⟨p, hp⟩
  refine B.count_loop _ s (fun i (p : VecU) => IsVec q (i + 1) p.val (Lagrange.nodal (range i) x).coeff) _
    ?_ ?_ ?_
  · rw [hp]; exact (IsVec.nil _).push q2 (by simp)
  · intro p i hi hp
    dsimp only
    unfold extract.nodal_loop.body
    rw [if_pos (by scalar_tac)]
    step as ⟨i2, h2⟩
    step with placed_spec h _ 1#usize i2 (by rw [val_deref]; exact hp) (by simp; omega) as ⟨v, hv⟩
    step with idx_spec as ⟨a, ha⟩
    obtain ⟨a1, a2⟩ := hx.get hi
    rw [← ha] at a1 a2
    step with nvscale_spec h _ a (by rw [val_deref]; exact hp) (by omega) as ⟨v1, hv1⟩
    step with placed_spec h _ 0#usize i2 (by rw [val_deref]; exact hv1) (by simp; omega) as ⟨v2, hv2⟩
    step with nvsub_spec h _ _ (by rw [val_deref]; exact hv) (by rw [val_deref]; exact hv2) as ⟨p1, hp1⟩
    step as ⟨i4, h4⟩
    refine ⟨_, _, rfl, h4, (hp1.cast h2).congr fun j hj => ?_⟩
    rw [range_add_one, Lagrange.nodal_insert_eq_nodal (by simp), a2]
    have z1 := nodal_coeff_zero (range i.val) x (i := i.val + 1) (by simp)
    rcases j with _ | j
    · simp [sub_mul]
    · rw [coeff_X_sub_C_mul]
      rw [if_pos (by omega)]
      by_cases hj' : j = i.val
      · subst hj'; rw [if_neg (by omega), z1]; simp
      · rw [if_pos (by omega)]; simp
  · intro p i hi
    dsimp only
    unfold extract.nodal_loop.body
    rw [if_neg (by scalar_tac)]

theorem divide_spec (h : Zq.WF z q) (p : Slice U64) (a : U64) {n : ℕ} {Q : (ZMod q)[X]} (ha : a.val < q)
    (hQ : Q.coeff n = 0) (hp : IsVec q (n + 1) p.val ((X - C (a.val : ZMod q)) * Q).coeff) :
    extract.divide z p a ⦃ r => IsVec q n r.val Q.coeff ⦄ := by
  have hl := hp.len
  have q0 := h.pos
  unfold extract.divide extract.divide_loop
  step as ⟨i1, h1⟩
  step with zeros_spec as ⟨v, hv1, hv2⟩
  step as ⟨i3, h3⟩
  have e1 : i1.val = n := by scalar_tac
  have e3 : i3.val = n := by scalar_tac
  apply loop.spec_decr_nat (fun (s : VecU × U64 × Usize) => s.2.2.val)
    (fun s => s.2.2.val ≤ n ∧ s.2.1.val < q ∧ (s.2.1.val : ZMod q) = Q.coeff s.2.2.val ∧
      IsVec q n s.1.val fun j => if s.2.2.val ≤ j then Q.coeff j else 0)
  · rintro ⟨o, r, i⟩ ⟨b1, b2, b3, b4⟩
    dsimp only at b1 b2 b3 b4 ⊢
    unfold extract.divide_loop.body
    split
    · have hi : 0 < i.val := by scalar_tac
      step with idx_spec as ⟨c, hc⟩
      obtain ⟨c1, c2⟩ := hp.get (i := i.val) (by omega)
      rw [← hc] at c1 c2
      step with mul_spec h a r ha b2 as ⟨m, m1, m2⟩
      step with add_spec h c m c1 m1 as ⟨r1, r2, r3⟩
      step as ⟨k, hk⟩
      have := b4.len
      step with vmut_spec as ⟨_, back, hb⟩
      have ek : i.val = k.val + 1 := by omega
      have er : (r1.val : ZMod q) = Q.coeff k.val := by
        rw [r3, c2, m2, b3, ek, coeff_X_sub_C_mul]; ring
      refine ⟨by omega, r2, er, ?_, by omega⟩
      rw [hb]
      refine (b4.set (by omega) r2).congr fun j _ => ?_
      by_cases e : j = k.val
      · simp [e, er]
      · simp only [e, if_false]
        exact if_congr (by omega) rfl rfl
    · simp only [WP.spec_ok]
      have : i.val = 0 := by scalar_tac
      exact b4.congr fun j _ => by simp [this]
  · refine ⟨e3.le, q0, by rw [e3, hQ]; simp, .of_get (by scalar_tac) fun j hj => ?_⟩
    rw [hv2, if_neg (by dsimp only; omega)]
    exact ⟨q0, by simp⟩

theorem ext_eval_spec (h : Zq.WF z q) (a : Slice U64) (x : U64) (ha : Bd q a.val) (hx : x.val < 2 ^ 53) :
    extract.eval z a x ⦃ r => r.val < q ∧ (r.val : ZMod q) = (poly q a.val).eval (x.val : ZMod q) ⦄ := by
  unfold extract.eval
  have := h.gt; have := h.lt
  step with tw_spec h as ⟨w, hw⟩
  have : extract.eval_loop z a w 0#u64 a.len ⦃ r => (r.val : ZMod q) = (poly q a.val).eval (x.val : ZMod q) ⦄ := by
    unfold extract.eval_loop
    apply loop.spec_decr_nat (fun (p : U64 × Usize) => p.2.val)
      (fun p => p.2.val ≤ a.length ∧ p.1.val < 3 * q ∧
        ∑ i ∈ Finset.range p.2.val, vw q a.val i * (x.val : ZMod q) ^ i + p.1.val * (x.val : ZMod q) ^ p.2.val
          = (poly q a.val).eval (x.val : ZMod q))
    · rintro ⟨r, i⟩ ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3 ⊢
      unfold extract.eval_loop.body
      split
      · have hi : 0 < i.val := by scalar_tac
        step as ⟨j, hj, _⟩
        step with mul_lazy_spec h hw as ⟨t, ht, ht'⟩
        step with idx_spec as ⟨u, hu⟩
        have bu : u.val < q := hu ▸ ha _ (by scalar_tac)
        step as ⟨r1, hr1⟩
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [← h3, show i.val = j.val + 1 by omega, Finset.sum_range_succ, hr1, Nat.cast_add, ht', hu]
        unfold vw; ring
      · simp only [WP.spec_ok]
        rw [← h3, show i.val = 0 by scalar_tac]; simp
    · exact ⟨by simp, by simp; omega, by simp [eval_poly]⟩
  step with this as ⟨r, hr⟩
  step with reduce_spec h as ⟨s, h1, h2⟩
  exact ⟨h1, h2.trans hr⟩

theorem basis_spec : BasisSpec := by
  intro q s _ z xs len x h hx _ hs hl
  have lx := hx.len
  have q1 := h.lt48
  have um := usize_max_ge
  unfold extract.basis extract.basis_loop
  step with nodal_spec h xs hx (by omega) as ⟨p, hp⟩
  refine B.count_loop _ s (fun j (o : alloc.vec.Vec VecU) => IsMat q j len.val o.val
    fun j i => (Lagrange.basis (range s) x j).coeff i) _ (IsMat.nil _ _) ?_ ?_
  · intro o j hj ho
    dsimp only
    unfold extract.basis_loop.body
    rw [if_pos (by scalar_tac)]
    step with idx_spec as ⟨a, ha⟩
    obtain ⟨a1, a2⟩ := hx.get hj
    rw [← ha] at a1 a2
    have hz : ∀ i, s ≤ i → (Lagrange.nodal ((range s).erase j.val) x).coeff i = 0 := fun i hi =>
      nodal_coeff_zero _ _ (by rw [card_erase_of_mem (mem_range.2 hj), card_range]; omega)
    step with divide_spec h _ a a1 (hz s le_rfl) (by
      rw [val_deref, a2, ← Lagrange.nodal_eq_mul_nodal_erase (mem_range.2 hj)]; exact hp) as ⟨w, hw⟩
    step with ext_eval_spec h _ a (by rw [val_deref]; exact hw.bd) (by omega) as ⟨e, e1, e2⟩
    have ep : poly q w.val = Lagrange.nodal ((range s).erase j.val) x := by
      ext i
      rw [coeff_poly]
      by_cases hi : i < s
      · exact hw.val i hi
      · rw [vw_of_le (by rw [hw.len]; omega), hz i (by omega)]
    rw [val_deref, ep, a2] at e2
    step with inv_spec h e e1 as ⟨g, g1, g2⟩
    step with nvscale_spec h _ g (by rw [val_deref]; exact hw) (by omega) as ⟨v, hv⟩
    step with placed_spec h _ 0#usize len (by rw [val_deref]; exact hv) (by simp; omega) as ⟨v1, hv1⟩
    have := ho.len
    step as ⟨o1, ho1⟩
    step as ⟨j1, hj1⟩
    refine ⟨_, _, rfl, hj1, ?_⟩
    rw [ho1]
    refine ho.push (hv1.congr fun i _ => ?_)
    rw [basis_eq_nodal, coeff_C_mul, g2, e2]
    by_cases hi : i < s
    · simp [hi]
    · simp [hi, hz i (by omega)]
  · intro o j hj
    dsimp only
    unfold extract.basis_loop.body
    rw [if_neg (by scalar_tac)]

end Sylvanite.Impl
