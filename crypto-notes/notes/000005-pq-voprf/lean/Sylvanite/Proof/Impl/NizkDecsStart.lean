import Sylvanite.Proof.Impl.NizkDecsCommit
import Sylvanite.Proof.Impl.NizkDecsGamma
import Sylvanite.Spec.Lemmas.Eqns.Spec.Nizk.Core
/-! The commitment and round 0 of the prover. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Hash Impl.Merkle
variable {q B : ℕ} {z : zq.Zq} {p : nizk_decs.Decs}

theorem degree_test_spec (h : Zq.WF z q) (hp : Decs.WF q p B) (gm rows : Slice VecU) {G f}
    (hG : IsMat q p.eta.val p.nr.val gm.val G) (hM : IsMat q (p.nr.val + p.eta.val) p.d1.val rows.val f) :
    nizk_decs.degree_test z p gm rows ⦃ o => IsVec q (p.eta.val * p.d1.val) o.val fun t =>
      f (p.nr.val + t / p.d1.val) (t % p.d1.val) + ∑ i ∈ range p.nr.val, G (t / p.d1.val) i * f i (t % p.d1.val) ⦄ := by
  unfold nizk_decs.degree_test
  obtain ⟨r1, r2, r3⟩ := hp.rows
  obtain ⟨d1, d2⟩ := hp.d1
  have d3 : 2 ^ p.lc.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by omega) (by have := hp.lc.2; have := hp.logn; omega)
  have um := usize_max_ge
  have big : p.eta.val * p.d1.val ≤ 2 ^ 8 * 2 ^ 14 := Nat.mul_le_mul r3 (by omega)
  have lg : gm.length = p.eta.val := hG.len
  have lr : rows.length = p.nr.val + p.eta.val := hM.len
  step as ⟨i, hi⟩
  unfold nizk_decs.degree_test_loop
  apply loop.spec_decr_nat (fun (s : VecU × Usize) => p.eta.val - s.2.val)
    (fun s => s.2.val ≤ p.eta.val ∧ IsVec q (s.2.val * p.d1.val) s.1.val fun t =>
      f (p.nr.val + t / p.d1.val) (t % p.d1.val) + ∑ i ∈ range p.nr.val, G (t / p.d1.val) i * f i (t % p.d1.val))
  · rintro ⟨o, j⟩ ⟨a1, a2⟩
    dsimp only at a1 a2 ⊢
    unfold nizk_decs.degree_test_loop.body
    split
    · have hj : j.val < p.eta.val := by scalar_tac
      step with idx_spec as ⟨v, hv⟩
      step with lincomb_spec h v.deref rows p.d1 (by rw [deref_val, hv]; exact hG.row _ hj) hM (by omega) le_rfl
        (by omega) as ⟨t, ht⟩
      step as ⟨i3, hi3⟩
      step with idx_spec as ⟨v1, hv1⟩
      step with nvadd_spec h v1.deref t.deref (by rw [deref_val, hv1, hi3]; exact hM.row _ (by omega))
        (by rw [deref_val]; exact ht) as ⟨v2, hv2⟩
      have le : (j.val + 1) * p.d1.val ≤ p.eta.val * p.d1.val := Nat.mul_le_mul_right _ hj
      rw [add_mul, one_mul] at le
      step with extend_u64 o v2.deref (by rw [deref_val, a2.len, hv2.len]; omega) as ⟨o1, ho1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ho1, deref_val, hj1, add_mul, one_mul]
      refine a2.extend hv2 fun c hc => ?_
      rw [mul_comm j.val, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hc, Nat.mod_eq_of_lt hc,
        add_zero]
    · have hj : j.val = p.eta.val := by scalar_tac
      simp only [WP.spec_ok]
      exact hj ▸ a2
  · exact ⟨by simp, by simpa using IsVec.nil _⟩

variable [Fact q.Prime] {ι : Type} [Fintype ι] {n η d : ℕ}

theorem eval_coeffs {P : Polynomial (ZMod q)} (h : P.natDegree ≤ d) (x : ZMod q) :
    ∑ j ∈ range (d + 1), P.coeff j * x ^ j = P.eval x :=
  (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le h) x).symm

theorem coeff_ofFn_ext0 (v : Fin (d + 1) → ZMod q) (j : ℕ) : (Polynomial.ofFn (d + 1) v).coeff j = ext0 v j := by
  unfold ext0
  split_ifs with h
  · exact Polynomial.ofFn_coeff_eq_val_of_lt v h
  · exact Polynomial.ofFn_coeff_eq_zero_of_ge v (by omega)

omit [Fintype ι] in
/-- The values that the code packs are those of the leaf. -/
theorem leaf_values (ix : ι ≃ Fin n) {P : ι → Polynomial (ZMod q)} (hP : ∀ i, (P i).natDegree ≤ d)
    (M : Polys (ZMod q) η d) (x : ZMod q) :
    ((List.range (n + η)).map fun r => ∑ j ∈ range (d + 1),
      (if h : r < n then (P (ix.symm ⟨r, h⟩)).coeff j else ext0 (ext0 M (r - n)) j) * x ^ j) =
    List.ofFn (fun i => (leafAt P M x).1 (ix.symm i)) ++ List.ofFn (leafAt P M x).2 := by
  apply List.ext_getElem (by simp)
  intro r h1 h2
  simp only [List.length_map, List.length_range] at h1
  rw [List.getElem_map, List.getElem_range, List.getElem_append]
  simp only [List.length_ofFn, List.getElem_ofFn, leafAt]
  split_ifs with h
  · exact eval_coeffs (hP _) x
  · rw [ext0_fin M (by omega : r - n < η), ← eval_coeffs (d := d)
      (Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (by omega) _))]
    simp only [coeff_ofFn_ext0]

variable {St Msg : Type}

theorem start_spec (h : Zq.WF z q) (hp : Decs.WF q p B) (ix : ι ≃ Fin n) (hn : p.nr.val = n)
    (hη : p.eta.val = η) (hd : p.d1.val = d + 1) (w : Wire St Msg (Leaf (ZMod q) ι η)) (hw : w.dom = Decs.dom p)
    (hwl : w.leaf = encLeaf z.bits.val ix) (roots : Slice U64)
    (hr : IsVec q (2 ^ p.logn.val) roots.val fun k => (p.psi.val : ZMod q) ^ brv p.logn.val k) (h0 : Dg)
    (rows : Slice VecU) {P M} (hR : RowsRep ix rows.val P (M : Polys (ZMod q) η d)) {t h1}
    (ht : t = treeOf w B p.logn.val fun x => leafAt P M (nttPoint p.logn.val (p.psi.val : ZMod q) x))
    (hh : h1 = hRoot (Decs.dom p) (digestV h0) (t 1)) :
    nizk_decs.start z p roots h0 rows ⦃ r => Option.Rel
      (fun (o : alloc.vec.Vec Dg × VecU × Dg) Γ => TreeRep p.logn.val o.1.val t ∧
        wordsV o.2.1.val = List.ofFn (t 1) ++ packF z.bits.val (rowMajor (degMsg Γ P M)) ∧
        o.2.1.val.length = num(digestWords) + packedWords z.bits.val (η * (d + 1)) ∧
        digestV o.2.2 = hAbs (Decs.dom p) 0 h1 (packF z.bits.val (rowMajor (degMsg Γ P M)))) r
      ((rawChal (Decs.dom p) B 0 h1).mat q z.bits.val η ix) ⦄ := by
  unfold nizk_decs.start
  obtain ⟨r1, r2, r3⟩ := hp.rows
  have pn : 2 ^ p.logn.val ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega) hp.logn
  have pp : 0 < 2 ^ p.logn.val := by positivity
  step with commit_spec h hp roots hr rows hR.mat (by omega) (hd ▸ hp.d1.2) as ⟨tree, l1, e1⟩
  have tr : TreeRep p.logn.val tree.val t := by
    refine ⟨l1, e1.unique ⟨fun x hx => ?_, fun i i1 i2 => ?_⟩⟩
    · rw [ht, treeOf, (Sylvanite.Merkle.build_isTree _ _ _).leaf x hx, List.getD_eq_getElem _ _ (by simpa using hx),
        List.getElem_map, List.getElem_range, oracle_leaf w _ (by omega), hw, hwl, encLeaf,
        leaf_values ix hR.deg]
    · rw [ht, treeOf, (Sylvanite.Merkle.build_isTree _ _ _).inner i i1 i2, oracle_node w _ _ (by omega), hw]
  step with vidx tree 1#usize (by rw [l1]; show 1 < _; omega) as ⟨a, ha⟩
  have e2 : digestV a = t 1 := by rw [ha]; exact tr.2 1 le_rfl (by omega)
  step as ⟨s, hs⟩
  step with to_vec_u64 as ⟨out, hout⟩
  have e3 : out.val = a.val := by rw [hout, hs]; simp
  have l3 : out.val.length = num(digestWords) := by rw [e3]; exact a.property
  have e4 : wordsV out.val = List.ofFn (t 1) := by rw [e3, ← ofFn_digestV, e2]
  step with absorb_root_spec hp h0 out.deref (by simp only [Slice.length, deref_val, l3]; rfl) as ⟨g1, hg1⟩
  have e5 : digestV g1 = h1 := by
    rw [hg1, hh, deref_val, e4]; congr 1; funext i
    rw [rootOf, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  step with gamma_rows_spec h hp ix hn hη g1 as ⟨o, ho⟩
  rw [e5] at ho
  generalize (rawChal (Decs.dom p) B 0 h1).mat q z.bits.val η ix = c at ho ⊢
  cases ho with
  | none => simp only [WP.spec_ok]; exact .none
  | @some gm Γ hG =>
    subst hn hη
    step with degree_test_spec h hp gm.deref rows (by rw [deref_val]; exact hG) (hR.mat.cast rfl hd.symm) as ⟨v, hv⟩
    step with packedF_spec h v.deref (by rw [deref_val]; exact hv) as ⟨cw, c1, c2⟩
    have e6 : wordsV cw.val = packF z.bits.val (rowMajor (degMsg Γ P M)) := by
      rw [c1, rowMajor_eq, hd]
      congr 1
      apply List.map_congr_left
      intro u hu
      have u1 : u / (d + 1) < p.eta.val := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact List.mem_range.1 hu)
      have u2 : u % (d + 1) < d + 1 := Nat.mod_lt _ (by omega)
      rw [ext2_fin _ u1 u2, dif_neg (Nat.not_lt.2 (Nat.le_add_right _ _)), Nat.add_sub_cancel_left, ext0_fin M u1, degMsg, Polynomial.toFn]
      simp only [LinearMap.pi_apply, Polynomial.lcoeff_apply, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
        Polynomial.coeff_C_mul, coeff_ofFn_ext0]
      congr 1
      rw [← ix.symm.sum_comp, Finset.sum_range]
      exact sum_congr rfl fun i _ => by rw [ext2_fin _ u1 i.2, dif_pos i.2]
    have b := bits_lt h
    have d3 : 2 ^ p.lc.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by omega) (by have := hp.lc.2; have := hp.logn; omega)
    have big : p.eta.val * p.d1.val ≤ 2 ^ 8 * 2 ^ 14 := Nat.mul_le_mul r3 (hp.d1.2.trans d3)
    have big2 : p.eta.val * p.d1.val * z.bits.val ≤ 2 ^ 8 * 2 ^ 14 * 64 := Nat.mul_le_mul big b.2.le
    have um := usize_max_ge
    step with extend_u64 out cw.deref (by rw [deref_val, l3, c2, packedWords]; omega) as ⟨o1, ho1⟩
    step with absorb_spec hp 0#usize g1 cw.deref (by decide) as ⟨g2, hg2⟩
    refine .some ⟨tr, ?_, ?_, ?_⟩
    · rw [ho1, deref_val, wordsV, List.map_append, ← wordsV, ← wordsV, e4, e6]
    · rw [ho1, deref_val, List.length_append, l3, c2, hd]
    · rw [hg2, deref_val, e5, e6]

end Sylvanite.Impl
