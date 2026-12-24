import Sylvanite.Proof.Impl.NizkVerifyAFinal
import Sylvanite.Proof.Impl.NizkDecsOpen
/-! The verifier's reconstruction of the opened leaves of tail A. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Impl.Merkle Hash EqAux
variable {q : ℕ} [Fact q.Prime] {z : zq.Zq} {B : ℕ} {p : nizk_a.ParamsA} [NeZero p.e.val]
  [Fact (Irreducible (Polynomial.X ^ p.e.val - Polynomial.C (p.beta.val : ZMod q)))]

/-- The leaf at the point `y` that the opened values `w` and `V`, `C` force; `g` is `eq(r, ·)`. -/
noncomputable def leafA {K : Type} [Field K] [Algebra (ZMod q) K] [DecidableEq K] {m e d η : ℕ}
    (b : Module.Basis (Fin e) (ZMod q) K) (μ : ℕ) (g : ℕ → K) (V : Fin (d + 1) → K)
    (Γ : Fin η → TailA.Row m e → ZMod q) (C : Polys (ZMod q) η d) (y : ZMod q) (w : Fin m ⊕ Fin e → ZMod q) :
    Leaf (ZMod q) (TailA.Row m e) η :=
  fillLeaf Γ C y (Sum.elim w fun t => b.repr ((g 0)⁻¹ * ((Polynomial.ofFn _ V).eval (algebraMap _ K y)
    - ∑ r : Fin m, g (slot μ r) * algebraMap _ K (w (.inl r)) - g (2 ^ μ - 1) * ∑ t, w (.inr t) • b t)) t)

theorem kco_eval {e n : ℕ} [NeZero e] {β : ZMod q} [Fact (Irreducible (Polynomial.X ^ e - Polynomial.C β))]
    [DecidableEq (Kx e β)] (V : Fin n → Kx e β) (y : ZMod q) (c : ℕ) :
    kco ((Polynomial.ofFn n V).eval (algebraMap _ (Kx e β) y)) c = ∑ j ∈ range n, kco (ext0 V j) c * y ^ j := by
  rw [Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum, kco_sum,
    ← Fin.sum_univ_eq_sum_range fun j => kco (ext0 V j) c * y ^ j]
  refine sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_monomial, ← map_pow, mul_comm, ← Algebra.smul_def, kco_smul, mul_comm]
  simp [ext0]

theorem kco_opened {e m μ : ℕ} [NeZero e] {β : ZMod q} (g : ℕ → Kx e β) (col : Fin (m + e) → ZMod q) (c : ℕ) :
    ∑ j ∈ range (m + e), vMat m μ g c j * ext0 col j =
      kco (∑ r : Fin m, g (slot μ r) * algebraMap _ (Kx e β) (col (finSumFinEquiv (.inl r))) +
        g (2 ^ μ - 1) * ∑ t, col (finSumFinEquiv (.inr t)) • Kx.basis e β t) c := by
  rw [← Fin.sum_univ_eq_sum_range fun j => vMat m μ g c j * ext0 col j, Fin.sum_univ_add, kco_add, kco_sum,
    mul_sum, kco_sum]
  congr 1 <;> refine sum_congr rfl fun j _ => ?_
  · rw [mul_comm (g _), ← Algebra.smul_def, kco_smul, mul_comm]
    simp [vMat, ext0, Fin.castAdd, Fin.castLE, j.2.trans_le (Nat.le_add_right m e)]
  · rw [mul_smul_comm, kco_smul, mul_comm]
    simp [vMat, ext0, Fin.natAdd]

theorem openings_ok_spec (h : Zq.WF z q) (hp : ParamsA.WF q p B) (o : nizk_decs.Opened) (eq : Slice VecU)
    (sl : Slice Usize) [DecidableEq (Kx p.e.val (p.beta.val : ZMod q))] (v : Slice VecU) (pf : Slice U64) (osib : Usize) {S}
    {cols : Fin p.decs.ell.val → Fin (p.m.val + p.e.val) → ZMod q}
    {C : Polys (ZMod q) p.decs.eta.val (p.k.val + p.decs.ell.val)} {Γ}
    (ho : OpenedRep p.decs.logn.val (TailA.rowIx p.m.val p.e.val) o S cols C Γ)
    {g : ℕ → Kx p.e.val (p.beta.val : ZMod q)}
    {V : Fin (p.k.val + p.decs.ell.val + 1) → Kx p.e.val (p.beta.val : ZMod q)}
    (hg : IsMat q p.e.val (2 ^ p.mu.val) eq.val fun c i => kco (g i) c)
    (hl : sl.val.length = p.m.val) (hs : ∀ i < p.m.val, sl.val[i]!.val = slot p.mu.val i)
    (hv : IsMat q p.e.val (p.k.val + p.decs.ell.val + 1) v.val fun c j => kco (ext0 V j) c)
    (h6 : num(digestWords) ≤ pf.length) (hsib : osib.val ≤ pf.length) :
    nizk_a.openings_ok z p o eq sl v pf osib ⦃ b => b = true ↔ num(digestWords) ∣ ((wordsV pf.val).drop osib.val).length ∧
      Merkle.root (m := Id) (hNode (Decs.dom p.decs)) p.decs.logn.val
        ((S.zip (List.ofFn fun i r => cols i (finSumFinEquiv r))).map fun ip =>
          (ip.1, hLeaf (Decs.dom p.decs) (2 ^ p.decs.logn.val + ip.1)
            (encLeaf z.bits.val (TailA.rowIx p.m.val p.e.val) (leafA (Kx.basis _ _) p.mu.val g V Γ C
              (nttPoint p.decs.logn.val (p.decs.psi.val : ZMod q) ip.1) ip.2))))
        (digests ((wordsV pf.val).drop osib.val)) = some (rootOf (wordsV pf.val)) ⦄ := by
  have he := hp.ext.le
  have big := usize_big
  have hno := hp.nopen
  have hnr := hp.nr
  have hrows := hp.decs.rows
  have hd := hp.d1
  have hsz := hp.sizes
  have hell := hp.decs.ell
  unfold nizk_a.openings_ok
  step with v_matrix_spec h hp eq sl hg hl hs as ⟨v1, h1⟩
  step with window_spec _ 0#usize p.decs.nopen h1.drf (by simp) (by omega) as ⟨vo, hvo⟩
  step with column_spec' _ 0#usize hg (by simp) as ⟨v2, h2⟩
  step with nkinv_spec h hp.ext _ (a := g 0) (IsVec.drf h2) as ⟨v3, h3⟩
  step with kmat_spec h hp.ext _ h3.drf as ⟨mi, hmi⟩
  have hvo' : IsMat q p.e.val (p.m.val + p.e.val) vo.val (vMat p.m.val p.mu.val g) :=
    (hvo.cast rfl (by simpa using hno)).congr fun _ _ _ _ => by simp
  let LF : ℕ → Digest := fun i => hLeaf (Decs.dom p.decs) (2 ^ p.decs.logn.val + o.pos.val[i]!.val)
    (encLeaf z.bits.val (TailA.rowIx p.m.val p.e.val) (leafA (Kx.basis _ _) p.mu.val g V Γ C
      (nttPoint p.decs.logn.val (p.decs.psi.val : ZMod q) o.pos.val[i]!.val) fun r => ext0 cols i (finSumFinEquiv r)))
  have lv : nizk_a.leaves_a z p o v vo.deref mi.deref ⦃ r => r.val.length = p.decs.ell.val ∧
      ∀ i < p.decs.ell.val, digestV r.val[i]! = LF i ⦄ := by
    unfold nizk_a.leaves_a nizk_a.leaves_a_loop
    dsimp only
    refine push_loop _ (fun i (x : Dg) => digestV x = LF i) _ _ rfl fun out c a1 a2 => ?_
    have l1 := ho.len
    have l2 := ho.cols.len
    unfold nizk_a.leaves_a_loop.body
    dsimp only
    split
    · have hc : c.val < p.decs.ell.val := by scalar_tac
      step with vidx as ⟨x, hx⟩
      step with point_powers_spec h hp.decs as ⟨pw, hpw⟩
      rw [hd] at hpw
      step with dots_spec h _ p.e _ hv hpw.drf le_rfl le_rfl (by omega) as ⟨v5, h5⟩
      step with vidx as ⟨v6, h6⟩
      have hcol : IsVec q (p.m.val + p.e.val) v6.val (ext0 (ext0 cols c.val)) := h6 ▸ ho.cols.row _ hc
      step with dots_spec h _ p.e _ hvo'.drf hcol.drf le_rfl le_rfl (by omega) as ⟨v7, h7⟩
      step with nvsub_spec h _ _ h5.drf h7.drf as ⟨rest, hrest⟩
      step as ⟨col, hcol'⟩
      subst hcol'
      have hK : IsK rest.val _ := hrest.congr fun i _ => by
        rw [← kco_eval, kco_opened, ← kco_sub, ← sub_sub]
      step with kdots_spec h he _ p.e _ rfl hmi.drf hK.drf as ⟨v8, h8⟩
      have l3 := hcol.len
      have l4 : v8.deref.val.length = p.e.val := h8.drf.len
      step with extend_u64 as ⟨col1, hcol1⟩
      have hx' : x.val < 2 ^ p.decs.logn.val := ho.lt x (hx ▸ mem_get (by omega))
      generalize hU : (g 0)⁻¹ * _ = U at h8
      have hfull : IsVec q (p.m.val + p.e.val + p.e.val) col1.val (ext0 fun i =>
          Sum.elim (fun r => ext0 cols c.val (finSumFinEquiv r)) (fun t => (Kx.basis _ _).repr U t)
            ((TailA.rowIx p.m.val p.e.val).symm i)) := by
        rw [hcol1, val_deref]
        refine (hcol.append h8).congr fun i hi => ?_
        generalize ext0 cols c.val = w
        simp only [ext0, dif_pos hi]
        split_ifs with c1
        · have : (TailA.rowIx p.m.val p.e.val).symm ⟨i, hi⟩ = .inl (finSumFinEquiv.symm ⟨i, c1⟩) := by
            rw [Equiv.symm_apply_eq]; ext; simp [TailA.rowIx]
          rw [this]; simp
        · have : (TailA.rowIx p.m.val p.e.val).symm ⟨i, hi⟩ = .inr ⟨i - (p.m.val + p.e.val), by omega⟩ := by
            rw [Equiv.symm_apply_eq]; ext; simp [TailA.rowIx]; omega
          rw [this]
          exact kco_fin _ ⟨i - (p.m.val + p.e.val), by omega⟩
      step with derive_leaf_spec h hp.decs (TailA.rowIx p.m.val p.e.val) hnr rfl hd o ho x hx' _ _ hpw.drf hfull.drf
        as ⟨a, ha⟩
      subst hU
      step as ⟨out1, hout⟩
      step as ⟨c1, hc1⟩
      exact ⟨hc, hc1, a, hout, by subst hx; exact ha⟩
    · simp only [WP.spec_ok]; exact ⟨by scalar_tac, trivial⟩
  step with lv as ⟨lvs, l1, l2⟩
  have l3 := ho.len
  refine WP.spec_mono (root_ok_spec hp.decs _ _ pf osib (by simpa using ho.lt) (by simp [l1, l3]) h6 hsib) fun b hb => ?_
  rw [hb, val_deref, val_deref]
  refine and_congr_right' ?_
  congr! 2
  rw [← ho.pos]
  apply List.ext_getElem (by simp [idsV, l1, l3])
  intro i i1 i2
  have hi : i < p.decs.ell.val := by simp [idsV, l1, l3] at i1; exact i1
  have := l2 i hi
  have a1 : i < lvs.val.length := by omega
  have a2 : i < o.pos.val.length := by omega
  rw [getElem!_pos _ i a1] at this
  simp only [List.getElem_zip, List.getElem_map, idsV, List.getElem_ofFn]
  rw [this]
  simp only [getElem!_pos o.pos.val i a2, ext0, dif_pos hi]

end Sylvanite.Impl
