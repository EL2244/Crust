import Sylvanite.Proof.Impl.NizkBVer
import Sylvanite.Proof.Impl.NizkDecsOpen
/-! nizk_b.rs against the specification of tail B. -/
open Aeneas Aeneas.Std Result ControlFlow sylvanite_core Finset Polynomial
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.B
open Nizk
variable {q : ℕ} [Fact q.Prime] {z : zq.Zq} {p : nizk_b.ParamsB} {B logk logq : ℕ} {ψk ψq : ZMod q}
  {St Con Grp : Type} [Fintype Con] [Fintype Grp] {nz dq : ℕ}
  (T : TailB (ZMod q) St (Raw B) Con Grp p.m.val p.k.val p.decs.ell.val p.decs.eta.val nz p.rho.val 3 dq)

/-- The points and shifts of `T` are those of the code. -/
structure Fits' (logk : ℕ) (ψk : ZMod q) : Prop where
  ω : T.ω = fun c : Fin p.k.val => nttPoint logk ψk c
  shift : ∀ u, T.shift u = min ((u + 1) * p.k.val) (dq - (p.k.val + p.decs.ell.val))
  dq : p.dq1.val = dq + 1

variable {T}

theorem ix_w {m ρ} (i : Fin m) : (TailB.rowIx m ρ 3 (.inl (.inl i))).val = i := rfl
theorem ix_b {m ρ} (j : Fin ρ) (s : Fin 3) : (TailB.rowIx m ρ 3 (.inl (.inr (j, s)))).val = m + 3 * j + s := by
  simp [TailB.rowIx]; ring
theorem ix_a {m ρ} (j : Fin ρ) : (TailB.rowIx m ρ 3 (.inr j)).val = m + ρ * 3 + j := rfl

omit [Fintype Con] [Fintype Grp] in
theorem shift_sum (hp : ParamsB.WF q p B logk logq ψk ψq) (hT : Fits' T logk ψk) {A : Type} [CommRing A] (y : A)
    (g : Fin 3 → A) : ∑ s, y ^ T.shift s * g s =
      y ^ p.k.val * g 0 + y ^ (2 * p.k.val) * g 1 + y ^ (p.dq1.val - p.decs.d1.val) * g 2 := by
  have := hp.d1; have := hp.dq1; have := hp.ell; have := hT.dq; have := (sizes hp).1
  have h0 : T.shift 0 = p.k.val := by rw [hT.shift]; simp; omega
  have h1 : T.shift 1 = 2 * p.k.val := by rw [hT.shift]; simp; omega
  have h2 : T.shift 2 = p.dq1.val - p.decs.d1.val := by rw [hT.shift]; simp; omega
  rw [Fin.sum_univ_three, h0, h1, h2]

omit [Fintype Con] [Fintype Grp] in
theorem mask_eq (hp : ParamsB.WF q p B logk logq ψk ψq) (hT : Fits' T logk ψk) (R : ℕ → (ZMod q)[X]) (j : ℕ) :
    maskP p R j = R (p.decs.nopen.val + j) + T.shifted fun s => R (p.m.val + 3 * j + s) := by
  rw [TailB.shifted, shift_sum hp hT]; rfl

omit [Fintype Con] [Fintype Grp] in
theorem body_eq (hp : ParamsB.WF q p B logk logq ψk ψq) (hT : Fits' T logk ψk) {body co}
    (hF : FormB p.quad.val T.interp body co) (R : ℕ → (ZMod q)[X]) :
    bodyR p logk ψk R co = body fun i : Fin p.m.val => R i := by
  have hi : T.interp = ip p.k.val logk ψk := by funext v; rw [TailB.interp, hT.ω]
  rw [hF, hi, bodyR, sum_range_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_range]
    exact sum_congr rfl fun i _ => by rw [term, if_pos i.2]
  · refine sum_congr rfl fun t ht => ?_
    rw [term, if_neg (by omega), Nat.add_sub_cancel_left]
    refine congrArg (_ * ·) ?_
    exact pairSum_congr (quad_at hp (mem_range.1 ht)).2 fun i hi => by rw [ext0, dif_pos hi]

variable {c : TailB.Coins (ZMod q) p.m.val p.k.val p.decs.ell.val p.decs.eta.val p.rho.val 3} {wf f : ℕ → ZMod q}

/-- The rows that `rows_b` returns. -/
noncomputable abbrev rowsR (p : nizk_b.ParamsB) (logk : ℕ) (ψ : ZMod q) (wf f : ℕ → ZMod q) :=
  centred p logk ψ (rawRow p logk ψ wf f) p.rho.val

theorem rows_eq (h : Zq.WF z q) (hp : ParamsB.WF q p B logk logq ψk ψq) (hT : Fits' T logk ψk) (hc : CoinsB c f)
    (a) : rowsR p logk ψk wf f (TailB.rowIx _ _ 3 a) = T.rows (tableOf _ _ wf) c a := by
  have hn := hp.nopen; have hd := hp.d1
  have hb : ∀ (j : Fin p.rho.val) (s : Fin 3), rawRow p logk ψk wf f (p.m.val + 3 * j + s) = TailB.rowB c j s := by
    intro j s
    rw [rawRow, if_neg (by omega), TailB.rowB, hd]
    refine congrArg (ofFn _) (funext fun i => ?_)
    rw [hc.B, show p.m.val + 3 * j.val + s.val - p.m.val = j.val * 3 + s.val by omega]
  rcases a with (i | ⟨j, s⟩) | j
  · have := i.2
    rw [ix_w, rowsR, centred, if_neg (by omega), rawRow, if_pos i.2, wRow, TailB.rows, TailB.rowW,
      T.nodal_eq (hT.ω ▸ ω_inj h hp.tk.root hp.k.1)
        (fun c => by rw [hT.ω]; exact Neg.nttPoint_pow logk (hp.k.1 ▸ hp.tk.root) c) (sizes hp).1,
      TailB.interp, hT.ω]
    rw [show c.r i = fun j : Fin _ => f (i * (p.decs.ell.val + 1) + j) from funext (hc.r i)]; rfl
  · have := j.2; have := s.2
    rw [ix_b, rowsR, centred, if_neg (by omega), hb]; rfl
  · have := j.2
    have ha : rawRow p logk ψk wf f (p.decs.nopen.val + j) = ofFn _ (c.A j) := by
      rw [rawRow, if_neg (by omega), hd]
      refine congrArg (ofFn _) (funext fun i => ?_)
      rw [hc.A, show p.decs.nopen.val + j.val - p.m.val = p.rho.val * 3 + j.val by omega]
    rw [ix_a, ← hn, rowsR, centred, if_pos (by omega), Nat.add_sub_cancel_left, mask_eq hp hT, ha, TailB.rows,
      TailB.rowA, TailB.sumΩ, hT.ω, sumR]
    simp only [hb]

theorem rows_b_spec (h : Zq.WF z q) (hp : ParamsB.WF q p B logk logq ψk ψq) (hT : Fits' T logk ψk) (hc : CoinsB c f)
    (w coins : Slice U64) {N} (hw : IsVec q (p.m.val * p.k.val) w.val wf) (hf : IsVec q N coins.val f)
    (hN : p.m.val * (p.decs.ell.val + 1) + (4 * p.rho.val + p.decs.eta.val) * p.decs.d1.val ≤ N) :
    nizk_b.rows_b z p w coins ⦃ r => RowsRep (TailB.rowIx _ _ 3) r.val (T.rows (tableOf _ _ wf) c) c.M ∧
      IsMat q (p.decs.nr.val + p.decs.eta.val) p.decs.d1.val r.val fun i => (rowsR p logk ψk wf f i).coeff ⦄ := by
  apply WP.spec_mono (rows_b_raw h hp w coins hw hf hN)
  refine fun r hr => ⟨⟨?_, T.natDegree_rows (hT.ω ▸ ω_inj h hp.tk.root hp.k.1) _ _⟩, hr⟩
  have h1 := hp.nopen; have hd := hp.d1; have hn := hp.nr
  rw [hn, hd] at hr
  refine hr.congr fun i hi j hj => ?_
  split_ifs with c1
  · rw [← rows_eq h hp hT hc, Equiv.apply_symm_apply]
  · have c2 : i - (p.m.val + p.rho.val * 3 + p.rho.val) < p.decs.eta.val := by omega
    rw [centred, if_neg (by omega), rawRow, if_neg (by omega), hd, ofFn_coeff_eq_val_of_lt _ hj, ext0, dif_pos hj,
      ext0, dif_pos c2, hc.M,
      show i - p.m.val = p.rho.val * 3 + p.rho.val + (i - (p.m.val + p.rho.val * 3 + p.rho.val)) by omega]

theorem q_polys_spec (h : Zq.WF z q) (hp : ParamsB.WF q p B logk logq ψk ψq) (hT : Fits' T logk ψk) (hc : CoinsB c f)
    (rows co : Slice VecU) {cf} {body : Fin p.rho.val → _}
    (hr : IsMat q (p.decs.nr.val + p.decs.eta.val) p.decs.d1.val rows.val fun i => (rowsR p logk ψk wf f i).coeff)
    (hco : IsMat q p.rho.val ((p.m.val + p.quad.val.length) * p.k.val) co.val cf)
    (hF : ∀ j : Fin p.rho.val, FormB p.quad.val T.interp (body j) (cf j)) :
    nizk_b.q_polys z p rows co ⦃ o => IsVec q (p.rho.val * (dq + 1)) o.val fun t => ext2 (fun j : Fin p.rho.val =>
      toFn (dq + 1) (T.rowA c j + T.shifted (TailB.rowB c j) + body j (T.rowW (tableOf _ _ wf) c.r)))
        (t / (dq + 1)) (t % (dq + 1)) ⦄ := by
  apply WP.spec_mono (q_polys_raw h hp rows co hr (centred_deg (rawRow_deg h hp _ _) _) (by omega) hco)
  intro o ho
  rw [hT.dq] at ho
  refine ho.congr fun t ht => ?_
  have h1 : t / (dq + 1) < p.rho.val := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  rw [ext2, ext0, dif_pos (Nat.mod_lt _ (by omega)), ext0, dif_pos h1, mask_eq hp hT, body_eq hp hT (hF ⟨_, h1⟩)]
  have ea := rows_eq (wf := wf) h hp hT hc (.inr ⟨_, h1⟩)
  have eb := fun s => rows_eq (wf := wf) h hp hT hc (.inl (.inr (⟨_, h1⟩, s)))
  have ew := fun i => rows_eq (wf := wf) h hp hT hc (.inl (.inl i))
  simp only [ix_a, ix_b, ix_w, ← hp.nopen, rowsR, TailB.rows] at ea eb ew
  simp only [ea, eb, ew]
  rfl

/-- The order of the opened rows. -/
abbrev ixo (m ρ : ℕ) : Fin m ⊕ Fin ρ × Fin 3 ≃ Fin (m + ρ * 3) :=
  ((Equiv.refl _).sumCongr finProdFinEquiv).trans finSumFinEquiv

theorem leaves_b_spec (h : Zq.WF z q) (hp : ParamsB.WF q p B logk logq ψk ψq) (hT : Fits' T logk ψk)
    (o : nizk_decs.Opened) (qs co : Slice VecU) {S cols Cm Γ cf} {Q : Polys (ZMod q) p.rho.val dq} {s x}
    {β : Fin p.rho.val → _}
    (ho : OpenedRep (l := p.decs.ell.val) (no := p.m.val + p.rho.val * 3) (d := p.k.val + p.decs.ell.val)
      (η := p.decs.eta.val)
      p.decs.logn.val (TailB.rowIx _ _ 3) o S cols Cm Γ)
    (hq : IsMat q p.rho.val (dq + 1) qs.val (ext2 Q))
    (hco : IsMat q p.rho.val ((p.m.val + p.quad.val.length) * p.k.val) co.val cf)
    (hF : ∀ j : Fin p.rho.val, FormB p.quad.val T.interp (T.body s x (β j)) (cf j)) :
    nizk_b.leaves_b z p o qs co ⦃ r => r.val.length = p.decs.ell.val ∧ ∀ i : Fin p.decs.ell.val,
      let y := nttPoint p.decs.logn.val (p.decs.psi.val : ZMod q) S[i.val]!
      digestV r.val[i.val]! = hLeaf (Decs.dom p.decs) (2 ^ p.decs.logn.val + S[i.val]!)
        (encLeaf z.bits.val (TailB.rowIx _ _ 3) (fillLeaf Γ Cm y (Sum.elim (fun a => cols i (ixo _ _ a)) fun j =>
          (ofFn _ (Q j)).eval y - ∑ u, y ^ T.shift u * cols i (ixo _ _ (.inr (j, u)))
            - T.bodyAt s x (β j) y fun a => cols i (ixo _ _ (.inl a))))) ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := sizes hp
  have hd := hp.d1; have := hp.dq1; have hn := hp.nopen; have hr := hp.nr
  have lp := ho.len; have lc := ho.cols.len
  replace hq : IsMat q p.rho.val p.dq1.val qs.val (ext2 Q) := by rw [hT.dq]; exact hq
  unfold nizk_b.leaves_b nizk_b.leaves_b_loop
  step with split_all_spec h co hco as ⟨ch, lch, hch⟩
  refine WP.spec_mono (count_loop _ p.decs.ell.val (fun n (r : alloc.vec.Vec Merkle.Dg) => r.val.length = n ∧
    ∀ i : Fin p.decs.ell.val, i.val < n →
      let y := nttPoint p.decs.logn.val (p.decs.psi.val : ZMod q) S[i.val]!
      digestV r.val[i.val]! = hLeaf (Decs.dom p.decs) (2 ^ p.decs.logn.val + S[i.val]!)
        (encLeaf z.bits.val (TailB.rowIx _ _ 3) (fillLeaf Γ Cm y (Sum.elim (fun a => cols i (ixo _ _ a)) fun j =>
          (ofFn _ (Q j)).eval y - ∑ u, y ^ T.shift u * cols i (ixo _ _ (.inr (j, u)))
            - T.bodyAt s x (β j) y fun a => cols i (ixo _ _ (.inl a)))))) _ (by simp) ?_ ?_)
    fun r hr => ⟨hr.1, fun i => hr.2 i i.2⟩
  · rintro r i hi ⟨h1, h2⟩
    simp only [nizk_b.leaves_b_loop.body]
    rw [if_pos (by scalar_tac)]
    step with vidx_spec as ⟨x0, hx0⟩
    have hS : S[i.val]! = x0.val := by
      rw [← ho.pos, hx0, Merkle.idsV, getElem!_pos _ _ (by simp; omega), getElem!_pos o.pos.val _ (by omega)]; simp
    have hlt : x0.val < 2 ^ p.decs.logn.val :=
      ho.lt _ (by rw [hx0, getElem!_pos o.pos.val _ (by omega)]; exact List.getElem_mem _)
    step with point_powers_spec h hp.decs as ⟨pw, hpw⟩
    step with vidx_spec as ⟨v, hv⟩
    have hcol : IsVec q p.decs.nopen.val v.val (ext2 cols i.val) := by rw [hv, hn]; exact ho.cols.row _ hi
    step with full_column_spec h hp qs co ch.deref _ _ hq hco (by rwa [deref_val]) (by rwa [deref_val]) (dv hpw) (dv hcol) as ⟨col, hc⟩
    step with vrange_spec pw 0#usize p.decs.d1 hpw (k := p.k.val + p.decs.ell.val + 1) (by simpa using hd)
      (by omega) as ⟨s2, hs2⟩
    generalize hy : nttPoint p.decs.logn.val (p.decs.psi.val : ZMod q) x0.val = y at *
    let F : TailB.Row p.m.val p.rho.val 3 → ZMod q := Sum.elim (fun a => cols ⟨_, hi⟩ (ixo _ _ a)) fun j =>
      (ofFn _ (Q j)).eval y - ∑ u, y ^ T.shift u * cols ⟨_, hi⟩ (ixo _ _ (.inr (j, u)))
        - T.bodyAt s x (β j) y fun a => cols ⟨_, hi⟩ (ixo _ _ (.inl a))
    have e2 : ∀ a : Fin (p.m.val + p.rho.val * 3), ext2 cols i.val a = cols ⟨_, hi⟩ a := fun a => by
      rw [ext2, ext0, dif_pos a.2, ext0, dif_pos hi]
    have hc' : IsVec q (p.m.val + p.rho.val * 3 + p.rho.val) col.deref.val
        (ext0 fun a => F ((TailB.rowIx _ _ 3).symm a)) := by
      refine (hr ▸ dv hc).congr fun a ha => ?_
      rw [ext0, dif_pos ha]
      obtain ⟨b, hb⟩ := (TailB.rowIx p.m.val p.rho.val 3).surjective ⟨a, ha⟩
      rw [← hb, Equiv.symm_apply_apply]
      obtain rfl : (TailB.rowIx p.m.val p.rho.val 3 b).val = a := congrArg Fin.val hb
      rcases b with b | j
      · have : (TailB.rowIx p.m.val p.rho.val 3 (.inl b)).val = (ixo _ _ b).val := rfl
        rw [this, if_pos ((ixo _ _ b).2.trans_eq hn.symm), e2]; rfl
      · rw [ix_a, if_neg (by omega), show p.m.val + p.rho.val * 3 + j.val - p.decs.nopen.val = j.val by omega, forced,
          body_eq hp hT (hF j), T.eval_body]
        simp only [F, Sum.elim_inr, shift_sum hp hT, ← e2, eval_C]
        have eb : ∀ u : Fin 3, (ixo p.m.val p.rho.val (.inr (j, u))).val = p.m.val + 3 * j + u := ix_b j
        have eq : pf p.dq1.val (ext2 Q j) = ofFn _ (Q j) := by
          rw [hT.dq]; refine congrArg (ofFn _) (funext fun a => ?_); rw [ext2, ext0, dif_pos a.2, ext0, dif_pos j.2]
        rw [eb, eb, eb, eq]
        rfl
    step with derive_leaf_spec h hp.decs (TailB.rowIx _ _ 3) hr rfl hd o ho x0 hlt s2 col.deref
      (y := y) (by simpa using hs2) hc' as ⟨d, hdg⟩
    step as ⟨r1, hr1⟩
    step as ⟨i1, hi1⟩
    refine ⟨_, _, rfl, hi1, by simp [hr1, h1], fun a ha => ?_⟩
    rw [hr1, getElem!_concat, h1]
    split_ifs with c1
    · obtain rfl : a = ⟨_, hi⟩ := Fin.ext c1
      simp only [hS, hy]
      exact hdg
    · exact h2 a (by omega)
  · intro o i hi
    simp only [nizk_b.leaves_b_loop.body]
    rw [if_neg (by scalar_tac)]

end Sylvanite.Impl.B
