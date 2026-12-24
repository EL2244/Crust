import Faest.Proof.SoundDefs
import Faest.Proof.HashBound
import Faest.Proof.VoleTables
import Faest.Proof.GFField
namespace Faest
namespace Ctx
variable {C : Ctx}

theorem rat_div_nn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := by
  have := div_le_div_right' hb ha
  rwa [Rat.div_def, Rat.zero_mul] at this

theorem epsV_nonneg : 0 ≤ C.epsV :=
  rat_div_nn (Rat.add_nonneg (by decide) (rat_div_nn (Rat.pow_nonneg Rat.natCast_nonneg)
    (Rat.pow_nonneg (by decide)))) (Rat.pow_nonneg (by decide))

theorem epsZK_nonneg : 0 ≤ C.epsZK :=
  rat_div_nn (Rat.add_nonneg (by decide) (rat_div_nn (by decide)
    (Rat.pow_nonneg (by decide)))) (Rat.pow_nonneg (by decide))

theorem round1 (hC : C.OK) (ρ : C.Chal → Recon C) :
    avg (fun a : C.Ans => ind (¬ C.Good1 ρ (a.setWidth _))) ≤ C.epsV * 2 ^ (3 * C.P.nD) := by
  haveI := hC.field
  have h64 : 64 ≤ C.P.lam := by have := hC.params.lam_ge; omega
  let p : C.Chal × C.Chal × C.Chal → C.Ans → Prop := fun t a =>
    ((∃ i, ∃ h : i < C.P.ell, (C.zQ ρ t.1 t.2.1 t.2.2)[i] ≠ 0) ∨
      (∃ i, ∃ h : i < 10, (C.zM ρ t.1 t.2.1 t.2.2)[i] ≠ 0)) ∧
    ∀ j (h : j < 4), (C.voleHash (a.setWidth _) (C.zQ ρ t.1 t.2.1 t.2.2) (C.zM ρ t.1 t.2.1 t.2.2))[j] = 0
  have h1 : avg (fun a : C.Ans => ind (¬ C.Good1 ρ (a.setWidth _))) ≤
      avg (fun a => ind (∃ t ∈ Enum.elems, p t a)) := by
    refine avg_mono fun a => ind_mono fun h => ?_
    apply Classical.byContradiction; intro hn
    refine h fun δ0 δ1 δ2 hz => ⟨fun i hi => ?_, fun i hi => ?_⟩
    · apply Classical.byContradiction; intro e
      exact hn ⟨(δ0, δ1, δ2), Enum.complete _, .inl ⟨i, hi, e⟩, hz⟩
    · apply Classical.byContradiction; intro e
      exact hn ⟨(δ0, δ1, δ2), Enum.complete _, .inr ⟨i, hi, e⟩, hz⟩
  have h2 := avg_ind_exists_le_mul (Enum.elems) p (ε := C.epsV) fun t _ => by
    by_cases hne : (∃ i, ∃ h : i < C.P.ell, (C.zQ ρ t.1 t.2.1 t.2.2)[i] ≠ 0) ∨
      (∃ i, ∃ h : i < 10, (C.zM ρ t.1 t.2.1 t.2.2)[i] ≠ 0)
    · exact Rat.le_trans (avg_mono fun a => ind_mono fun h => h.2) (C.voleHash_avg h64 _ _ hne)
    · exact avg_le fun a => by rw [ind_false fun h => hne h.1]; exact epsV_nonneg
  have h3 : (Enum.elems : List (C.Chal × C.Chal × C.Chal)).length = 2 ^ (3 * C.P.nD) := by
    show card _ = _
    simp only [card_prod, card_bitVec, ← Nat.pow_add]; congr 1; omega
  rw [h3, Rat.mul_comm] at h2
  have h4 : ((2 ^ (3 * C.P.nD) : Nat) : Rat) = 2 ^ (3 * C.P.nD) := by simp
  rw [h4] at h2
  exact Rat.le_trans h1 h2

theorem zvec_getElem {n : Nat} (Δ0 Δ1 Δ2 : C.K) (x0 x1 x2 : Vector C.K n) (i : Nat) (h : i < n) :
    (C.zvec Δ0 Δ1 Δ2 x0 x1 x2)[i] = (Δ1 + Δ0) * (x2[i] + x0[i]) + (Δ2 + Δ0) * (x1[i] + x0[i]) := by
  simp [zvec]

theorem delta_add_ne (hC : C.OK) {δ0 δ1 : C.Chal} (hne : δ0 ≠ δ1) : C.delta δ0 + C.delta δ1 ≠ 0 :=
  fun e => hne (delta_inj hC.params hC.tables (GF.add_eq_zero_iff.1 e))

theorem InA.hash {ρ : C.Chal → Recon C} {y : Msg2 C} {δ} (h : C.InA ρ y δ) (j : Nat) (hj : j < 4) :
    (C.voleHash y.ch1 (ρ δ).Q (ρ δ).qbar)[j] + C.delta δ * y.ut[j] = y.D[j] := by
  rw [← dTilde_getElem]; unfold InA at h; rw [h]

theorem line_exists (hC : C.OK) {ρ : C.Chal → Recon C} {y : Msg2 C} (hg : C.Good1 ρ y.ch1) {δ0 δ1}
    (hne : δ0 ≠ δ1) (h0 : C.InA ρ y δ0) (h1 : C.InA ρ y δ1) : ∃ l, C.OnLine ρ y l := by
  haveI := hC.field
  obtain ⟨b, hb⟩ := GF.exists_inv (delta_add_ne hC hne)
  let U : Vector C.K C.P.ell := Vector.ofFn fun i => ((ρ δ1).Q[i] + (ρ δ0).Q[i]) * b
  let ub : Vector C.K 10 := Vector.ofFn fun i => ((ρ δ1).qbar[i] + (ρ δ0).qbar[i]) * b
  refine ⟨⟨C.vline (ρ δ0).Q (C.delta δ0) U, U, C.vline (ρ δ0).qbar (C.delta δ0) ub, ub⟩, fun δ hδ => ?_⟩
  have hz := hg δ0 δ1 δ fun j hj => by
    have e := C.voleHash_lin y.ch1 (C.delta δ1 + C.delta δ0) (C.delta δ + C.delta δ0)
      (x := C.vline (ρ δ).Q 1 (ρ δ0).Q) (y := C.vline (ρ δ1).Q 1 (ρ δ0).Q) (z := C.zQ ρ δ0 δ1 δ)
      (mx := C.vline (ρ δ).qbar 1 (ρ δ0).qbar) (my := C.vline (ρ δ1).qbar 1 (ρ δ0).qbar)
      (mz := C.zM ρ δ0 δ1 δ)
      (fun i hi => by unfold zQ; rw [zvec_getElem, vline_getElem, vline_getElem]; grind)
      (fun i hi => by unfold zM; rw [zvec_getElem, vline_getElem, vline_getElem]; grind) j hj
    have e1 := C.voleHash_add_smul y.ch1 1 (x := (ρ δ).Q) (y := (ρ δ0).Q) (mx := (ρ δ).qbar)
      (my := (ρ δ0).qbar) (fun i hi => C.vline_getElem _ _ _ i hi) (fun i hi => C.vline_getElem _ _ _ i hi) j hj
    have e2 := C.voleHash_add_smul y.ch1 1 (x := (ρ δ1).Q) (y := (ρ δ0).Q) (mx := (ρ δ1).qbar)
      (my := (ρ δ0).qbar) (fun i hi => C.vline_getElem _ _ _ i hi) (fun i hi => C.vline_getElem _ _ _ i hi) j hj
    have a0 := h0.hash j hj
    have a1 := h1.hash j hj
    have a2 := hδ.hash j hj
    rw [e, e1, e2]
    generalize (C.voleHash y.ch1 (ρ δ).Q (ρ δ).qbar)[j] = x2 at *
    generalize (C.voleHash y.ch1 (ρ δ0).Q (ρ δ0).qbar)[j] = x0 at *
    generalize (C.voleHash y.ch1 (ρ δ1).Q (ρ δ1).qbar)[j] = x1 at *
    grind
  constructor
  · apply Vector.ext; intro i hi
    have := hz.1 i hi
    unfold zQ at this; rw [zvec_getElem] at this
    simp only [vline_getElem, U, Vector.getElem_ofFn, Fin.getElem_fin]
    grind
  · apply Vector.ext; intro i hi
    have := hz.2 i hi
    unfold zM at this; rw [zvec_getElem] at this
    simp only [vline_getElem, ub, Vector.getElem_ofFn, Fin.getElem_fin]
    grind

theorem vline_unique [GF.IsField C.P.lam] {n : Nat} {V U V' U' : Vector C.K n} {a b : C.K}
    (hab : a + b ≠ 0) (h0 : C.vline V a U = C.vline V' a U') (h1 : C.vline V b U = C.vline V' b U') :
    V = V' ∧ U = U' := by
  have hU : U = U' := by
    apply Vector.ext; intro i hi
    have e0 := congrArg (·[i]) h0
    have e1 := congrArg (·[i]) h1
    simp only [vline_getElem] at e0 e1
    exact GF.mul_left_cancel hab (by grind)
  subst hU
  refine ⟨?_, rfl⟩
  rw [← C.vline_vline V a U, h0, vline_vline]

theorem line_unique (hC : C.OK) {ρ : C.Chal → Recon C} {y : Msg2 C} {δ0 δ1} (hne : δ0 ≠ δ1)
    (h0 : C.InA ρ y δ0) (h1 : C.InA ρ y δ1) {l l' : Line C} (hl : C.OnLine ρ y l)
    (hl' : C.OnLine ρ y l') : l.V = l'.V ∧ l.U = l'.U := by
  haveI := hC.field
  exact vline_unique (delta_add_ne hC hne) ((hl δ0 h0).1.symm.trans (hl' δ0 h0).1)
    ((hl δ1 h1).1.symm.trans (hl' δ1 h1).1)

theorem round2 (hC : C.OK) {top} (hcs : C.CSOK top) (pk) (ρ : C.Chal → Recon C) (y : Msg2 C) :
    avg (fun a : C.Ans => ind (¬ C.Good2 top pk ρ y (a.setWidth _))) ≤ C.epsZK := by
  haveI := hC.field
  have h64 : 64 ≤ C.P.lam := by have := hC.params.lam_ge; omega
  by_cases hex : ∃ δ0 δ1 l, δ0 ≠ δ1 ∧ C.InA ρ y δ0 ∧ C.InA ρ y δ1 ∧ C.OnLine ρ y l ∧
      ∃ t ∈ top pk l.V (C.wStar y l), t ≠ 0
  · obtain ⟨δ0, δ1, l, hne, h0, h1, hl, ht⟩ := hex
    refine Rat.le_trans (avg_mono fun a => ind_mono fun h => ?_) (C.zkHash_avg h64 _ (hcs.len_le _ _ _) ht)
    apply Classical.byContradiction; intro hn
    refine h fun _ _ l' _ _ _ hl' hz => ?_
    obtain ⟨eV, eU⟩ := line_unique hC hne h0 h1 hl hl'
    have ew : C.wStar y l = C.wStar y l' := by unfold wStar; rw [eU]
    rw [← eV, ← ew] at hz
    exact absurd hz hn
  · refine avg_le fun a => ?_
    rw [ind_false]
    · exact epsZK_nonneg
    · intro h
      refine h fun δ0 δ1 l hne h0 h1 hl _ t ht => ?_
      apply Classical.byContradiction; intro e
      exact hex ⟨δ0, δ1, l, hne, h0, h1, hl, t, ht, e⟩

end Ctx
end Faest
