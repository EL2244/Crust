import Graupel.Proof.Rejection.AsmChiPoly
import Graupel.Proof.Rejection.LpMarg
import Graupel.Proof.Rejection.LpShift
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped ENNReal NNReal Nat

namespace Mldsa.LawG.Chi

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [DecidableEq J]

def fI (I : Finset ι) : ι → Bool := fun a => decide (a ∉ I)

omit [Fintype ι] in
lemma flip_fI_apply (I : Finset ι) (x : ι → ℝ) (a : ι) :
    Graupel.Rejection.Abstract.flip (fI I) x a = if a ∈ I then -x a else x a := by
  by_cases h : a ∈ I <;> simp [Graupel.Rejection.Abstract.flip, fI, sign, h]

def FEven (I : Finset ι) (f : (ι → ℝ) → ℝ) : Prop := ∀ x, f (Graupel.Rejection.Abstract.flip (fI I) x) = f x

omit [Fintype ι] [DecidableEq ι] in
lemma flip_add (ε : ι → Bool) (x v : ι → ℝ) : Graupel.Rejection.Abstract.flip ε (x + v) = Graupel.Rejection.Abstract.flip ε x + Graupel.Rejection.Abstract.flip ε v := by
  funext a; simp only [Graupel.Rejection.Abstract.flip, Pi.add_apply]; ring

omit [Fintype ι] in
lemma flip_on {I : Finset ι} {v : ι → ℝ} (hv : ∀ a, a ∉ I → v a = 0) : Graupel.Rejection.Abstract.flip (fI I) v = -v := by
  funext a; rw [flip_fI_apply]; split_ifs with h
  · simp
  · simp [hv a h]

lemma wick_sd (hW : WickS ι) (v : ι → ℝ) (q : MP ι) (x : ι → ℝ) :
    wick (sd v q) x = (wick q (x + v) + wick q (x + -v)) / 2 - wick q x := by
  simp only [sd, hW.sub, hW.smul, hW.add, hW.transl]; ring

lemma wick_step (hW : WickS ι) (v : ι → ℝ) (gam : ℝ) (q : MP ι) (x : ι → ℝ) :
    wick (q - gam • sd v q) x =
      (1 + gam) * wick q x - gam / 2 * wick q (x + v) - gam / 2 * wick q (x + -v) := by
  rw [hW.sub, hW.smul, wick_sd hW]; ring

lemma allMom_wick (hW : WickS ι) (q : MP ι) : AllMom (gaussian ι) (wick q) := by
  intro p hp
  lift p to ℝ≥0 using hp
  exact hW.memLp q p

omit [DecidableEq ι] in
lemma wl_eq_lr (u z : ι → ℝ) : wl u z = lr (-u) z := by
  unfold wl lr
  have e1 : (-u) ⬝ᵥ z = -(z ⬝ᵥ u) := by rw [neg_dotProduct, dotProduct_comm]
  have e2 : (-u) ⬝ᵥ (-u) = normSq u := by simp [dotProduct, normSq, pow_two]
  rw [e1, e2]

noncomputable def Wf (R : Finset J) (gam : ℝ) (v : J → ι → ℝ) (z : ι → ℝ) : ℝ :=
  ∏ j ∈ R, (1 + gam * (1 - wl (v j) z))

lemma Wf_eq_rejW (R : Finset J) (gam : ℝ) (v : J → ι → ℝ) :
    Wf R gam v = rejW R (fun _ => gam) (fun j => -v j) := by
  funext z; simp only [Wf, rejW, wl_eq_lr]

lemma allMom_Wf (R : Finset J) (gam : ℝ) (v : J → ι → ℝ) : AllMom (gaussian ι) (Wf R gam v) := by
  rw [Wf_eq_rejW]; exact LpShift.allMom_rejW _ _ _

lemma measurable_Wf (R : Finset J) (gam : ℝ) (v : J → ι → ℝ) : Measurable (Wf R gam v) := by
  rw [Wf_eq_rejW]; exact LpShift.measurable_rejW _ _ _

omit [DecidableEq ι] in
lemma dot_zero {u w : ι → ℝ} (h : ∀ a, u a = 0 ∨ w a = 0) : w ⬝ᵥ u = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  rcases h a with h | h <;> simp [h]

omit [DecidableEq ι] in
lemma wl_sub_off {u w : ι → ℝ} (h : ∀ a, u a = 0 ∨ w a = 0) (z : ι → ℝ) : wl u (z - w) = wl u z := by
  unfold wl; rw [sub_dotProduct, dot_zero h, sub_zero]

lemma wl_flip_off {u : ι → ℝ} {I : Finset ι} (h : ∀ a ∈ I, u a = 0) (z : ι → ℝ) :
    wl u (Graupel.Rejection.Abstract.flip (fI I) z) = wl u z := by
  unfold wl
  have : Graupel.Rejection.Abstract.flip (fI I) z ⬝ᵥ u = z ⬝ᵥ u := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [flip_fI_apply]; split_ifs with ha
    · simp [h a ha]
    · rfl
  rw [this]

structure Supp (T : Finset ι) (R : Finset J) (I : J → Finset ι) (v : J → ι → ℝ) : Prop where
  sub : ∀ j ∈ R, I j ⊆ T
  supp : ∀ j ∈ R, ∀ a, a ∉ I j → v j a = 0
  disj : ∀ j ∈ R, ∀ j' ∈ R, j ≠ j' → Disjoint (I j) (I j')

lemma Supp.off {T : Finset ι} {R : Finset J} {I : J → Finset ι} {v : J → ι → ℝ}
    (h : Supp T R I v) {j j' : J} (hj : j ∈ R) (hj' : j' ∈ R) (hne : j ≠ j') :
    ∀ a ∈ I j', v j a = 0 := fun a ha =>
  h.supp j hj a fun ha' => Finset.disjoint_left.1 (h.disj j hj j' hj' hne) ha' ha

lemma Wf_sub_off {T : Finset ι} {R : Finset J} {I : J → Finset ι} {v : J → ι → ℝ}
    (h : Supp T R I v) {j : J} (hj : j ∈ R) {R'' : Finset J} (hR : R'' ⊆ R) (hjR : j ∉ R'')
    (gam : ℝ) (z : ι → ℝ) : Wf R'' gam v (z - v j) = Wf R'' gam v z := by
  refine Finset.prod_congr rfl fun j' hj' => ?_
  have hne : j ≠ j' := fun e => hjR (e ▸ hj')
  rw [wl_sub_off]
  intro a
  by_cases ha : a ∈ I j'
  · exact Or.inr (h.off hj (hR hj') hne a ha)
  · exact Or.inl (h.supp j' (hR hj') a ha)

lemma Wf_flip_off {T : Finset ι} {R : Finset J} {I : J → Finset ι} {v : J → ι → ℝ}
    (h : Supp T R I v) {j : J} (hj : j ∈ R) {R'' : Finset J} (hR : R'' ⊆ R) (hjR : j ∉ R'')
    (gam : ℝ) (z : ι → ℝ) : Wf R'' gam v (Graupel.Rejection.Abstract.flip (fI (I j)) z) = Wf R'' gam v z := by
  refine Finset.prod_congr rfl fun j' hj' => ?_
  have hne : j' ≠ j := fun e => hjR (e ▸ hj')
  rw [wl_flip_off (h.off (hR hj') hj hne)]

omit [Fintype ι] in
lemma merge_sub {T : Finset ι} {v : ι → ℝ} (hv : ∀ a, a ∉ T → v a = 0) (y z : ι → ℝ) :
    merge T y (z - v) = merge T y z - v := by
  funext a; simp only [merge, Pi.sub_apply]; split_ifs with h
  · rfl
  · simp [hv a h]

omit [Fintype ι] in
lemma merge_flip {T I : Finset ι} (hIT : I ⊆ T) (y z : ι → ℝ) :
    merge T y (Graupel.Rejection.Abstract.flip (fI I) z) = Graupel.Rejection.Abstract.flip (fI I) (merge T y z) := by
  funext a
  simp only [merge, flip_fI_apply]
  by_cases ha : a ∈ I
  · simp [ha, hIT ha]
  · simp [ha]

lemma wl_merge {T : Finset ι} {v : ι → ℝ} (hv : ∀ a, a ∉ T → v a = 0) (y z : ι → ℝ) :
    wl v (merge T y z) = wl v z := by
  unfold wl
  have : merge T y z ⬝ᵥ v = z ⬝ᵥ v := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [merge]; split_ifs with h
    · rfl
    · simp [hv a h]
  rw [this]

lemma measurable_merge (T : Finset ι) (y : ι → ℝ) : Measurable (merge T y) := by
  refine Measurable.of_eval fun a => ?_
  simp only [merge]; split_ifs
  · exact measurable_pi_apply a
  · exact measurable_const

lemma mg_wl {T : Finset ι} {v : ι → ℝ} (hv : ∀ a, a ∉ T → v a = 0) {Φ : (ι → ℝ) → ℝ}
    (hΦ : Measurable Φ) (y : ι → ℝ) :
    mg T (fun z => wl v z * Φ z) y = mg T (fun z => Φ (z - v)) y := by
  unfold mg
  simp only [wl_merge hv, wl_eq_lr]
  rw [LpShift.integral_lr_mul (-v) (g := fun z => Φ (merge T y z)) (hΦ.comp (measurable_merge T y))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [Function.comp, ← sub_eq_add_neg, merge_sub hv]

lemma mg_flip (hW : WickS ι) {T I : Finset ι} (hIT : I ⊆ T) {G : (ι → ℝ) → ℝ} (hG : Measurable G)
    (y : ι → ℝ) : mg T (fun z => G (Graupel.Rejection.Abstract.flip (fI I) z)) y = mg T G y := by
  unfold mg
  have hmp := hW.flip_inv (fI I)
  simp only [← merge_flip hIT]
  rw [← integral_map (f := fun z => G (merge T y z)) hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact (hG.comp (measurable_merge T y)).aestronglyMeasurable), hmp.map_eq]

theorem step_ae (hW : WickS ι) {T : Finset ι} {R : Finset J} {I : J → Finset ι}
    {v : J → ι → ℝ} (h : Supp T R I v) {j : J} (hj : j ∈ R) {R'' : Finset J} (hR : R'' ⊆ R)
    (hjR : j ∉ R'') (gam : ℝ) {q : MP ι} (hq : FEven (I j) (wick q)) :
    mg T (fun z => (1 + gam * (1 - wl (v j) z)) * (Wf R'' gam v z * wick q z)) =ᵐ[gaussian ι]
      mg T (fun z => Wf R'' gam v z * wick (q - gam • sd (v j) q) z) := by
  set Ψ := Wf R'' gam v
  have hΨ := allMom_Wf (ι := ι) R'' gam v
  have hΨm := measurable_Wf (ι := ι) R'' gam v
  have hf := allMom_wick hW q
  have hvT : ∀ a, a ∉ T → v j a = 0 := fun a ha => h.supp j hj a fun ha' => ha (h.sub j hj ha')
  have hw : AllMom (gaussian ι) (wl (v j)) := by
    have : wl (v j) = lr (-v j) := funext fun z => wl_eq_lr _ z
    rw [this]; exact LpShift.allMom_lr _
  have hfp := allMom_wick hW (transl (v j) q)
  have hfm := allMom_wick hW (transl (-v j) q)
  have hΨs : ∀ z, Ψ (z - v j) = Ψ z := Wf_sub_off h hj hR hjR gam
  have hΨf : ∀ z, Ψ (Graupel.Rejection.Abstract.flip (fI (I j)) z) = Ψ z := Wf_flip_off h hj hR hjR gam
  have i1 : Integrable (fun z => Ψ z * wick q z) (gaussian ι) := (hΨ.mul hf).integrable
  have i2 : Integrable (fun z => wl (v j) z * (Ψ z * wick q z)) (gaussian ι) := (hw.mul (hΨ.mul hf)).integrable
  have i3 : Integrable (fun z => Ψ z * wick (transl (v j) q) z) (gaussian ι) := (hΨ.mul hfp).integrable
  have i4 : Integrable (fun z => Ψ z * wick (transl (-v j) q) z) (gaussian ι) := (hΨ.mul hfm).integrable
  have hshift : ∀ y, mg T (fun z => wl (v j) z * (Ψ z * wick q z)) y =
      mg T (fun z => Ψ z * wick (transl (-v j) q) z) y := by
    intro y
    rw [mg_wl (Φ := fun z => Ψ z * wick q z) hvT (hΨm.mul (hW.cont q).measurable)]
    congr 1; funext z
    rw [hΨs, hW.transl, sub_eq_add_neg]
  have hflip : ∀ y, mg T (fun z => Ψ z * wick (transl (-v j) q) z) y =
      mg T (fun z => Ψ z * wick (transl (v j) q) z) y := by
    intro y
    rw [← mg_flip hW (h.sub j hj) (G := fun z => Ψ z * wick (transl (v j) q) z)
      (hΨm.mul (hW.cont _).measurable)]
    congr 1; funext z
    rw [hΨf, hW.transl, hW.transl]
    congr 1
    rw [← hq (z + -v j), flip_add, flip_on (v := -v j) fun a ha => by simp [h.supp j hj a ha]]
    simp
  have eL : (fun z => (1 + gam * (1 - wl (v j) z)) * (Ψ z * wick q z)) =
      fun z => (1 + gam) * (Ψ z * wick q z) - gam * (wl (v j) z * (Ψ z * wick q z)) := by
    funext z; ring
  have eR : (fun z => Ψ z * wick (q - gam • sd (v j) q) z) =
      fun z => (1 + gam) * (Ψ z * wick q z) -
        (gam / 2 * (Ψ z * wick (transl (v j) q) z) + gam / 2 * (Ψ z * wick (transl (-v j) q) z)) := by
    funext z; rw [wick_step hW, hW.transl, hW.transl]; ring
  have hshift' : ∀ y, marg T (fun z => wl (v j) z * (Ψ z * wick q z)) y =
      marg T (fun z => Ψ z * wick (transl (-v j) q) z) y := by
    intro y; rw [← mg_eq_marg, ← mg_eq_marg]; exact hshift y
  have hflip' : ∀ y, marg T (fun z => Ψ z * wick (transl (-v j) q) z) y =
      marg T (fun z => Ψ z * wick (transl (v j) q) z) y := by
    intro y; rw [← mg_eq_marg, ← mg_eq_marg]; exact hflip y
  rw [eL, eR, mg_eq_marg, mg_eq_marg]
  have j1 : Integrable (fun z => (1 + gam) * (Ψ z * wick q z)) (gaussian ι) := i1.const_mul _
  have j2 : Integrable (fun z => gam * (wl (v j) z * (Ψ z * wick q z))) (gaussian ι) := i2.const_mul _
  have j3 : Integrable (fun z => gam / 2 * (Ψ z * wick (transl (v j) q) z)) (gaussian ι) := i3.const_mul _
  have j4 : Integrable (fun z => gam / 2 * (Ψ z * wick (transl (-v j) q) z)) (gaussian ι) := i4.const_mul _
  have j34 : Integrable (fun z => gam / 2 * (Ψ z * wick (transl (v j) q) z) +
      gam / 2 * (Ψ z * wick (transl (-v j) q) z)) (gaussian ι) := j3.add j4
  have aL := marg_sub T j1 j2
  have aR := marg_sub T j1 j34
  have aR2 := marg_add T j3 j4
  filter_upwards [aL, aR, aR2] with y hL hR2 hR3
  rw [hL, hR2, hR3]
  simp only [marg_const_mul]
  rw [hshift' y, hflip' y]
  ring

end Mldsa.LawG.Chi
