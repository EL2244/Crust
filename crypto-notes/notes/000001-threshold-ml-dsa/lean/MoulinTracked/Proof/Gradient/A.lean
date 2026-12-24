import Moulin.Proof.Renyi.AdXiPoly
import Moulin.Proof.Renyi.ChaosAlg

open MeasureTheory Matrix Finset MvPolynomial
open scoped Nat

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Chaos.Ph2Hol

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad.XiP

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def degI (I : Finset ι) (m : ι →₀ ℕ) : ℕ := ∑ i ∈ I, m i

def DI (I : Finset ι) (d : ℕ) (q : MP ι) : Prop := ∀ m ∈ q.support, degI I m = d

noncomputable def cI (I : Finset ι) (d : ℕ) (q : MP ι) : MP ι :=
  ∑ m ∈ q.support.filter (fun m => degI I m = d), monomial m (q.coeff m)

noncomputable def Dl (I : Finset ι) (c : ℝ) : MP ι →ₐ[ℝ] MP ι :=
  lin (diagonal fun i => if i ∈ I then c else 1)

lemma coeff_cI (I : Finset ι) (d : ℕ) (q : MP ι) (m : ι →₀ ℕ) :
    (cI I d q).coeff m = if degI I m = d then q.coeff m else 0 := by
  unfold cI
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_filter, mem_support_iff]
  by_cases h : degI I m = d <;> by_cases h0 : q.coeff m = 0 <;> simp [h, h0]

lemma degI_le {I : Finset ι} {q : MP ι} {m : ι →₀ ℕ} (hm : m ∈ q.support) : degI I m ≤ q.totalDegree := by
  unfold degI
  calc ∑ i ∈ I, m i ≤ ∑ i, m i := Finset.sum_le_sum_of_subset (Finset.subset_univ I)
    _ = m.sum (fun _ e => e) := by rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    _ ≤ q.totalDegree := le_totalDegree hm

lemma sum_cI (I : Finset ι) (q : MP ι) {M : ℕ} (hM : q.totalDegree ≤ M) :
    ∑ d ∈ range (M + 1), cI I d q = q := by
  ext m
  rw [coeff_sum]
  simp only [coeff_cI]
  rw [Finset.sum_ite_eq]
  rcases eq_or_ne (q.coeff m) 0 with h0 | h0
  · simp [h0]
  · rw [if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le ((degI_le (mem_support_iff.2 h0)).trans hM)))]

lemma DI_cI (I : Finset ι) (d : ℕ) (q : MP ι) : DI I d (cI I d q) := by
  intro m hm
  rw [mem_support_iff, coeff_cI] at hm
  by_contra h
  exact hm (if_neg h)

lemma cI_of_DI {I : Finset ι} {d e : ℕ} {r : MP ι} (hr : DI I e r) :
    cI I d r = if e = d then r else 0 := by
  ext m
  rw [coeff_cI]
  by_cases hm : r.coeff m = 0
  · split_ifs <;> simp [hm]
  · have h := hr m (mem_support_iff.2 hm)
    by_cases hd : e = d
    · subst hd; rw [if_pos h, if_pos rfl]
    · rw [if_neg hd, if_neg (by omega)]; simp

lemma cI_add (I : Finset ι) (d : ℕ) (p q : MP ι) : cI I d (p + q) = cI I d p + cI I d q := by
  ext m; simp only [MvPolynomial.coeff_add, coeff_cI]; split_ifs <;> simp

lemma cI_smul (I : Finset ι) (d : ℕ) (c : ℝ) (p : MP ι) : cI I d (c • p) = c • cI I d p := by
  ext m; simp only [coeff_smul, coeff_cI, smul_eq_mul]; split_ifs <;> simp

lemma cI_sum {α : Type} (I : Finset ι) (d : ℕ) (s : Finset α) (f : α → MP ι) :
    cI I d (∑ a ∈ s, f a) = ∑ a ∈ s, cI I d (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext m; simp [coeff_cI]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cI_add, ih]

lemma DI.zero (I : Finset ι) (d : ℕ) : DI I d (0 : MP ι) := fun m hm => by simp at hm

lemma DI.add {I : Finset ι} {d : ℕ} {p q : MP ι} (hp : DI I d p) (hq : DI I d q) : DI I d (p + q) := by
  intro m hm
  rcases Finset.mem_union.1 (support_add hm) with h | h
  · exact hp m h
  · exact hq m h

lemma DI.smul {I : Finset ι} {d : ℕ} {p : MP ι} (hp : DI I d p) (c : ℝ) : DI I d (c • p) :=
  fun m hm => hp m (support_smul hm)

lemma DI.sum {α : Type} {I : Finset ι} {d : ℕ} (s : Finset α) (f : α → MP ι) (h : ∀ a ∈ s, DI I d (f a)) :
    DI I d (∑ a ∈ s, f a) := Finset.sum_induction f (DI I d) (fun _ _ => DI.add) (DI.zero I d) h

lemma fis_DI {I : Finset ι} {d d' : ℕ} {r r' : MP ι} (hr : DI I d r) (hr' : DI I d' r') (h : d ≠ d') :
    fis r r' = 0 := by
  unfold fis
  refine Finset.sum_eq_zero fun m hm => ?_
  have : r'.coeff m = 0 := by
    by_contra h'
    exact h ((hr m hm).symm.trans (hr' m (mem_support_iff.2 h')))
  rw [this, mul_zero]

lemma fis_split (I : Finset ι) (q : MP ι) {M : ℕ} (hM : q.totalDegree ≤ M) :
    fis q q = ∑ d ∈ range (M + 1), fis (cI I d q) (cI I d q) := by
  conv_lhs => rw [← sum_cI I q hM]
  exact alg.pyth _ _ fun a _ b _ hab => fis_DI (DI_cI I a q) (DI_cI I b q) hab

lemma Dl_DI {I : Finset ι} {d : ℕ} {r : MP ι} (hr : DI I d r) (c : ℝ) : Dl I c r = c ^ d • r := by
  ext m
  rw [Dl, AlgP.coeff_lin_diag, coeff_smul, smul_eq_mul]
  by_cases h0 : r.coeff m = 0
  · simp [h0]
  · congr 1
    rw [← hr m (mem_support_iff.2 h0)]
    unfold degI
    have e : ∀ i, (if i ∈ I then c else 1) ^ m i = if i ∈ I then c ^ m i else 1 := fun i => by
      split_ifs <;> simp
    simp only [e]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_pow_eq_pow_sum]

lemma fis_Dl (I : Finset ι) (c : ℝ) (q : MP ι) {M : ℕ} (hM : q.totalDegree ≤ M) :
    fis (Dl I c q) (Dl I c q) = ∑ d ∈ range (M + 1), (c ^ 2) ^ d * fis (cI I d q) (cI I d q) := by
  conv_lhs => rw [← sum_cI I q hM]
  rw [map_sum]
  simp only [fun d => Dl_DI (DI_cI I d q) c]
  rw [alg.pyth]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [alg.smul_left, alg.smul_right, ← pow_mul]; ring
  · intro a _ b _ hab
    rw [alg.smul_left, alg.smul_right, fis_DI (DI_cI I a q) (DI_cI I b q) hab]; ring

lemma DI_weighted {I : Finset ι} {d : ℕ} {r : MP ι} (hr : DI I d r) :
    r.IsWeightedHomogeneous (fun i => if i ∈ I then 1 else 0) d := by
  intro m hm
  rw [← hr m (mem_support_iff.2 hm), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  unfold degI
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

lemma euler_DI {I : Finset ι} {d : ℕ} {r : MP ι} (hr : DI I d r) :
    ∑ i ∈ I, X i * pderiv i r = (d : ℝ) • r := by
  have h := (DI_weighted hr).sum_weight_X_mul_pderiv
  rw [← Nat.cast_smul_eq_nsmul ℝ] at h
  rw [← h]
  simp only [ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

lemma euler_fis {I : Finset ι} {d : ℕ} {r : MP ι} (hr : DI I d r) :
    ∑ i ∈ I, fis (pderiv i r) (pderiv i r) = d * fis r r := by
  calc ∑ i ∈ I, fis (pderiv i r) (pderiv i r) = ∑ i ∈ I, fis (X i * pderiv i r) r :=
        Finset.sum_congr rfl fun i _ => by rw [alg.X_mul]
    _ = fis (∑ i ∈ I, X i * pderiv i r) r := (alg.sum_left _ _ _).symm
    _ = d * fis r r := by rw [euler_DI hr, alg.smul_left]

lemma DI_pderiv {I : Finset ι} {d : ℕ} {r : MP ι} (hr : DI I d r) {i : ι} (hi : i ∈ I) :
    DI I (d - 1) (pderiv i r) := by
  intro m hm
  have h := hr _ (mem_support_pderiv hm)
  unfold degI at h ⊢
  rw [sum_add_single (I := I), if_pos hi] at h
  omega

lemma DI_dv {I : Finset ι} {d : ℕ} {r : MP ι} (hr : DI I d r) {v : ι → ℝ} (hv : ∀ i, i ∉ I → v i = 0) :
    DI I (d - 1) (dv v r) := by
  rw [dv_supp hv]
  exact DI.sum _ _ fun i hi => (DI_pderiv hr hi).smul _

lemma fis_dv_DI {I : Finset ι} {d : ℕ} {r : MP ι} (hr : DI I d r) {v : ι → ℝ}
    (hv : ∀ i, i ∉ I → v i = 0) : fis (dv v r) (dv v r) ≤ sqn v * d * fis r r := by
  have h1 : nn (dv v r) ≤ ∑ i ∈ I, |v i| * nn (pderiv i r) := by
    rw [dv_supp hv]
    exact (nn_sum alg _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => nn_smul alg _ _))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq I (fun i => |v i|) (fun i => nn (pderiv i r))
  have h3 : ∑ i ∈ I, |v i| ^ 2 ≤ sqn v := by
    unfold sqn
    simp only [sq_abs]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun i _ _ => sq_nonneg _
  have h4 : ∑ i ∈ I, nn (pderiv i r) ^ 2 = d * fis r r := by
    rw [← euler_fis hr]; exact Finset.sum_congr rfl fun i _ => nn_sq alg _
  have h0 : 0 ≤ ∑ i ∈ I, |v i| * nn (pderiv i r) := Finset.sum_nonneg fun i _ => by
    have := nn_nonneg (pderiv i r); positivity
  have hfr : 0 ≤ (d : ℝ) * fis r r := mul_nonneg (Nat.cast_nonneg d) (alg.nonneg r)
  rw [← nn_sq alg]
  calc nn (dv v r) ^ 2 ≤ (∑ i ∈ I, |v i| * nn (pderiv i r)) ^ 2 := pow_le_pow_left₀ (nn_nonneg _) h1 2
    _ ≤ (∑ i ∈ I, |v i| ^ 2) * ∑ i ∈ I, nn (pderiv i r) ^ 2 := h2
    _ ≤ sqn v * (d * fis r r) := by rw [h4]; exact mul_le_mul_of_nonneg_right h3 hfr
    _ = sqn v * d * fis r r := by ring

lemma DI_dvn {I : Finset ι} {d : ℕ} {r : MP ι} (hr : DI I d r) {v : ι → ℝ} (hv : ∀ i, i ∉ I → v i = 0) :
    ∀ j, DI I (d - j) (dvn v j r)
  | 0 => by simpa [dvn_zero] using hr
  | j + 1 => by
    rw [dvn_succ, show d - (j + 1) = d - j - 1 by omega]
    exact DI_dv (DI_dvn hr hv j) hv

lemma fis_dvn_DI {I : Finset ι} {d : ℕ} {r : MP ι} (hr : DI I d r) {v : ι → ℝ}
    (hv : ∀ i, i ∉ I → v i = 0) :
    ∀ j, fis (dvn v j r) (dvn v j r) ≤ sqn v ^ j * (d.descFactorial j : ℝ) * fis r r
  | 0 => by simp [dvn_zero]
  | j + 1 => by
    rw [dvn_succ]
    refine (fis_dv_DI (DI_dvn hr hv j) hv).trans ?_
    have ih := fis_dvn_DI hr hv j
    have hs := sqn_nonneg v
    rw [Nat.descFactorial_succ, pow_succ]
    push_cast
    have : (0 : ℝ) ≤ ((d - j : ℕ) : ℝ) := Nat.cast_nonneg _
    calc sqn v * ((d - j : ℕ) : ℝ) * fis (dvn v j r) (dvn v j r)
        ≤ sqn v * ((d - j : ℕ) : ℝ) * (sqn v ^ j * (d.descFactorial j : ℝ) * fis r r) := by gcongr
      _ = _ := by ring

lemma fis_eq_zero {p : MP ι} (h : fis p p = 0) : p = 0 := by
  unfold fis at h
  have hpos : ∀ m ∈ p.support, 0 < mfac m * p.coeff m * p.coeff m := fun m hm => by
    have h1 : 0 < mfac m := Finset.prod_pos fun i _ => by positivity
    have h2 : p.coeff m ≠ 0 := mem_support_iff.1 hm
    have : 0 < p.coeff m * p.coeff m := mul_self_pos.2 h2
    nlinarith
  by_contra hp
  obtain ⟨m, hm⟩ := Finset.nonempty_of_ne_empty (mt support_eq_empty.1 hp)
  have := Finset.sum_pos hpos ⟨m, hm⟩
  linarith

lemma dvn_DI_zero {I : Finset ι} {d : ℕ} {r : MP ι} (hr : DI I d r) {v : ι → ℝ}
    (hv : ∀ i, i ∉ I → v i = 0) {j : ℕ} (hj : d < j) : dvn v j r = 0 := by
  apply fis_eq_zero
  have h := fis_dvn_DI hr hv j
  rw [Nat.descFactorial_eq_zero_iff_lt.2 hj, Nat.cast_zero, mul_zero, zero_mul] at h
  exact le_antisymm h (alg.nonneg _)

end MoulinTracked.Proof.Chaos.Ph2Hol
