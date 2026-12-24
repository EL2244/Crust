import Moulin.Proof.Renyi.ChaosGrad
import Moulin.Proof.Renyi.ChaosWick1

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped Nat

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Renyi.Ad.XiP

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma He_zero' (x : ℝ) : He 0 x = 1 := by simp [He]

noncomputable def res (κ : (ι →₀ ℕ) → ℝ) (T : Finset ι) (p : MP ι) : MP ι :=
  ∑ m ∈ p.support, monomial (m.filter (· ∈ T)) (p.coeff m * κ m)

lemma res_eq (κ : (ι →₀ ℕ) → ℝ) (T : Finset ι) (p : MP ι) :
    res κ T p = ∑ m ∈ p.support, monomial (m.filter (· ∈ T)) (p.coeff m * κ m) := rfl

lemma res_eq_of_subset (κ : (ι →₀ ℕ) → ℝ) (T : Finset ι) {p : MP ι} {s : Finset (ι →₀ ℕ)}
    (hs : p.support ⊆ s) :
    res κ T p = ∑ m ∈ s, monomial (m.filter (· ∈ T)) (p.coeff m * κ m) :=
  Finset.sum_subset hs fun m _ hm => by rw [notMem_support_iff.1 hm, zero_mul, monomial_zero]

lemma res_monomial (κ : (ι →₀ ℕ) → ℝ) (T : Finset ι) (m : ι →₀ ℕ) (c : ℝ) :
    res κ T (monomial m c) = monomial (m.filter (· ∈ T)) (c * κ m) := by
  rw [res_eq_of_subset κ T support_monomial_subset, Finset.sum_singleton, coeff_monomial, if_pos rfl]

lemma res_add (κ : (ι →₀ ℕ) → ℝ) (T : Finset ι) (p q : MP ι) :
    res κ T (p + q) = res κ T p + res κ T q := by
  have h1 : (p + q).support ⊆ p.support ∪ q.support := support_add
  rw [res_eq_of_subset κ T h1, res_eq_of_subset κ T (Finset.subset_union_left (s₂ := q.support)),
    res_eq_of_subset κ T (Finset.subset_union_right (s₁ := p.support)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_add, add_mul, map_add]

lemma wv_filter (z : ι → ℝ) (m : ι →₀ ℕ) (T : Finset ι) :
    Wick.wv z (m.filter (· ∈ T)) = ∏ i ∈ T, He (m i) (z i) := by
  unfold Wick.wv
  rw [← Finset.prod_filter_mul_prod_filter_not univ (· ∈ T)]
  have h1 : ∏ i ∈ univ.filter (· ∉ T), He ((m.filter (· ∈ T)) i) (z i) = 1 :=
    Finset.prod_eq_one fun i hi => by
      rw [Finsupp.filter_apply, if_neg (mem_filter.1 hi).2, He_zero']
  rw [h1, mul_one, Finset.filter_mem_eq_inter, univ_inter]
  exact Finset.prod_congr rfl fun i hi => by rw [Finsupp.filter_apply, if_pos hi]

lemma wick_res (κ : (ι →₀ ℕ) → ℝ) (T : Finset ι) (p : MP ι) (z : ι → ℝ) :
    wick (res κ T p) z = ∑ m ∈ p.support, p.coeff m * κ m * ∏ i ∈ T, He (m i) (z i) := by
  rw [res_eq, Wick.wick_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Wick.wick_monomial, wv_filter]

def Off (κ : (ι →₀ ℕ) → ℝ) (T : Finset ι) : Prop :=
  ∀ m m' : ι →₀ ℕ, (∀ i, i ∉ T → m i = m' i) → κ m = κ m'

lemma res_pderiv {κ : (ι →₀ ℕ) → ℝ} {T : Finset ι} (hκ : Off κ T) {a : ι} (ha : a ∈ T) (p : MP ι) :
    res κ T (pderiv a p) = pderiv a (res κ T p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [pderiv_monomial, res_monomial, res_monomial, pderiv_monomial]
    have e1 : (m - Finsupp.single a 1).filter (· ∈ T) = m.filter (· ∈ T) - Finsupp.single a 1 := by
      ext i
      simp only [Finsupp.filter_apply, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
      by_cases hi : i ∈ T
      · simp [hi]
      · have : a ≠ i := fun e => hi (e ▸ ha)
        simp [hi, this]
    have e2 : κ (m - Finsupp.single a 1) = κ m := hκ _ _ fun i hi => by
      have : a ≠ i := fun e => hi (e ▸ ha)
      simp [Finsupp.single_apply, this]
    rw [e1, e2, Finsupp.filter_apply, if_pos ha]
    congr 1; ring
  | add p q hp hq => rw [map_add, res_add, res_add, hp, hq, map_add]

lemma lin_sw_eq (a b : ι) : (lin (Grad.sw a b) : MP ι →ₐ[ℝ] MP ι) = rename (Equiv.swap a b) := by
  refine MvPolynomial.algHom_ext fun i => ?_
  rw [rename_X, Grad.lin_X, Finset.sum_eq_single (Equiv.swap a b i)]
  · simp [Grad.sw]
  · intro j _ hj; simp [Grad.sw, hj]
  · simp

lemma mapDomain_swap_apply (a b : ι) (m : ι →₀ ℕ) (i : ι) :
    (m.mapDomain (Equiv.swap a b)) i = m (Equiv.swap a b i) := by
  conv_lhs => rw [← Equiv.swap_apply_self a b i]
  exact Finsupp.mapDomain_apply_of_injective (Equiv.swap a b).injective m _

lemma res_lin_sw {κ : (ι →₀ ℕ) → ℝ} {T : Finset ι} (hκ : Off κ T) {a b : ι} (ha : a ∈ T)
    (hb : b ∈ T) (p : MP ι) : lin (Grad.sw a b) (res κ T p) = res κ T (lin (Grad.sw a b) p) := by
  rw [lin_sw_eq]
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [res_monomial, rename_monomial, rename_monomial, res_monomial]
    have hT : ∀ i, Equiv.swap a b i ∈ T ↔ i ∈ T := fun i => by
      by_cases h1 : i = a
      · subst h1; simp [ha, hb]
      · by_cases h2 : i = b
        · subst h2; simp [ha, hb]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have e1 : (m.filter (· ∈ T)).mapDomain (Equiv.swap a b) =
        (m.mapDomain (Equiv.swap a b)).filter (· ∈ T) := by
      ext i
      rw [mapDomain_swap_apply, Finsupp.filter_apply, Finsupp.filter_apply, mapDomain_swap_apply]
      by_cases hi : i ∈ T
      · rw [if_pos ((hT i).2 hi), if_pos hi]
      · rw [if_neg (fun h => hi ((hT i).1 h)), if_neg hi]
    have e2 : κ (m.mapDomain (Equiv.swap a b)) = κ m := hκ _ _ fun i hi => by
      have h1 : i ≠ a := fun e => hi (e ▸ ha)
      have h2 : i ≠ b := fun e => hi (e ▸ hb)
      rw [mapDomain_swap_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [e1, e2]
  | add p q hp hq => rw [res_add, map_add, map_add, res_add, hp, hq]

lemma support_res (κ : (ι →₀ ℕ) → ℝ) (T : Finset ι) (p : MP ι) :
    (res κ T p).support ⊆ p.support.image fun m => m.filter (· ∈ T) := by
  rw [res_eq]
  refine (MvPolynomial.support_sum).trans ?_
  intro n hn
  obtain ⟨m, hm, hn⟩ := Finset.mem_biUnion.1 hn
  exact Finset.mem_image.2 ⟨m, hm, (Finset.mem_singleton.1 (support_monomial_subset hn)).symm⟩

lemma Dg_of_totalDegree {k : ℕ} {q : MP ι} (h : q.totalDegree ≤ k) : Dg k q := by
  refine ⟨fun j => homogeneousComponent j q, fun j => homogeneousComponent_isHomogeneous j q, ?_⟩
  conv_lhs => rw [← sum_homogeneousComponent q]
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ h)]
  rw [Finset.sum_eq_zero (s := Ico _ _) fun j hj => homogeneousComponent_eq_zero _ _
    (by have := (Finset.mem_Ico.1 hj).1; omega), add_zero]

lemma totalDegree_res (κ : (ι →₀ ℕ) → ℝ) (T : Finset ι) (p : MP ι) :
    (res κ T p).totalDegree ≤ p.totalDegree := by
  rw [res_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hm)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finsupp.filter_apply]; split_ifs <;> simp

def EvI (I : Finset ι) (q : MP ι) : Prop := ∀ m ∈ q.support, Even (∑ i ∈ I, m i)
def OdI (I : Finset ι) (q : MP ι) : Prop := ∀ m ∈ q.support, Odd (∑ i ∈ I, m i)
def AllEv (I : Finset ι) (q : MP ι) : Prop := ∀ m ∈ q.support, ∀ i ∈ I, Even (m i)

lemma AllEv.evI {I : Finset ι} {q : MP ι} (h : AllEv I q) : EvI I q := fun m hm =>
  Finset.even_sum _ fun i hi => h m hm i hi

lemma fis_evI_odI {I : Finset ι} {p q : MP ι} (hp : EvI I p) (hq : OdI I q) : fis p q = 0 := by
  unfold fis
  refine Finset.sum_eq_zero fun m hm => ?_
  have : q.coeff m = 0 := by
    by_contra h
    exact (Nat.not_even_iff_odd.2 (hq m (mem_support_iff.2 h))) (hp m hm)
  rw [this, mul_zero]

section closure
variable {I : Finset ι}

lemma EvI.zero : EvI I (0 : MP ι) := fun m hm => by simp at hm
lemma OdI.zero : OdI I (0 : MP ι) := fun m hm => by simp at hm
lemma EvI.add {p q : MP ι} (hp : EvI I p) (hq : EvI I q) : EvI I (p + q) := fun m hm => by
  rcases Finset.mem_union.1 (support_add hm) with h | h
  exacts [hp m h, hq m h]
lemma OdI.add {p q : MP ι} (hp : OdI I p) (hq : OdI I q) : OdI I (p + q) := fun m hm => by
  rcases Finset.mem_union.1 (support_add hm) with h | h
  exacts [hp m h, hq m h]
lemma EvI.smul {p : MP ι} (c : ℝ) (hp : EvI I p) : EvI I (c • p) := fun m hm => hp m (support_smul hm)
lemma OdI.smul {p : MP ι} (c : ℝ) (hp : OdI I p) : OdI I (c • p) := fun m hm => hp m (support_smul hm)
lemma EvI.neg {p : MP ι} (hp : EvI I p) : EvI I (-p) := by
  have := hp.smul (-1); simpa using this
lemma EvI.sub {p q : MP ι} (hp : EvI I p) (hq : EvI I q) : EvI I (p - q) := by
  rw [sub_eq_add_neg]; exact hp.add hq.neg
lemma EvI.sum {α : Type} (s : Finset α) (f : α → MP ι) (h : ∀ a ∈ s, EvI I (f a)) :
    EvI I (∑ a ∈ s, f a) := Finset.sum_induction f (EvI I) (fun _ _ => EvI.add) EvI.zero h
lemma OdI.sum {α : Type} (s : Finset α) (f : α → MP ι) (h : ∀ a ∈ s, OdI I (f a)) :
    OdI I (∑ a ∈ s, f a) := Finset.sum_induction f (OdI I) (fun _ _ => OdI.add) OdI.zero h

lemma sum_add_single (m : ι →₀ ℕ) (i : ι) :
    ∑ j ∈ I, (m + Finsupp.single i 1 : ι →₀ ℕ) j = ∑ j ∈ I, m j + if i ∈ I then 1 else 0 := by
  simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply]
  congr 1
  rw [Finset.sum_ite_eq]

lemma mem_support_pderiv {i : ι} {q : MP ι} {m : ι →₀ ℕ} (h : m ∈ (pderiv i q).support) :
    m + Finsupp.single i 1 ∈ q.support := by
  rw [mem_support_iff, coeff_pderiv] at h
  rw [mem_support_iff]
  intro h'
  rw [h', zero_mul] at h
  exact h rfl

lemma EvI.pderiv_mem {i : ι} (hi : i ∈ I) {q : MP ι} (hq : EvI I q) : OdI I (pderiv i q) := by
  intro m hm
  have := hq _ (mem_support_pderiv hm)
  rw [sum_add_single, if_pos hi] at this
  exact Nat.not_even_iff_odd.1 (Nat.even_add_one.1 this)
lemma OdI.pderiv_mem {i : ι} (hi : i ∈ I) {q : MP ι} (hq : OdI I q) : EvI I (pderiv i q) := by
  intro m hm
  have := hq _ (mem_support_pderiv hm)
  rw [sum_add_single, if_pos hi] at this
  exact Nat.not_odd_iff_even.1 (Nat.odd_add_one.1 this)

lemma dv_supp {v : ι → ℝ} (hv : ∀ i, i ∉ I → v i = 0) (q : MP ι) :
    dv v q = ∑ i ∈ I, v i • pderiv i q := by
  rw [dv_apply, ← Finset.sum_subset (Finset.subset_univ I) fun i _ hi => by rw [hv i hi, zero_smul]]

lemma EvI.dv {v : ι → ℝ} (hv : ∀ i, i ∉ I → v i = 0) {q : MP ι} (hq : EvI I q) : OdI I (Renyi.dv v q) := by
  rw [dv_supp hv]; exact OdI.sum _ _ fun i hi => (hq.pderiv_mem hi).smul _
lemma OdI.dv {v : ι → ℝ} (hv : ∀ i, i ∉ I → v i = 0) {q : MP ι} (hq : OdI I q) : EvI I (Renyi.dv v q) := by
  rw [dv_supp hv]; exact EvI.sum _ _ fun i hi => (hq.pderiv_mem hi).smul _

lemma EvI.dvn {v : ι → ℝ} (hv : ∀ i, i ∉ I → v i = 0) {q : MP ι} (hq : EvI I q) :
    ∀ j, (Even j → EvI I (Renyi.dvn v j q)) ∧ (Odd j → OdI I (Renyi.dvn v j q))
  | 0 => ⟨fun _ => by simpa [dvn_zero] using hq, fun h => absurd h (by decide)⟩
  | j + 1 => by
    obtain ⟨h1, h2⟩ := EvI.dvn hv hq j
    rw [dvn_succ]
    refine ⟨fun he => ?_, fun ho => ?_⟩
    · exact OdI.dv hv (h2 (Nat.even_add_one.1 he |> Nat.not_even_iff_odd.1))
    · exact EvI.dv hv (h1 (Nat.odd_add_one.1 ho |> Nat.not_odd_iff_even.1))

end closure

end Moulin.Proof.Renyi.Ad.XiP
