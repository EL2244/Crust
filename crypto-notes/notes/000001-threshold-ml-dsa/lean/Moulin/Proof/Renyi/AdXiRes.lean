import Moulin.Proof.Renyi.AdPrimA
import Moulin.Proof.Renyi.AdXiPoly
import Moulin.Proof.Renyi.Chaos

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped Nat

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Renyi.Ad.XiP

open Moulin.Proof.Renyi.Ad.TameP Moulin.Proof.Renyi.Ad.MgP Moulin.Proof.Renyi.Ad.Upd Moulin.Proof.Renyi.Ad.PrimP

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type}
variable {Y : Layout ι J}

noncomputable def kap (Y : Layout ι J) (d : Dst J V) (Wt : (ι → ℝ) → ℝ) (u y : ι → ℝ)
    (m : ι →₀ ℕ) : ℝ :=
  (∏ i ∈ AccC Y d, He (m i) (y i - u i)) * ∫ z, Wt z * ∏ i ∈ RejC Y d, He (m i) (z i) ∂(γ ι)

lemma acc_not_unt {d : Dst J V} {i : ι} (h : i ∈ AccC Y d) : i ∉ Unt Y d := by
  simp only [Unt, mem_compl, mem_union, not_or, not_and, not_not]; intro h'; exact absurd h h'
lemma rej_not_unt {d : Dst J V} {i : ι} (h : i ∈ RejC Y d) : i ∉ Unt Y d := by
  simp only [Unt, mem_compl, mem_union, not_or, not_and, not_not]; intro _; exact h

lemma acc_not_rej {d : Dst J V} {i : ι} (h : i ∈ AccC Y d) : i ∉ RejC Y d := by
  intro h'
  rw [mem_accC] at h; rw [mem_rejC] at h'
  obtain ⟨j, a1, a2⟩ := h; obtain ⟨j', b1, b2⟩ := h'
  by_cases hj : j' = j
  · subst hj
    rcases hd : d j' with _ | ⟨a, _ | _⟩ <;> simp [hd, isAcc, isRej] at a1 b1
  · exact disj_I_of_ne hj a2 b2

lemma kap_off (d : Dst J V) (Wt : (ι → ℝ) → ℝ) (u y : ι → ℝ) : Off (kap Y d Wt u y) (Unt Y d) := by
  intro m m' h
  unfold kap
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by rw [h i (acc_not_unt hi)]
  · congr 1; funext z; congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [h i (rej_not_unt hi)]

lemma mem_unt {d : Dst J V} {i : ι} : i ∈ Unt Y d ↔ i ∉ AccC Y d ∧ i ∉ RejC Y d := by
  simp [Unt]

lemma wv_split (d : Dst J V) {u : ι → ℝ} (hu : ∀ i, i ∉ AccC Y d → u i = 0) (m : ι →₀ ℕ)
    (y z z' : ι → ℝ) :
    Wick.wv (merge (RejC Y d) (merge (Unt Y d) y z) z' - u) m =
      (∏ i ∈ AccC Y d, He (m i) (y i - u i)) *
        ((∏ i ∈ Unt Y d, He (m i) (z i)) * ∏ i ∈ RejC Y d, He (m i) (z' i)) := by
  unfold Wick.wv
  have key : ∀ i, He (m i) ((merge (RejC Y d) (merge (Unt Y d) y z) z' - u) i) =
      (if i ∈ AccC Y d then He (m i) (y i - u i) else 1) *
        ((if i ∈ Unt Y d then He (m i) (z i) else 1) *
          (if i ∈ RejC Y d then He (m i) (z' i) else 1)) := by
    intro i
    simp only [Pi.sub_apply, merge]
    by_cases hr : i ∈ RejC Y d
    · have h1 : i ∉ AccC Y d := fun h => acc_not_rej h hr
      have h2 : i ∉ Unt Y d := rej_not_unt hr
      simp [hr, h1, h2, hu i h1]
    · by_cases hn : i ∈ Unt Y d
      · have h1 : i ∉ AccC Y d := fun h => acc_not_unt h hn
        simp [hr, hn, h1, hu i h1]
      · have h1 : i ∈ AccC Y d := by
          by_contra h; exact hn (mem_unt.2 ⟨h, hr⟩)
        simp [hr, hn, h1]
  rw [Finset.prod_congr rfl fun i _ => key i, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_ite_mem, Finset.prod_ite_mem, Finset.prod_ite_mem, univ_inter, univ_inter, univ_inter]

theorem mg_res (d : Dst J V) {Wt : (ι → ℝ) → ℝ} (hWt : Tame Wt) (hdep : Dep (RejC Y d) Wt)
    {u : ι → ℝ} (hu : ∀ i, i ∉ AccC Y d → u i = 0) (p : MP ι) (y z : ι → ℝ) :
    mg (RejC Y d) (fun x => Wt x * wick p (x - u)) (merge (Unt Y d) y z) =
      wick (res (kap Y d Wt u y) (Unt Y d) p) z := by
  unfold mg
  rw [wick_res]
  have e : ∀ z', Wt (merge (RejC Y d) (merge (Unt Y d) y z) z') *
      wick p (merge (RejC Y d) (merge (Unt Y d) y z) z' - u) =
      ∑ m ∈ p.support, (p.coeff m * (∏ i ∈ AccC Y d, He (m i) (y i - u i)) *
        ∏ i ∈ Unt Y d, He (m i) (z i)) * (Wt z' * ∏ i ∈ RejC Y d, He (m i) (z' i)) := by
    intro z'
    have hw : Wt (merge (RejC Y d) (merge (Unt Y d) y z) z') = Wt z' :=
      hdep _ _ fun a ha => by simp [merge, ha]
    rw [hw, Wick.wick_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [wv_split d hu]; ring
  simp only [e]
  rw [integral_finsetSum _ fun m _ =>
    ((hWt.mul (Tame.prod _ fun i _ => tame_He (m i) i)).integrable).const_mul _]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_const_mul]
  unfold kap; ring

noncomputable def qP (ρ Smax gb : ℝ) (A : Acts Y V) (s : St ι J V) (p : MP ι) : MP ι :=
  res (kap Y s.1 (WD ρ Smax gb A s.1) (uD ρ A s.1) s.2) (Unt Y s.1) p
noncomputable def qQ (Y : Layout ι J) (s : St ι J V) (p : MP ι) : MP ι :=
  res (kap Y s.1 (fun _ => 1) 0 s.2) (Unt Y s.1) p

theorem TP_res (ρ Smax gb : ℝ) (A : Acts Y V) (s : St ι J V) (p : MP ι) (z : ι → ℝ) :
    TP ρ Smax gb A s.1 (wick p) (merge (Unt Y s.1) s.2 z) = wick (qP ρ Smax gb A s p) z := by
  unfold TP qP
  exact mg_res s.1 (tame_WD ρ Smax gb A s.1) (dep_WD ρ Smax gb A s.1)
    (fun i hi => uD_supp ρ A s.1 hi) p s.2 z

theorem TQ_res (s : St ι J V) (p : MP ι) (z : ι → ℝ) :
    TQ Y s.1 (wick p) (merge (Unt Y s.1) s.2 z) = wick (qQ Y s p) z := by
  have e : TQ Y s.1 (wick p) = mg (RejC Y s.1) (fun x => (fun _ => (1 : ℝ)) x * wick p (x - 0)) := by
    unfold TQ; congr 1; funext x; simp
  rw [e]
  exact mg_res s.1 (Tame.const 1) (fun _ _ _ => rfl) (fun _ _ => rfl) p s.2 z

lemma off_P (ρ Smax gb : ℝ) (A : Acts Y V) (s : St ι J V) :
    Off (kap Y s.1 (WD ρ Smax gb A s.1) (uD ρ A s.1) s.2) (Unt Y s.1) := kap_off _ _ _ _

lemma allEv_res {κ : (ι →₀ ℕ) → ℝ} {T I : Finset ι} (hIT : I ⊆ T) {p : MP ι} (hp : AllEv I p) :
    AllEv I (res κ T p) := by
  intro n hn i hi
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 (support_res κ T p hn)
  rw [Finsupp.filter_apply, if_pos (hIT hi)]
  exact hp m hm i hi

lemma allEv_FP (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (k : ℕ) : AllEv univ (FP d U 1 k) := by
  intro m hm i _
  rw [mem_support_iff, FP, alg.coeff_piP] at hm
  split_ifs at hm with h
  · exact h i
  · exact absurd rfl hm

lemma allEv_pderiv {I : Finset ι} {a : ι} (ha : a ∉ I) {p : MP ι} (hp : AllEv I p) :
    AllEv I (pderiv a p) := by
  intro m hm i hi
  have := hp _ (mem_support_pderiv hm) i hi
  have hne : a ≠ i := fun e => ha (e ▸ hi)
  simpa [Finsupp.single_apply, hne] using this

lemma Dg_res (κ : (ι →₀ ℕ) → ℝ) (T : Finset ι) {k : ℕ} {p : MP ι} (hp : p.totalDegree ≤ k) :
    Dg k (res κ T p) := Dg_of_totalDegree ((totalDegree_res κ T p).trans hp)

lemma totalDegree_FP (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (k : ℕ) : (FP d U 1 k).totalDegree ≤ k := by
  have h := (l2S0 ι).FP_hom d U 1 k
  by_cases h0 : FP d U 1 k = 0
  · rw [h0, totalDegree_zero]; exact Nat.zero_le _
  · exact (h.totalDegree h0).le

lemma totalDegree_pderiv_FP (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (k : ℕ) (a : ι) :
    (pderiv a (FP d U 1 k)).totalDegree ≤ k := by
  have h := alg.dv_hom (Pi.single a 1) k _ ((l2S0 ι).FP_hom d U 1 k)
  rw [alg.dv_single] at h
  by_cases h0 : pderiv a (FP d U 1 k) = 0
  · rw [h0, totalDegree_zero]; exact Nat.zero_le _
  · rw [h.totalDegree h0]; omega

lemma sym_FP (d : ℕ → ℝ) {U : Matrix ι ι ℝ} (hU : Flat U) (k : ℕ) (a b : ι) :
    lin (Grad.sw a b) (FP d U 1 k) = FP d U 1 k := Grad.FP_sym alg d hU k a b

end Moulin.Proof.Renyi.Ad.XiP
