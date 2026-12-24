import MoulinTracked.Proof.Gradient.B
import Moulin.Proof.Renyi.AdXi

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped Nat

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Chaos.Ph2Hol

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Renyi.Ad.XiP
open Moulin.Proof.Renyi.Ad.TameP Moulin.Proof.Renyi.Ad.Upd Moulin.Proof.Renyi.Ad.PrimP

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type}
variable {Y : Layout ι J}

lemma DI_monomial (F : Finset ι) (m : ι →₀ ℕ) (a : ℝ) : DI F (degI F m) (monomial m a) := by
  intro n hn
  rw [Finset.mem_singleton.1 (support_monomial_subset hn)]

lemma res_Dl {κ : (ι →₀ ℕ) → ℝ} {T F : Finset ι} (hF : F ⊆ T) (c : ℝ) (p : MP ι) :
    res κ T (Dl F c p) = Dl F c (res κ T p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [Dl_DI (DI_monomial F m a), smul_monomial, res_monomial, res_monomial,
      Dl_DI (DI_monomial F _ _), smul_monomial]
    have e : degI F (m.filter (· ∈ T)) = degI F m := by
      unfold degI
      exact Finset.sum_congr rfl fun i hi => by rw [Finsupp.filter_apply, if_pos (hF hi)]
    rw [e, smul_eq_mul, smul_eq_mul]; congr 1; ring
  | add p q hp hq => rw [map_add, res_add, res_add, hp, hq, map_add]

lemma Dl_Dl {A B : Finset ι} (h : Disjoint A B) (c : ℝ) (p : MP ι) :
    Dl A c (Dl B c p) = Dl (A ∪ B) c p := by
  rw [Dl, Dl, Dl, alg.lin_lin, diagonal_mul_diagonal]
  congr 2; congr 1; funext i
  by_cases hA : i ∈ A
  · have hB : i ∉ B := Finset.disjoint_left.1 h hA
    simp [hA, hB]
  · by_cases hB : i ∈ B <;> simp [hA, hB]

lemma fis_le_Dl (F : Finset ι) {c : ℝ} (hc : 1 ≤ c ^ 2) (q : MP ι) : fis q q ≤ fis (Dl F c q) (Dl F c q) := by
  rw [fis_split F q (le_refl _), fis_Dl F c q (le_refl _)]
  refine Finset.sum_le_sum fun d _ => ?_
  exact le_mul_of_one_le_left (alg.nonneg _) (one_le_pow₀ hc)

lemma fis_Dl_mono {A B : Finset ι} (hAB : A ⊆ B) {c : ℝ} (hc : 1 ≤ c ^ 2) (q : MP ι) :
    fis (Dl A c q) (Dl A c q) ≤ fis (Dl B c q) (Dl B c q) := by
  have e : Dl B c q = Dl (B \ A) c (Dl A c q) := by
    rw [Dl_Dl Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hAB]
  rw [e]; exact fis_le_Dl _ hc _

def Fc (Y : Layout ι J) (d : Dst J V) : Finset ι := (frees d).biUnion Y.I

lemma Fc_sub_unt (d : Dst J V) : Fc Y d ⊆ Unt Y d := by
  intro i hi
  obtain ⟨j, hj, hi⟩ := Finset.mem_biUnion.1 hi
  exact I_sub_unt (mem_frees.1 hj) hi

lemma Fc_upd {d : Dst J V} {j : J} (hd : d j = none) (x : V × Bool) :
    Y.I j ∪ Fc Y (Function.update d j (some x)) = Fc Y d ∧ Disjoint (Y.I j) (Fc Y (Function.update d j (some x))) := by
  have hj : j ∈ frees d := mem_frees.2 hd
  unfold Fc
  rw [frees_upd]
  constructor
  · conv_rhs => rw [← Finset.insert_erase hj, Finset.biUnion_insert]
  · rw [Finset.disjoint_biUnion_right]
    intro j' hj'
    exact Y.disj j j' (Finset.ne_of_mem_erase hj').symm

lemma Fc_upd_sub {d : Dst J V} {j : J} (x : V × Bool) : Fc Y (Function.update d j (some x)) ⊆ Fc Y d := by
  unfold Fc; rw [frees_upd]; exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset _ _)

noncomputable def Phi (ρ Smax gb : ℝ) (A : Acts Y V) (t : ℝ) (r : MP ι) (s : St ι J V) : ℝ :=
  NP ρ Smax gb A 1 (wick (Dl (Fc Y s.1) (√t) r)) s

lemma qP_Dl (ρ Smax gb : ℝ) (A : Acts Y V) (s : St ι J V) {F : Finset ι} (hF : F ⊆ Unt Y s.1) (c : ℝ)
    (r : MP ι) : qP ρ Smax gb A s (Dl F c r) = Dl F c (qP ρ Smax gb A s r) := res_Dl hF c r

lemma Phi_eq (ρ Smax gb : ℝ) (A : Acts Y V) (t : ℝ) (r : MP ι) (s : St ι J V) :
    Phi ρ Smax gb A t r s = fis (Dl (Fc Y s.1) (√t) (qP ρ Smax gb A s r)) (Dl (Fc Y s.1) (√t) (qP ρ Smax gb A s r)) := by
  rw [Phi, NP_eq, qP_Dl ρ Smax gb A s (Fc_sub_unt s.1)]

lemma NP_le_Phi (ρ Smax gb : ℝ) (A : Acts Y V) {t : ℝ} (ht : 1 ≤ t) (r : MP ι) (s : St ι J V) :
    NP ρ Smax gb A 1 (wick r) s ≤ Phi ρ Smax gb A t r s := by
  rw [NP_eq, Phi_eq]
  exact fis_le_Dl _ (by rw [Real.sq_sqrt (by linarith)]; exact ht) _

lemma Phi_nonneg (ρ Smax gb : ℝ) (A : Acts Y V) (t : ℝ) (r : MP ι) (s : St ι J V) :
    0 ≤ Phi ρ Smax gb A t r s := by rw [Phi_eq]; exact alg.nonneg _

lemma Phi_init (ρ Smax gb : ℝ) (A : Acts Y V) {t : ℝ} (ht : 1 ≤ t) {k : ℕ} {r : MP ι}
    (hr : r.totalDegree ≤ k) : Phi ρ Smax gb A t r (init ι J V) ≤ t ^ k * fis r r := by
  rw [Phi, NP_init, fis_Dl _ _ r hr, Real.sq_sqrt (by linarith), fis_split (Fc Y (init ι J V).1) r hr,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd => ?_
  have hdk : d ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht hdk) (alg.nonneg _)

lemma tame_Phi (ρ Smax gb : ℝ) (A : Acts Y V) (t : ℝ) (r : MP ι) (d : Dst J V) :
    Tame fun y => Phi ρ Smax gb A t r ((d, y) : St ι J V) := by
  show Tame fun y => NP ρ Smax gb A 1 (wick (Dl (Fc Y d) (√t) r)) ((d, y) : St ι J V)
  exact tame_NP ρ Smax gb A 1 d (tame_wick _)

theorem Phi_step {ρ Smax gb β ω1 lam2 t : ℝ} {A : Acts Y V} (ht : 1 < t) (hvt : ∀ j b, Moulin.Proof.Renyi.sq (A.vt ρ j b) ≤ β)
    (hg0 : ∀ j b, 0 ≤ A.g j b) (hgb : ∀ j b, A.g j b ≤ gb) (hg1 : ∀ j b, A.g j b < 1) (hω0 : 0 ≤ ω1)
    (hW : ∀ j b, ∫ y, W1 ρ Smax gb A j b y ^ 2 ∂(γ ι) ≤ ω1 ^ 2) (hl1 : ω1 ^ 2 ≤ lam2)
    (hl2 : gb * Real.exp (β / (t - 1)) + (1 - gb) * ω1 ^ 2 ≤ lam2) (s : St ι J V) {j : J}
    (hd : s.1 j = none) (b : V) (r : MP ι) :
    A.g j b * ∫ z, Phi ρ Smax gb A t r (accU Y s j b z) ∂(γ ι) +
        (1 - A.g j b) * Phi ρ Smax gb A t r (rejU s j b) ≤ lam2 * Phi ρ Smax gb A t r s := by
  set F := Fc Y s.1
  set v := A.vt ρ j b
  set q := qP ρ Smax gb A s r
  have hc : 1 ≤ √t ^ 2 := by rw [Real.sq_sqrt (by linarith)]; exact ht.le
  have hvI : ∀ i, i ∉ Y.I j → v i = 0 := fun i hi => vt_supp A ρ j b hi
  set Fa := Fc Y (Function.update s.1 j (some (b, true)))
  have hFa : Fa ⊆ Unt Y s.1 := (Fc_upd_sub _).trans (Fc_sub_unt s.1)
  have eacc : ∫ z, Phi ρ Smax gb A t r (accU Y s j b z) ∂(γ ι) =
      fis (transl (-v) (Dl Fa (√t) q)) (transl (-v) (Dl Fa (√t) q)) := by
    have e1 : ∀ z, Phi ρ Smax gb A t r (accU Y s j b z) = NP ρ Smax gb A 1 (wick (Dl Fa (√t) r)) (accU Y s j b z) :=
      fun z => rfl
    simp only [e1]
    rw [NP_acc ρ Smax gb A _ s hd b, qP_Dl ρ Smax gb A s hFa]
  have hacc : ∫ z, Phi ρ Smax gb A t r (accU Y s j b z) ∂(γ ι) ≤
      Real.exp (β / (t - 1)) * Phi ρ Smax gb A t r s := by
    rw [eacc, Phi_eq]
    refine (transl_Dl hvI ht _).trans ?_
    obtain ⟨hU, hD⟩ := Fc_upd (Y := Y) hd (b, true)
    rw [Dl_Dl hD, hU]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (alg.nonneg _)
    rw [sqn_eq_sq]
    exact div_le_div_of_nonneg_right (hvt j b) (by linarith)
  set Fr := Fc Y (Function.update s.1 j (some (b, false)))
  have hFr : Fr ⊆ Unt Y s.1 := (Fc_upd_sub _).trans (Fc_sub_unt s.1)
  have hrej : Phi ρ Smax gb A t r (rejU s j b) ≤ ω1 ^ 2 * Phi ρ Smax gb A t r s := by
    have e1 : Phi ρ Smax gb A t r (rejU s j b) = NP ρ Smax gb A 1 (wick (Dl Fr (√t) r)) (rejU s j b) := rfl
    rw [e1]
    refine (NP_rej ρ Smax gb A _ s hd b hω0 (hW j b)).trans ?_
    rw [qP_Dl ρ Smax gb A s hFr, Phi_eq]
    exact mul_le_mul_of_nonneg_left (fis_Dl_mono (Fc_upd_sub _) hc _) (sq_nonneg _)
  have hP0 := Phi_nonneg ρ Smax gb A t r s
  have hg := hg0 j b
  have h1g : 0 ≤ 1 - A.g j b := by linarith [hg1 j b]
  have key : A.g j b * Real.exp (β / (t - 1)) + (1 - A.g j b) * ω1 ^ 2 ≤ lam2 := by
    have hgb' := hgb j b
    by_cases hcase : ω1 ^ 2 ≤ Real.exp (β / (t - 1))
    · nlinarith
    · push Not at hcase; nlinarith
  calc A.g j b * ∫ z, Phi ρ Smax gb A t r (accU Y s j b z) ∂(γ ι) + (1 - A.g j b) * Phi ρ Smax gb A t r (rejU s j b)
      ≤ A.g j b * (Real.exp (β / (t - 1)) * Phi ρ Smax gb A t r s) + (1 - A.g j b) * (ω1 ^ 2 * Phi ρ Smax gb A t r s) :=
        add_le_add (mul_le_mul_of_nonneg_left hacc hg) (mul_le_mul_of_nonneg_left hrej h1g)
    _ = (A.g j b * Real.exp (β / (t - 1)) + (1 - A.g j b) * ω1 ^ 2) * Phi ρ Smax gb A t r s := by ring
    _ ≤ lam2 * Phi ρ Smax gb A t r s := mul_le_mul_of_nonneg_right key hP0

end MoulinTracked.Proof.Chaos.Ph2Hol
