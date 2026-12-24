import Graupel.Proof.Rejection.AdSpec
import Graupel.Proof.Rejection.BlockDensBase
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset

namespace Mldsa.LawG.Ad

set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type}
variable {Y : Layout ι J}

namespace LikP

lemma n1_div {φ : ℝ} (hφ : 0 < φ) (m z : ℝ) : n1 φ (z - m) / n1 1 z = k1 φ m z := by
  have h := k1_mul hφ m z
  have hp : 0 < n1 1 z := by unfold n1; positivity
  rw [div_eq_iff hp.ne']
  unfold n1
  rw [← h]; ring

lemma nI_eq {ρ : ℝ} (hρ : ρ ^ 2 < 1) (A : Acts Y V) (j : J) (b : V) (y x : ι → ℝ) :
    nI ρ A j b y x = ∏ i ∈ Y.I j, k1 (1 - ρ ^ 2) ((A.v j b + x) i) (y i) := by
  have hφ : 0 < 1 - ρ ^ 2 := by linarith
  unfold nI
  refine prod_congr rfl fun i _ => ?_
  rw [← n1_div hφ, Pi.add_apply, sub_sub]

lemma nI_congr (ρ : ℝ) (A : Acts Y V) (j : J) (b : V) {y y' : ι → ℝ} (x : ι → ℝ)
    (h : ∀ i ∈ Y.I j, y i = y' i) : nI ρ A j b y x = nI ρ A j b y' x := by
  unfold nI
  exact prod_congr rfl fun i hi => by rw [h i hi]

lemma ik {φ : ℝ} (hφ : 0 < φ) (S : Finset ι) (m : ι → ℝ) :
    Integrable (fun z : ι → ℝ => ∏ a ∈ S, k1 φ (m a) (z a)) (gaussian ι) ∧
      ∫ z, ∏ a ∈ S, k1 φ (m a) (z a) ∂(gaussian ι) = 1 := by
  have e : (fun z : ι → ℝ => ∏ a ∈ S, k1 φ (m a) (z a)) =
      fun z => ∏ a, (fun t => if a ∈ S then k1 φ (m a) t else 1) (z a) := by
    funext z; simp [prod_ite_mem]
  rw [e]
  refine ⟨Integrable.fintype_prod (f := fun a t => if a ∈ S then k1 φ (m a) t else 1) fun a => ?_, ?_⟩
  · split_ifs
    · exact integrable_k1 hφ _
    · exact integrable_const _
  · rw [gaussian, integral_fintype_prod_eq_prod (fun a t => if a ∈ S then k1 φ (m a) t else 1)]
    exact prod_eq_one fun a _ => by split_ifs <;> simp [integral_k1 hφ]

lemma merge_mem {T : Finset ι} {i : ι} (h : i ∈ T) (y z : ι → ℝ) : merge T y z i = z i := by
  simp [merge, h]

lemma merge_not_mem {T : Finset ι} {i : ι} (h : i ∉ T) (y z : ι → ℝ) : merge T y z i = y i := by
  simp [merge, h]

noncomputable def fac (ρ : ℝ) (A : Acts Y V) (al be : J → V → (ι → ℝ) → ℝ) (y x : ι → ℝ) (j : J) :
    Option (V × Bool) → ℝ
  | none => 1
  | some (a, true) => al j a x / A.g j a * nI ρ A j a y x
  | some (a, false) => be j a x / (1 - A.g j a)

lemma lik_eq (ρ : ℝ) (A : Acts Y V) (al be : J → V → (ι → ℝ) → ℝ) (s : St ι J V) (x : ι → ℝ) :
    lik ρ A al be s x = ∏ j, fac ρ A al be s.2 x j (s.1 j) := by
  unfold lik
  refine prod_congr rfl fun j _ => ?_
  rcases s.1 j with _ | ⟨a, _ | _⟩ <;> rfl

lemma fac_merge (ρ : ℝ) (A : Acts Y V) (al be : J → V → (ι → ℝ) → ℝ) (y z x : ι → ℝ) {j j' : J}
    (hj : j' ≠ j) (o : Option (V × Bool)) :
    fac ρ A al be (merge (Y.I j) y z) x j' o = fac ρ A al be y x j' o := by
  rcases o with _ | ⟨a, _ | _⟩
  · rfl
  · rfl
  · simp only [fac]
    rw [nI_congr ρ A j' a x fun i hi =>
      merge_not_mem (disjoint_left.1 (Y.disj j' j hj) hi) y z]

lemma meas_fac {ρ : ℝ} (hρ : ρ ^ 2 < 1) (A : Acts Y V) (al be : J → V → (ι → ℝ) → ℝ) (x : ι → ℝ)
    (j : J) (o : Option (V × Bool)) : Measurable fun y => fac ρ A al be y x j o := by
  rcases o with _ | ⟨a, _ | _⟩
  · exact measurable_const
  · exact measurable_const
  · simp only [fac, nI_eq hρ]
    exact measurable_const.mul (measurable_prod_k1 _ _ _)

end LikP

open Mldsa.LawG.Ad.LikP in
theorem specLik : SpecLik ι J V := by
  intro Y ρ A hρ hg0 hg1
  have hφ : 0 < 1 - ρ ^ 2 := by linarith
  refine ⟨fun j b y x => ?_, fun j b x => ?_, fun s j b x => ?_, fun al be =>
    ⟨fun x => ?_, fun d x => ?_, fun s j b hj x => ⟨fun z => ?_, ?_⟩⟩⟩
  · rw [nI_eq hρ]; exact prod_pos fun i _ => k1_pos hφ _ _
  · simp only [nI_eq hρ]; exact measurable_prod_k1 _ _ _
  · have e : (fun z => nI ρ A j b (accU Y s j b z).2 x) =
        fun z : ι → ℝ => ∏ i ∈ Y.I j, k1 (1 - ρ ^ 2) ((A.v j b + x) i) (z i) := by
      funext z
      rw [nI_eq hρ]
      exact prod_congr rfl fun i hi => by simp only [accU]; rw [merge_mem hi]
    rw [e]
    exact ik hφ _ _
  · simp [lik, init]
  · simp only [lik_eq]
    exact Finset.measurable_prod _ fun j _ => meas_fac hρ A al be x j (d j)
  · rw [lik_eq, lik_eq, Fintype.prod_eq_mul_prod_compl j, Fintype.prod_eq_mul_prod_compl j
      (fun j' => fac ρ A al be s.2 x j' (s.1 j'))]
    simp only [accU, Function.update_self, hj]
    have e : ∏ j' ∈ {j}ᶜ, fac ρ A al be (merge (Y.I j) s.2 z) x j' (Function.update s.1 j
        (some (b, true)) j') = ∏ j' ∈ {j}ᶜ, fac ρ A al be s.2 x j' (s.1 j') :=
      prod_congr rfl fun j' hj' => by
        have hne : j' ≠ j := by simpa using hj'
        rw [Function.update_of_ne hne, fac_merge ρ A al be _ _ _ hne]
    rw [e]; simp only [fac]; ring
  · rw [lik_eq, lik_eq, Fintype.prod_eq_mul_prod_compl j, Fintype.prod_eq_mul_prod_compl j
      (fun j' => fac ρ A al be s.2 x j' (s.1 j'))]
    simp only [rejU, Function.update_self, hj]
    have e : ∏ j' ∈ {j}ᶜ, fac ρ A al be s.2 x j' (Function.update s.1 j (some (b, false)) j') =
        ∏ j' ∈ {j}ᶜ, fac ρ A al be s.2 x j' (s.1 j') :=
      prod_congr rfl fun j' hj' => by
        have hne : j' ≠ j := by simpa using hj'
        rw [Function.update_of_ne hne]
    rw [e]; simp only [fac]; ring

end Mldsa.LawG.Ad
