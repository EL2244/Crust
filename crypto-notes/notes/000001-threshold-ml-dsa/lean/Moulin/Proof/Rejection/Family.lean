import Moulin.Proof.Outcomes.One
import Moulin.Proof.Rejection.FamilyGame
import Moulin.Proof.Rejection.InterD
open Moulin.Proof.Nonce
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal
set_option linter.unusedSectionVars false
namespace Moulin.Proof.Family
open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Outcomes Moulin.Proof.Outcomes.Blocks
variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type} {Y : Layout ι J}
  {β : Type} [Fintype β] [DecidableEq β] {A₀ : Type} [MeasurableSpace A₀] {Ξ : Type} [Fintype Ξ] [Countable V]
theorem respond_eq (ρ : ℝ) (A : β → Acts Y V) (x : β → ι → ℝ) (m : Move β J V) :
    respond ρ A x m = (respondB ρ (fun B => ActsD.ofActs (A B)) x m).map ofD := by
  rcases (m : Option (β × J × V)) with _ | ⟨B, j, a⟩
  · exact (Measure.map_dirac' measurable_ofD (none, 0)).symm
  · exact respond_eq_map ρ (A B) x (some (B, j, a) : Option (β × J × V))
theorem proc_eq (S : Src Ξ ι) (ρ : ℝ) {A : β → Acts Y V} (hp0 : ∀ B j a x, 0 ≤ (A B).p j a x)
    (hp1 : ∀ B j a x, (A B).p j a x ≤ 1) (μ : Measure A₀) [IsProbabilityMeasure μ]
    (ch : ∀ t, Hs A₀ ι t → Move β J V) (hch : ∀ t, Measurable (ch t)) (T : ℕ) {E : Set (Hs A₀ ι T)}
    (hE : MeasurableSet E) :
    proc S ρ A μ ch hch T E = procB S ρ (fun B => ActsD.ofActs (A B)) μ (fun t h => ch t (hmap ofD t h))
      (fun t => (hch t).comp (measurable_hmap measurable_ofD t)) T (hmap ofD T ⁻¹' E) := by
  unfold proc procB
  rw [Measure.finsetSum_apply, Measure.finsetSum_apply]
  refine sum_congr rfl fun ξ _ => ?_
  rw [Measure.smul_apply, Measure.smul_apply]
  congr 1
  have hu (m : Move β J V) : respondB ρ (fun B => ActsD.ofActs (A B)) (fun B => S.x (ξ B)) m Set.univ = 1 :=
    respondB_univ (fun B j a _ x => hp0 B j a x) (fun B j a x => by simpa [ActsD.ofActs] using hp1 B j a x) _ m
  have hk1 := fun t => stepK_finite (respondB ρ (fun B => ActsD.ofActs (A B)) fun B => S.x (ξ B))
    (fun m => (hu m).le) (fun h => ch t (hmap ofD t h)) ((hch t).comp (measurable_hmap measurable_ofD t))
  have hk2 := fun t => stepK_finite (respond ρ A fun B => S.x (ξ B)) (fun m => by
    rw [respond_eq, Measure.map_apply measurable_ofD .univ, Set.preimage_univ, hu]) (ch t) (hch t)
  have hL := law_map μ measurable_ofD
    (fun t => stepK (respondB ρ (fun B => ActsD.ofActs (A B)) fun B => S.x (ξ B)) (fun h => ch t (hmap ofD t h))
      ((hch t).comp (measurable_hmap measurable_ofD t)))
    (fun t => stepK (respond ρ A fun B => S.x (ξ B)) (ch t) (hch t))
    (fun t h => by rw [stepK_app, stepK_app]; exact respond_eq ρ A _ (ch t (hmap ofD t h))) T
  rw [← hL, Measure.map_apply (measurable_hmap measurable_ofD T) hE]
theorem exact : Holds s0q sigq epsq := by
  intro ι J V β _ _ _ _ _ _ _ Y U A bb Smax cap ρ0 hι hU hJ H A₀ _ μ _ ch hch hLeg T M hM E hE
  have G (B) := (H B).2.2.2.2.2.2
  have key := blocks (A := fun B => ActsD.ofActs (A B)) hι hU hJ (fun B => (H B).1) (fun B => by linarith [(H B).2.1])
    (fun B => (H B).2.2.1) (fun B => (H B).2.2.2.1) (fun B => (H B).2.2.2.2.1) (fun B => (H B).2.2.2.2.2.1)
    (fun B => (gateD_ofActs_iff (A B)).2 (G B)) A₀ μ (fun t h => ch t (hmap ofD t h))
    (fun t => (hch t).comp (measurable_hmap measurable_ofD t))
    (fun t h B j b hc => by rw [usedD_hmap]; exact hLeg t _ B j b hc) T M
    (fun h => by rw [usedD_hmap]; exact hM _) _ (measurable_hmap measurable_ofD T hE)
  rw [proc_eq _ _ (fun B => (G B).nonneg) (fun B => (G B).le_one) μ ch hch T hE,
    proc_eq _ _ (A := fun B => (A B).sim) (fun B j a _ => ((G B).g_pos j a).le)
      (fun B j a _ => ((G B).g_le j a).trans (by norm_num)) μ ch hch T hE]
  exact key
theorem holds : Holds (1 + 1 / 2 ^ 63) (1 + 1 / 2 ^ 60) (1 / 2 ^ 199) := by
  intro ι J V β _ _ _ _ _ _ _ Y U A bb Smax cap ρ0 hι hU hJ H A₀ _ μ _ ch hch hLeg T M hM E hE
  refine (exact ι J V β Y U A bb Smax cap ρ0 hι hU hJ H A₀ μ ch hch hLeg T M hM E hE).trans ?_
  have a0 : (0 : ℝ) ≤ s0q := by norm_num [s0q]
  have b0 : (0 : ℝ) ≤ sigq := by norm_num [sigq]
  have a1 : (s0q : ℝ) ≤ 1 + 1 / 2 ^ 63 := by norm_num [s0q]
  have b1 : (sigq : ℝ) ≤ 1 + 1 / 2 ^ 60 := by norm_num [sigq]
  have c1 : (epsq : ℝ) ≤ 1 / 2 ^ 199 := by norm_num [epsq]
  gcongr
end Moulin.Proof.Family
