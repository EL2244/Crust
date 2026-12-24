import Graupel.Proof.GRunEnv
import Graupel.Proof.GRunNoise
import Graupel.Proof.Signer.CBridgeProg
open Graupel.Proof.Signer.Bridge Graupel.Rejection.Abstract
noncomputable section
namespace Graupel.Proof.Run
open Classical Function MeasureTheory Mldsa.LawG Mldsa.LawG.Lb Graupel.Proof.Games Common Graupel.Proof.Hops.Core
open Graupel.Rejection.Abstract (Layout Move)
open Graupel.Proof.Signer.Bridge (Tree Meas exists_nat map_meas avg_mix shown_meas)
open scoped ENNReal
variable {β J V Λ ι Ξ γ' : Type} [DecidableEq β] [DecidableEq J] [Fintype ι] [DecidableEq ι] [Fintype Λ] [Fintype Ξ]
  {Y : Layout ι J} (S : Source Ξ ι) (ρ : ℝ) {M : ℕ} {U : Finset (β × J)}

theorem idle_tree (cap : U.card ≤ M) (q : PMF γ') (f : γ' → Signer.Bridge.Tree (Move β J V) (Shown Λ ι))
    (fit : ∀ c ∈ q.support, Fit M U (f c)) : ∃ t, Fit M U t ∧
      ∀ (A : Tests Y V Λ Ξ) ξ, t.val (respond S ρ A ξ) = avg q fun c => (f c).val (respond S ρ A ξ) := by
  obtain ⟨q', e, he, law⟩ := exists_nat q
  refine ⟨.node (none : Option _) (fun _ => q') (fun _ => measurable_const) fun m => f (e m),
    ⟨cap, fun _ _ _ h => (by cases h), fun m => fit _ (he m)⟩, fun A ξ => ?_⟩
  rw [← law]
  exact (lintegral_const _).trans (by simp only [respond, measure_univ, mul_one]; rfl)

def told {N : Type} (p : PMF (Λ × Bool)) (q : PMF N) : PMF (Λ × Option N) :=
  p.bind fun v => if v.2 then q.map fun c => (v.1, some c) else pure (v.1, none)
theorem avg_told {N : Type} (p : PMF (Λ × Bool)) (q : PMF N) (φ : Λ × Option N → ℝ≥0∞) : avg (told p q) φ =
    ∑ l, (p (l, true) * avg q (fun c => φ (l, some c)) + p (l, false) * φ (l, none)) := by
  rw [told, avg_bind', avg, tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_bool, if_pos rfl, if_neg Bool.false_ne_true, avg_map]
  exact congrArg (_ + _ * ·) (avg_pure _ _)

theorem use_tree [Inhabited Λ] (cap : U.card ≤ M) {B j} (a : V) (free : (B, j) ∉ U) {N : Type} [Countable N] [Inhabited N]
    {κ : (ι → ℝ) → PMF N} (hκ : Meas κ) (f : Λ × Option N → Signer.Bridge.Tree (Move β J V) (Shown Λ ι))
    (fit : ∀ c, Fit M (insert (B, j) U) (f c)) : ∃ t, Fit M U t ∧ ∀ (A : Tests Y V Λ Ξ) ξ (p : PMF (Λ × Bool)),
      (∀ l, p (l, true) = .ofReal (A.pa j a l (ξ B)) ∧ p (l, false) = .ofReal (A.pr j a l (ξ B))) →
      t.val (respond S ρ A ξ) = avg (told p (Rejection.mixture (gaussian ι) fun z => κ (restrict (Y.I j) (S.x (ξ B) + A.v j a + √(1 - ρ ^ 2) • z))))
        fun c => (f c).val (respond S ρ A ξ) := by
  obtain ⟨e, he⟩ := exists_surjective_nat (Λ × Option N)
  let k (o : Shown Λ ι) : PMF ℕ := if o.2.1 = true then (κ o.2.2).map fun c => surjInv he (Option.getD o.1 default, some c)
    else .pure (surjInv he (Option.getD o.1 default, none))
  have hk (m) : Measurable fun o => k o m := measurable_from_prod_countable_right fun l => by
    simp only [k, apply_ite fun p : PMF ℕ => p m]
    exact .ite (measurable_fst (measurableSet_singleton true)) ((map_meas hκ _ m).comp measurable_snd) measurable_const
  refine ⟨.node (some (B, j, a) : Option _) k hk fun m => f (e m),
    ⟨cap, fun _ _ _ h => (by cases h; exact free), fun m => fit _⟩, fun A ξ p hp => ?_⟩
  have s := shown_meas (Y.I j) (S.x (ξ B) + A.v j a) √(1 - ρ ^ 2)
  have m := Tree.meas_sum hk fun m => (f (e m)).val (respond S ρ A ξ)
  show ∫⁻ o, ∑' m, k o m * (f (e m)).val (respond S ρ A ξ) ∂attempt S ρ A j a (ξ B) = _
  rw [avg_told, attempt, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul, (hp l).1, (hp l).2]
  refine congrArg₂ (· + ·) (congrArg (_ * ·) ?_) (congrArg (_ * ·) ((lintegral_dirac' _ m).trans ?_))
  · refine (lintegral_map m (measurable_const.prodMk (measurable_const.prodMk s))).trans ?_
    refine .trans (lintegral_congr fun z => ?_) (avg_mix _ (meas_comp hκ s) _).symm
    refine (avg_map (κ _) _ fun m => (f (e m)).val (respond S ρ A ξ)).trans ?_
    simp only [surjInv_eq he]; rfl
  · refine (avg_pure _ fun m => (f (e m)).val (respond S ρ A ξ)).trans ?_
    rw [surjInv_eq he]; rfl
end Graupel.Proof.Run
