import Refine.Nunatak.Proof.JoinedPublic.Tabled
import Refine.Nunatak.Proof.Joined.Mean
import Refine.Nunatak.Proof.JoinedKmac.Top
/-! # The mean over the tables, and the bounds on the public calls -/
noncomputable section
namespace Refine.Nunatak.Joined.Public
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function MeasureTheory
open Refine.Nunatak.Wire (world)
open scoped ENNReal

variable {B : Keygen.Hashes}
/-- The mean from above keeps an order that holds on the tables with no node as a point. -/
theorem above_mono (f f' : Tables B → ℝ) (one : ∀ T, ENNReal.ofReal (f T) ≤ 1) (one' : ∀ T, ENNReal.ofReal (f' T) ≤ 1)
    (h : ∀ T, Keygen.Game.Points B T.1 → f T = f' T) :
    (⨅ (u : Tables B → ℝ≥0∞) (_ : Measurable u) (_ : ∀ T, .ofReal (f T) ≤ u T), ∫⁻ T, u T ∂tables B).toReal ≤
      (⨅ (u : Tables B → ℝ≥0∞) (_ : Measurable u) (_ : ∀ T, .ofReal (f' T) ≤ u T), ∫⁻ T, u T ∂tables B).toReal := by
  obtain ⟨S, sub, mS, zero⟩ := exists_measurable_superset_of_null (ae_iff.1 (Keygen.Game.points (B := B)))
  have mS' : MeasurableSet (Prod.fst ⁻¹' S : Set (Tables B)) := measurable_fst mS
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ((iInf_le _ fun _ => 1).trans ((iInf_le _ measurable_const).trans
    ((iInf_le _ one').trans (by simp))))) (le_iInf fun u => le_iInf fun m => le_iInf fun above => ?_)
  refine (iInf_le _ fun T => u T + (Prod.fst ⁻¹' S).indicator 1 T).trans
    ((iInf_le _ (m.add (measurable_one.indicator mS'))).trans ((iInf_le _ fun T => ?_).trans ?_))
  · by_cases x : Keygen.Game.Points B T.1
    · exact (h T x ▸ above T).trans le_self_add
    · dsimp only
      rw [Set.indicator_of_mem (show T ∈ Prod.fst ⁻¹' S from sub x)]; exact (one T).trans le_add_self
  · dsimp only
    rw [lintegral_add_left m, lintegral_indicator_one mS', ← Set.prod_univ, Measure.prod_prod, zero, zero_mul, add_zero]
theorem carried_of (S : Keygen.Linked.Steps) : Carried := fun W B C D c keys strong A k => by
  have one (p : world.Prog Prop) : ENNReal.ofReal (world.Pr p) ≤ 1 := (Env.ofReal_pr _ _).le.trans (PMF.coe_le_one _ _)
  suffices same : ∀ T, Keygen.Game.Points B T.1 → world.Pr (game C D T c keys strong A) =
      world.Pr (Joined.game C.toOutside D T c strong (stripped c keys A)) from
    le_antisymm (above_mono _ _ (fun _ => one _) (fun _ => one _) same)
      (above_mono _ _ (fun _ => one _) (fun _ => one _) fun T p => (same T p).symm)
  intro T p
  have := (twin_game (D := D) (S W B C T.1 _ _ c keys p k) strong A).eq (fun _ => ()) (E := id) (E' := id) fun _ _ r => r
  have e (q : world.Prog Prop) := Keygen.Game.world_pr q id
  simp only [id_map] at e this
  rw [e, e, this]
theorem secure_of (S : Keygen.Linked.Steps) : Secure := fun W h g B C D e e' c keys A n d r m b o P T k a short M t hP =>
  let ⟨x, y, z⟩ := counted B c keys A
  ⟨fun strong => carried_of S W B C D c keys strong A k,
    secureOneKey W h g B C.toOutside D e e' c _ n d r m b o P T a (x short) (y _ _ _ _ _ _ M) (z T t) hP⟩
theorem secureKmac_of (S : Keygen.Linked.Steps) : SecureKmac := fun W h g B C D e e' c keys A n d r m b o P T k a short M t hP =>
  let ⟨x, y, z⟩ := counted B c keys A
  ⟨fun strong => carried_of S W B C D c keys strong A k,
    secureKmac W h g B C.toOutside D e e' c _ n d r m b o P T a (x short) (y _ _ _ _ _ _ M) (z T t) hP⟩

end Refine.Nunatak.Joined.Public
