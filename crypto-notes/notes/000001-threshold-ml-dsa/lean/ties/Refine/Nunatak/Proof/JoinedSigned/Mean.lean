import Refine.Nunatak.Proof.JoinedSigned.Defs
import Refine.Nunatak.Proof.Joined.Mean
/-! # The mean from above over the tables -/
noncomputable section
namespace Refine.Nunatak.Joined.Signed
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function MeasureTheory
open Refine.Nunatak.Keygen.Linked (Keyed)
open Refine.Nunatak.Wire (world)
open scoped ENNReal

section Upper
variable {Ω α : Type} [MeasurableSpace Ω] (μ : Measure Ω)
def upper (f : Ω → ℝ≥0∞) : ℝ≥0∞ := ⨅ (u : Ω → ℝ≥0∞) (_ : Measurable u) (_ : ∀ T, f T ≤ u T), ∫⁻ T, u T ∂μ
theorem upper_le {f u : Ω → ℝ≥0∞} (m : Measurable u) (h : ∀ T, f T ≤ u T) : upper μ f ≤ ∫⁻ T, u T ∂μ :=
  (iInf_le _ u).trans ((iInf_le _ m).trans (iInf_le _ h))
theorem upper_le_one [IsProbabilityMeasure μ] {f : Ω → ℝ≥0∞} (h : ∀ T, f T ≤ 1) : upper μ f ≤ 1 :=
  (upper_le μ measurable_const h).trans (by simp)
/-- A measurable function attains the mean from above. -/
theorem attained (f : Ω → ℝ≥0∞) : ∃ u, Measurable u ∧ (∀ T, f T ≤ u T) ∧ ∫⁻ T, u T ∂μ ≤ upper μ f := by
  by_cases top : upper μ f = ⊤
  · exact ⟨fun _ => ⊤, measurable_const, fun _ => le_top, le_top.trans top.ge⟩
  have near (n : ℕ) : ∃ u, Measurable u ∧ (∀ T, f T ≤ u T) ∧ ∫⁻ T, u T ∂μ < upper μ f + (n : ℝ≥0∞)⁻¹ := by
    have : upper μ f < upper μ f + (n : ℝ≥0∞)⁻¹ := ENNReal.lt_add_right top (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))
    conv at this => lhs; unfold upper
    simp only [iInf_lt_iff] at this
    obtain ⟨u, m, h, l⟩ := this
    exact ⟨u, m, h, l⟩
  choose u m h l using near
  refine ⟨fun T => ⨅ n, u n T, .iInf m, fun T => le_iInf fun n => h n T, ENNReal.le_of_forall_pos_le_add fun ε pos _ => ?_⟩
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_ne_zero.2 pos.ne')
  exact (lintegral_mono fun T => iInf_le _ n).trans ((l n).le.trans (add_le_add le_rfl hn.le))
theorem mean_support (p : PMF α) (g : α → ℝ≥0∞) : mean p g = ∑' a : p.support, p a * g a :=
  (tsum_subtype_eq_of_support_subset (f := fun a => p a * g a) (s := p.support) fun _ ha => left_ne_zero_of_mul ha).symm
/-- A mean of functions lies under a measurable function whose integral is at most the mean of their means from above. -/
theorem mean_attained (p : PMF α) (f : α → Ω → ℝ≥0∞) :
    ∃ u, Measurable u ∧ (∀ T, mean p (f · T) ≤ u T) ∧ ∫⁻ T, u T ∂μ ≤ mean p fun a => upper μ (f a) := by
  choose u m h l using fun a => attained μ (f a)
  haveI : Countable p.support := p.support_countable.to_subtype
  have m' (a : p.support) : Measurable fun T => p a * u a T := (m a).const_mul _
  refine ⟨fun T => ∑' a : p.support, p a * u a T, .ennreal_tsum m', fun T => ?_, ?_⟩
  · rw [mean_support]
    exact ENNReal.tsum_le_tsum fun a => mul_le_mul_right (h a T) _
  · rw [lintegral_tsum fun a => (m' a).aemeasurable, mean_support]
    exact ENNReal.tsum_le_tsum fun a => (lintegral_const_mul _ (m a)).trans_le (mul_le_mul_right (l a) _)
end Upper

variable {B : Keygen.Hashes}
/-- The tables with a node as a point do not count. -/
theorem upper_points {f u : Tables B → ℝ≥0∞} (one : ∀ T, f T ≤ 1) (m : Measurable u) (h : ∀ T, Keygen.Game.Points B T.1 → f T ≤ u T) :
    upper (tables B) f ≤ ∫⁻ T, u T ∂tables B := by
  obtain ⟨S, sub, mS, zero⟩ := exists_measurable_superset_of_null (ae_iff.1 (Keygen.Game.points (B := B)))
  have mS' : MeasurableSet (Prod.fst ⁻¹' S : Set (Tables B)) := measurable_fst mS
  refine (upper_le _ (u := fun T => u T + (Prod.fst ⁻¹' S).indicator 1 T) (m.add (measurable_one.indicator mS')) fun T => ?_).trans ?_
  · by_cases x : Keygen.Game.Points B T.1
    · exact (h T x).trans le_self_add
    · rw [Set.indicator_of_mem (show T ∈ Prod.fst ⁻¹' S from sub x)]; exact (one T).trans le_add_self
  · rw [lintegral_add_left m, lintegral_indicator_one mS', ← Set.prod_univ, Measure.prod_prod, zero, zero_mul, add_zero]
theorem above_eq (f : Tables B → ℝ) : above f = (upper (tables B) fun T => .ofReal (f T)).toReal := rfl
theorem above_pr (p : Tables B → world.Prog Prop) : above (fun T => world.Pr (p T)) = (upper (tables B) fun T => Code.odds (p T)).toReal :=
  (above_eq _).trans (congrArg (fun f => (upper (tables B) f).toReal) (funext fun _ => Env.ofReal_pr _ _))
theorem ne_top {g : Tables B → ℝ≥0∞} (h : ∀ T, g T ≤ 1) : upper (tables B) g ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (upper_le_one _ h)
/-- An order on each table with no node as a point holds for the means from above. -/
theorem upper_sum {α : Type} (p : PMF α) {f : α → Tables B → ℝ≥0∞} {w e₁ e₂ z : Tables B → ℝ≥0∞} (hw : ∀ T, w T ≤ 1)
    (hf : ∀ a T, f a T ≤ 1) (he₁ : ∀ T, e₁ T ≤ 1) (he₂ : ∀ T, e₂ T ≤ 1) (hz : ∀ T, z T ≤ 1)
    (h : ∀ T, Keygen.Game.Points B T.1 → w T ≤ mean p (f · T) + e₁ T + e₂ T + z T) :
    (upper (tables B) w).toReal ≤ (mean p fun a => upper (tables B) (f a)).toReal +
      ((upper (tables B) e₁).toReal + (upper (tables B) e₂).toReal) + (upper (tables B) z).toReal := by
  obtain ⟨u₀, m₀, h₀, l₀⟩ := mean_attained (tables B) p f
  obtain ⟨u₁, m₁, h₁, l₁⟩ := attained (tables B) e₁
  obtain ⟨u₂, m₂, h₂, l₂⟩ := attained (tables B) e₂
  obtain ⟨u₃, m₃, h₃, l₃⟩ := attained (tables B) z
  have main := upper_points (u := fun T => u₀ T + u₁ T + u₂ T + u₃ T) hw (((m₀.add m₁).add m₂).add m₃) fun T x =>
    (h T x).trans (add_le_add (add_le_add (add_le_add (h₀ T) (h₁ T)) (h₂ T)) (h₃ T))
  rw [lintegral_add_right _ m₃, lintegral_add_right _ m₂, lintegral_add_right _ m₁] at main
  replace main := main.trans (add_le_add (add_le_add (add_le_add l₀ l₁) l₂) l₃)
  have n₀ : (mean p fun a => upper (tables B) (f a)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun a _ => upper_le_one _ (hf a))
  rw [← add_assoc, ← ENNReal.toReal_add n₀ (ne_top he₁), ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨n₀, ne_top he₁⟩) (ne_top he₂)]
  exact toReal_le_add (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨n₀, ne_top he₁⟩, ne_top he₂⟩) (ne_top hz) main
theorem odds_le_one (p : world.Prog Prop) : Code.odds p ≤ 1 := PMF.coe_le_one _ _
theorem bound_eq (C : Keygen.Linked.Outside B) (D c keys J strong) (A : Bound.Adversary B) :
    ENNReal.ofReal (Bound.chance C D c keys J strong A) = upper (tables B) fun T => Code.odds (Bound.game C D T c keys J strong A) := by
  rw [← ENNReal.ofReal_toReal (ne_top fun T => odds_le_one (Bound.game C D T c keys J strong A)), ← above_pr]
  unfold Bound.chance above
  rfl
theorem upper_ite (P : Prop) (g : Tables B → ℝ≥0∞) :
    (upper (tables B) fun T => if P then g T else 0) = if P then upper (tables B) g else 0 := by
  split
  · rfl
  · exact le_zero_iff.1 ((upper_le _ measurable_const fun _ => le_rfl).trans (by simp))
theorem carried_of (t : Tabled) : Carried := by
  intro W g B Γ _ C D F c enc J strong A take exp plain
  have eone (j T) : ENNReal.ofReal (Γ.euf .closed (toEuf C D T c enc J strong j A)) ≤ 1 :=
    (Env.ofReal_pr _ _).trans_le (PMF.coe_le_one _ _)
  have main := upper_sum _ (fun _ => odds_le_one _) (fun _ _ => by dsimp only; split; exacts [odds_le_one _, zero_le_one]) (eone _) (eone _)
    (fun _ => odds_le_one _) fun T => t W g B Γ C D F c enc J strong A T take exp plain
  unfold chance unsigned forgeries clash
  rw [above_pr, above_pr, above_eq, above_eq]
  simp only [bound_eq]
  simp only [upper_ite] at main
  exact main

end Refine.Nunatak.Joined.Signed
