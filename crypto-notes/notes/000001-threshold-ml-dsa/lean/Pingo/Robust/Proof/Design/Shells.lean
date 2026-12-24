import Pingo.Robust.Statement.Shells
import Pingo.Scores.Proof.Shells

/-! # Shells with two ends, and the latent -/
noncomputable section
namespace Pingo.Robust.Proof.Design
open MeasureTheory ProbabilityTheory Finset Glaze
open Common hiding Vec
open Scores (tail cut chance shell rank shift)
open Scores.Proof (cut_mem chance_mem chance_anti chance_lt chance_zero chance_of_le tail_lt tail_anti tail_sub spread)
open scoped ENNReal

theorem dim : 0 < 257 := by norm_num
theorem two_cut : 0 < 1 - 2 * cut := by norm_num [cut]
theorem cutFactor_eq : cutFactor = (1 - 2 * cut)⁻¹ := by norm_num [cutFactor, cut]

theorem edge_spec (l : ℕ) : 0 ≤ edge l ∧ tail 257 (edge l) = cut + (1 - 2 * cut) * chance l := by
  have c := cut_mem; have p := chance_mem l; have t := two_cut
  obtain ⟨r, r0, e⟩ := Scores.Proof.exists_radius dim (t := cut + (1 - 2 * cut) * chance l) (by nlinarith) (by nlinarith)
  have : edge l = r := IsLeast.csInf_eq ⟨⟨r0, e.le⟩, fun s hs => not_lt.1 fun h => (tail_lt dim hs.1 h).not_ge (e ▸ hs.2)⟩
  rw [this]; exact ⟨r0, e⟩

theorem edge_le {l : ℕ} {r : ℝ} (r0 : 0 ≤ r) (h : tail 257 r ≤ cut + (1 - 2 * cut) * chance l) : edge l ≤ r :=
  not_lt.1 fun c => (tail_lt dim r0 c).not_ge ((edge_spec l).2 ▸ h)
theorem edge_lt' {l : ℕ} {r : ℝ} (h : tail 257 r < cut + (1 - 2 * cut) * chance l) : edge l < r :=
  not_le.1 fun c => h.not_ge ((edge_spec l).2 ▸ tail_anti dim c)
theorem lt_edge {l : ℕ} {r : ℝ} (h : cut + (1 - 2 * cut) * chance l < tail 257 r) : r < edge l :=
  not_le.1 fun c => h.not_ge ((edge_spec l).2 ▸ tail_anti dim c)
theorem edge_mono : Monotone edge := fun k l h => edge_le (edge_spec l).1 (by
  rw [(edge_spec l).2]; nlinarith [chance_anti h, two_cut])
theorem edge_lt {l : ℕ} (h : l < 16) : edge l < edge (l + 1) := lt_edge (by
  rw [(edge_spec l).2]; nlinarith [chance_lt h, two_cut])

theorem chi_edges {k l : ℕ} (h : k ≤ l) :
    chiLaw 257 (Set.Ioc (edge k) (edge l)) = .ofReal ((1 - 2 * cut) * (chance k - chance l)) := by
  have := chiLaw_prob dim
  rw [← ofReal_measureReal, ← tail_sub dim (edge_mono h), (edge_spec k).2, (edge_spec l).2]
  congr 1; ring

theorem within_prob {l : ℕ} (h : l < 16) : IsProbabilityMeasure (within l) := by
  have := chiLaw_prob dim
  refine cond_isProbabilityMeasure ?_
  rw [chi_edges l.le_succ]
  simpa using mul_pos two_cut (sub_pos.2 (chance_lt h))

theorem smul_within {l : ℕ} (h : l < 16) : ENNReal.ofReal (chance l - chance (l + 1)) • within l =
    ENNReal.ofReal cutFactor • (chiLaw 257).restrict (Set.Ioc (edge l) (edge (l + 1))) := by
  have c := two_cut; have p := sub_pos.2 (chance_lt h)
  rw [within, ProbabilityTheory.cond, chi_edges l.le_succ, smul_smul, ← ENNReal.ofReal_inv_of_pos (mul_pos c p),
    ← ENNReal.ofReal_mul p.le, cutFactor_eq]
  congr 2; field_simp

theorem sum_restrict (k : ℕ) : ∑ l ∈ range k, (chiLaw 257).restrict (Set.Ioc (edge l) (edge (l + 1))) =
    (chiLaw 257).restrict (Set.Ioc (edge 0) (edge k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, ← Measure.restrict_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
      Set.Ioc_union_Ioc_eq_Ioc (edge_mono k.zero_le) (edge_mono k.le_succ)]

/-- The chi distribution between both ends. -/
def cutChi : Measure ℝ := ENNReal.ofReal cutFactor • (chiLaw 257).restrict (Set.Ioc (edge 0) (edge 16))

theorem sum_within : ∑ l ∈ range 16, ENNReal.ofReal (chance l - chance (l + 1)) • within l = cutChi := by
  rw [sum_congr rfl fun l hl => smul_within (mem_range.1 hl), ← smul_sum, sum_restrict, cutChi]

instance : IsProbabilityMeasure cutChi := ⟨by
  rw [cutChi, Measure.smul_apply, Measure.restrict_apply_univ, chi_edges (by norm_num), chance_zero,
    chance_of_le le_rfl, sub_zero, mul_one, smul_eq_mul, cutFactor_eq, ← ENNReal.ofReal_mul (inv_pos.2 two_cut).le,
    inv_mul_cancel₀ two_cut.ne', ENNReal.ofReal_one]⟩

theorem latent_eq (O : Vec 257 ≃ₗᵢ[ℝ] Vec 257) (σ : ℤ) : latent O σ = spread O cutChi := by
  rw [← sum_within, ← Scores.Proof.spread_sum dim, ← Scores.Proof.bind_shell (fun l => spread O (within l)) σ]; rfl

theorem latentHolds : Latent := by
  refine ⟨by rw [(edge_spec 0).2, chance_zero]; ring, by rw [(edge_spec 16).2, chance_of_le le_rfl]; ring, fun O σ => ?_⟩
  have := chiLaw_prob dim; have := sphereLaw_prob dim
  refine ⟨latent_eq O σ ▸ Scores.Proof.spread_prob dim O _, ?_⟩
  have m : MeasurableSet {g : Vec 257 | edge 0 < ‖g‖ ∧ ‖g‖ ≤ edge 16} := measurable_norm measurableSet_Ioc
  rw [latent_eq, cutChi, spread, Measure.prod_smul_left, Measure.map_smul _ (Scores.Proof.measurable_spread O).aemeasurable, ← Scores.Proof.spread_chi dim O, spread,
    Measure.restrict_map (Scores.Proof.measurable_spread O) m, Measure.restrict_prod_eq_prod_univ]
  congr 2
  refine Measure.restrict_congr_set ?_
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (Scores.Proof.chi_ae_pos 257),
    measurePreserving_snd.quasiMeasurePreserving.ae (sphereLaw_ae_norm 257)] with x h1 h2
  refine propext ?_
  change x ∈ Set.Ioc _ _ ×ˢ Set.univ ↔ edge 0 < ‖x.1 • O x.2‖ ∧ ‖x.1 • O x.2‖ ≤ edge 16
  simp [norm_smul, h2, abs_of_pos h1]

/-- The latent has at most `e_c` times the standard normal density. -/
theorem latent_bounded (O : Vec 257 ≃ₗᵢ[ℝ] Vec 257) (σ : ℤ) : Scores.Bounded (m := 256) cutFactor (latent O σ) :=
  ⟨(latentHolds.2.2 O σ).1, (latentHolds.2.2 O σ).2 ▸ Measure.le_iff'.2 fun s => mul_le_mul_right (Measure.restrict_le_self s) _⟩

end Pingo.Robust.Proof.Design
