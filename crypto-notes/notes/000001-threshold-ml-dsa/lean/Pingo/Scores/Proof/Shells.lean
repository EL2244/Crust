import Pingo.Scores.Statement.Shells
import Glaze.Proof.Sphere
import Common.Tools.Mean

/-! # Rank, shells and the latent -/
noncomputable section
namespace Pingo.Scores.Proof
open MeasureTheory ProbabilityTheory Finset Glaze
open Common hiding Vec
open scoped ENNReal

/-! ## The rank -/

theorem mean_interval (w : ℕ) (g : ℤ → ℝ≥0∞) :
    mean (interval 0 w) g = (∑ x ∈ Ico (0 : ℤ) (w + 1), g x) / (w + 1 : ℕ) := by
  rw [interval, mean_map', mean_unif, Fintype.card_fin]
  congr 1
  refine sum_bij (fun v _ => 0 + (v.val : ℤ)) (fun v _ => ?_) (fun a _ b _ h => Fin.ext (by omega)) (fun x hx => ?_) fun _ _ => rfl
  · have := v.2; rw [mem_Ico]; omega
  · rw [mem_Ico] at hx
    exact ⟨⟨x.toNat, by omega⟩, mem_univ _, by simp only []; omega⟩

theorem mean_shift (g : ℤ → ℝ≥0∞) : mean shift g = (∑ x ∈ Ico (0 : ℤ) (2 ^ 32), g x) / 2 ^ 32 := by
  rw [shift, mean_interval]; norm_num [ranks]

theorem rank_comm (a b : ℤ) : rank a b = rank b a := by rw [rank, rank, add_comm]

theorem map_rank (a : ℤ) : shift.map (rank a) = shift := ext_mean fun g => by
  suffices h : ∑ x ∈ Ico (0 : ℤ) (2 ^ 32), g (rank a x) = ∑ x ∈ Ico (0 : ℤ) (2 ^ 32), g x by
    rw [mean_map, mean_shift, mean_shift, h]
  refine sum_bij' (fun x _ => rank a x) (fun x _ => rank (-a) x) (fun x _ => ?_) (fun x _ => ?_) (fun x hx => ?_)
    (fun x hx => ?_) fun _ _ => rfl <;> simp only [mem_Ico, rank, ranks] at * <;> push_cast <;> omega

theorem rankUniform : RankUniform := fun a =>
  ⟨map_rank a, by simpa only [← rank_comm a] using map_rank a⟩

theorem start_anti : Antitone start := antitone_nat_of_succ_le fun l => by
  rcases lt_or_ge l 16 with h | h
  · revert l; decide
  · rw [start, List.getD_eq_default _ _ (by simp only [List.length]; omega)]; exact Nat.zero_le _
theorem start_lt : ∀ l < 16, start (l + 1) < start l := by decide
theorem start_zero : start 0 = 2 ^ 32 := rfl
theorem start_of_le {l : ℕ} (h : 16 ≤ l) : start l = 0 := List.getD_eq_default _ _ (by simp only [List.length]; omega)

theorem le_shell {r : ℤ} (h0 : 0 ≤ r) (h1 : r < ranks) (l : ℕ) : l ≤ shell r ↔ r < start l := by
  have up : ∀ k, r < start k → k ≤ shell r := fun k hk => by
    have k15 : k ≤ 15 := by
      by_contra c
      rw [start_of_le (by omega)] at hk; omega
    calc k = #(Icc 1 k) := by simp
      _ ≤ _ := card_le_card fun j hj => mem_filter.2 ⟨mem_Icc.2 ⟨(mem_Icc.1 hj).1, (mem_Icc.1 hj).2.trans k15⟩,
        hk.trans_le (by exact_mod_cast start_anti (mem_Icc.1 hj).2)⟩
  refine ⟨fun h => ?_, up l⟩
  by_contra c
  rcases Nat.eq_zero_or_pos l with rfl | l0
  · exact c h1
  · have : shell r ≤ #(Icc 1 (l - 1)) := card_le_card fun j hj => mem_Icc.2 ⟨(mem_Icc.1 (mem_filter.1 hj).1).1, by
      by_contra d
      exact c ((mem_filter.1 hj).2.trans_le (by exact_mod_cast start_anti (by omega)))⟩
    rw [Nat.card_Icc] at this; omega

theorem shell_lt (r : ℤ) : shell r < 16 := (card_filter_le _ _).trans_lt (by simp)

theorem shellLargest : ShellLargest := fun r h0 h1 =>
  ⟨shell_lt r, le_shell h0 h1, not_lt.1 fun c => by have := (le_shell h0 h1 _).2 c; omega, (le_shell h0 h1 _).1 le_rfl⟩

theorem chance_anti : Antitone chance := fun _ _ h =>
  div_le_div_of_nonneg_right (Nat.cast_le.2 (start_anti h)) (Nat.cast_nonneg _)
theorem chance_zero : chance 0 = 1 := by rw [chance, start_zero, div_self (by norm_num [ranks])]
theorem chance_of_le {l : ℕ} (h : 16 ≤ l) : chance l = 0 := by rw [chance, start_of_le h]; simp
theorem chance_lt {l : ℕ} (h : l < 16) : chance (l + 1) < chance l :=
  div_lt_div_of_pos_right (Nat.cast_lt.2 (start_lt l h)) (by norm_num [ranks])
theorem chance_mem (l : ℕ) : 0 ≤ chance l ∧ chance l ≤ 1 :=
  ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), chance_zero ▸ chance_anti (Nat.zero_le l)⟩

theorem map_shell (l : ℕ) : shift.map shell l = .ofReal (chance l - chance (l + 1)) := by
  have a : start (l + 1) ≤ start l := start_anti l.le_succ
  have b : start l ≤ 2 ^ 32 := start_anti (Nat.zero_le l)
  have e : {x ∈ Ico (0 : ℤ) (2 ^ 32) | shell x = l} = Ico (start (l + 1) : ℤ) (start l) := by
    ext x
    simp only [mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨h0, h1⟩, rfl⟩
      exact (shellLargest x h0 h1).2.2
    · rintro ⟨h0, h1⟩
      have x0 : 0 ≤ x := by omega
      have x1 : x < ranks := by simp only [ranks]; omega
      have := (le_shell x0 x1 l).2 h1
      have := mt (le_shell x0 x1 (l + 1)).1 (not_lt.2 h0)
      exact ⟨⟨x0, x1⟩, by omega⟩
  rw [← mean_ind_eq, mean_map, mean_shift, chance, chance, ← sub_div, ENNReal.ofReal_div_of_pos (by norm_num [ranks]),
    ← Nat.cast_sub a, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have s : ∑ x ∈ Ico (0 : ℤ) (2 ^ 32), ind (shell x = l) = #{x ∈ Ico (0 : ℤ) (2 ^ 32) | shell x = l} := by
    rw [card_filter, Nat.cast_sum]
    exact sum_congr rfl fun x _ => by by_cases h : shell x = l <;> simp [ind, h]
  rw [s, e, Int.card_Ico, show ((start l : ℤ) - start (l + 1)).toNat = start l - start (l + 1) by omega, ranks, Nat.cast_pow, Nat.cast_ofNat]

theorem shellChance : ShellChance := fun u l => by
  rw [show (fun σ => shell (rank u σ)) = shell ∘ rank u from rfl, ← PMF.map_comp, map_rank, map_shell]

/-- A measure that is chosen by the shell of a uniform rank. -/
theorem bind_shell {X : Type} [MeasurableSpace X] (ν : ℕ → Measure X) (σ : ℤ) :
    (shift.toMeasure.bind fun u => ν (shell (rank u σ))) = ∑ l ∈ range 16, ENNReal.ofReal (chance l - chance (l + 1)) • ν l := by
  ext s hs
  rw [Measure.bind_apply hs Measurable.of_discrete.aemeasurable, lintegral_countable', Measure.finset_sum_apply]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mul_comm _ (shift _), rank_comm _ σ]
  change mean shift (fun u => ν (shell (rank σ u)) s) = _
  rw [← mean_map shift (rank σ) fun r => ν (shell r) s, map_rank, ← mean_map shift shell fun l => ν l s, mean,
    tsum_eq_sum (s := range 16) fun l hl => ?_]
  · simp only [map_shell, Measure.smul_apply, smul_eq_mul]
  · have : 16 ≤ l := by simpa using hl
    rw [map_shell, chance_of_le this, chance_of_le (by omega), sub_zero, ENNReal.ofReal_zero, zero_mul]

/-! ## The chi distribution -/
variable {n : ℕ}

/-- The normaliser of the chi density. -/
def chiTotal (n : ℕ) : ℝ := (∫⁻ r in Set.Ioi 0, ENNReal.ofReal (chiDensity n r)).toReal

theorem chiTotal_pos (hn : 0 < n) : 0 < chiTotal n :=
  ENNReal.toReal_pos (polar_norms hn).2.2.1 (polar_norms hn).2.2.2
theorem continuous_chiDensity (n : ℕ) : Continuous (chiDensity n) := by unfold chiDensity; fun_prop
theorem chi_Iic_zero (n : ℕ) : chiLaw n (Set.Iic 0) = 0 := by
  rw [chiLaw, Measure.smul_apply, withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Set.Iic_inter_Ioi, Set.Ioc_self]; simp

theorem chi_Ioc (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) :
    (chiLaw n).real (Set.Ioc a b) = (∫ x in a..b, chiDensity n x) / chiTotal n := by
  have p : ∀ x ∈ Set.Ioc a b, 0 ≤ chiDensity n x := fun x hx =>
    mul_nonneg (pow_nonneg (ha.trans hx.1.le) _) (Real.exp_pos _).le
  rw [measureReal_def, chiLaw, Measure.smul_apply, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.2 (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi ha)),
    ← ofReal_integral_eq_lintegral_ofReal ((continuous_chiDensity n).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc p), smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc p), intervalIntegral.integral_of_le h, chiTotal, div_eq_inv_mul]

theorem tail_sub (hn : 0 < n) {a b : ℝ} (h : a ≤ b) : tail n a - tail n b = (chiLaw n).real (Set.Ioc a b) := by
  haveI := chiLaw_prob hn
  rw [tail, tail, ← Set.Ioc_union_Ioi_eq_Ioi h, measureReal_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi]; ring

theorem tail_zero (hn : 0 < n) : tail n 0 = 1 := by
  haveI := chiLaw_prob hn
  rw [tail, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, measureReal_def, chi_Iic_zero]; simp

theorem tail_eq (hn : 0 < n) {r : ℝ} (h : 0 ≤ r) : tail n r = 1 - (∫ x in (0 : ℝ)..r, chiDensity n x) / chiTotal n := by
  rw [← chi_Ioc hn le_rfl h, ← tail_sub hn h, tail_zero hn]; ring

theorem tail_anti (hn : 0 < n) : Antitone (tail n) := fun a b h => by
  have := tail_sub hn h; have := measureReal_nonneg (μ := chiLaw n) (s := Set.Ioc a b); linarith

theorem tail_lt (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (h : a < b) : tail n b < tail n a := by
  have := tail_sub hn h.le
  rw [chi_Ioc hn ha h.le] at this
  have := div_pos (intervalIntegral.intervalIntegral_pos_of_pos_on ((continuous_chiDensity n).intervalIntegrable a b)
    (fun x hx => mul_pos (pow_pos (ha.trans_lt hx.1) _) (Real.exp_pos _)) h) (chiTotal_pos hn)
  linarith

theorem exists_radius (hn : 0 < n) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) : ∃ r, 0 ≤ r ∧ tail n r = t := by
  haveI := chiLaw_prob hn
  obtain ⟨b, b0, hb⟩ : ∃ b, 0 ≤ b ∧ tail n b ≤ t := by
    have l := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_Iic_atTop (chiLaw n))
    rw [measure_univ, ENNReal.toReal_one] at l
    obtain ⟨b, hb, b0⟩ := ((l.eventually (lt_mem_nhds (sub_lt_self 1 h0))).and (Filter.eventually_ge_atTop 0)).exists
    refine ⟨b, b0, ?_⟩
    rw [tail, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
    exact sub_le_comm.1 (le_of_lt hb)
  have c : ContinuousOn (tail n) (Set.Icc 0 b) :=
    (continuous_const.sub ((intervalIntegral.continuous_primitive
      (fun a b => (continuous_chiDensity n).intervalIntegrable a b) 0).div_const _)).continuousOn.congr
      fun r hr => tail_eq hn hr.1
  obtain ⟨r, hr, e⟩ := intermediate_value_Icc' b0 c ⟨hb, h1.trans_eq (tail_zero hn).symm⟩
  exact ⟨r, hr.1, e⟩

theorem cut_mem : 0 < cut ∧ cut < 1 := by unfold cut; constructor <;> norm_num

theorem edge_spec (hn : 0 < n) (l : ℕ) : 0 ≤ edge n l ∧ tail n (edge n l) = cut + (1 - cut) * chance l := by
  have c := cut_mem; have p := chance_mem l
  obtain ⟨r, r0, e⟩ := exists_radius hn (t := cut + (1 - cut) * chance l) (by nlinarith) (by nlinarith)
  have : edge n l = r := IsLeast.csInf_eq ⟨⟨r0, e.le⟩, fun s hs => not_lt.1 fun h => (tail_lt hn hs.1 h).not_ge (e ▸ hs.2)⟩
  rw [this]; exact ⟨r0, e⟩

theorem edge_le (hn : 0 < n) {l : ℕ} {r : ℝ} (r0 : 0 ≤ r) (h : tail n r ≤ cut + (1 - cut) * chance l) : edge n l ≤ r :=
  not_lt.1 fun c => (tail_lt hn r0 c).not_ge ((edge_spec hn l).2 ▸ h)
theorem lt_edge (hn : 0 < n) {l : ℕ} {r : ℝ} (h : cut + (1 - cut) * chance l < tail n r) : r < edge n l :=
  not_le.1 fun c => h.not_ge ((edge_spec hn l).2 ▸ tail_anti hn c)

theorem edge_zero (hn : 0 < n) : edge n 0 = 0 :=
  le_antisymm (edge_le hn le_rfl (by rw [tail_zero hn, chance_zero]; linarith)) (edge_spec hn 0).1
theorem edge_mono (hn : 0 < n) : Monotone (edge n) := fun k l h => edge_le hn (edge_spec hn l).1 (by
  rw [(edge_spec hn l).2]; nlinarith [chance_anti h, cut_mem.2])
theorem edge_lt (hn : 0 < n) {l : ℕ} (h : l < 16) : edge n l < reach n l := lt_edge hn (by
  rw [(edge_spec hn l).2]; nlinarith [chance_lt h, cut_mem.2])
theorem reach_nonneg (hn : 0 < n) (l : ℕ) : 0 ≤ reach n l := (edge_spec hn _).1

theorem chi_edges (hn : 0 < n) {k l : ℕ} (h : k ≤ l) :
    chiLaw n (Set.Ioc (edge n k) (edge n l)) = .ofReal ((1 - cut) * (chance k - chance l)) := by
  haveI := chiLaw_prob hn
  rw [← ofReal_measureReal, ← tail_sub hn (edge_mono hn h), (edge_spec hn k).2, (edge_spec hn l).2]
  congr 1; ring

theorem chi_ae_pos (n : ℕ) : ∀ᵐ r ∂chiLaw n, 0 < r := by
  rw [ae_iff]; simp only [not_lt]; exact chi_Iic_zero n

theorem restrict_Iic (hn : 0 < n) :
    (chiLaw n).restrict (Set.Iic (reach n 15)) = (chiLaw n).restrict (Set.Ioc (edge n 0) (edge n 16)) :=
  Measure.restrict_congr_set ((chi_ae_pos n).mono fun r hr => propext ⟨fun h => ⟨edge_zero hn ▸ hr, h⟩, fun h => h.2⟩)

theorem cutChi_eq (hn : 0 < n) : cutChi n = ENNReal.ofReal cutFactor • (chiLaw n).restrict (Set.Iic (reach n 15)) := by
  rw [cutChi, ProbabilityTheory.cond, ← Measure.restrict_apply_univ, restrict_Iic hn, Measure.restrict_apply_univ,
    chi_edges hn (by norm_num), chance_zero, chance_of_le le_rfl, sub_zero, mul_one, cutFactor,
    ENNReal.ofReal_inv_of_pos (sub_pos.2 cut_mem.2)]

theorem edges : Edges := fun n hn => by
  refine ⟨edge_zero hn, fun l => edge_lt hn, fun l hl => ?_, ?_⟩
  · have c := sub_pos.2 cut_mem.2
    rw [measureReal_def, cutChi_eq hn, Measure.smul_apply, Measure.restrict_apply measurableSet_Ioi, Set.Ioi_inter_Iic, reach,
      chi_edges hn hl, chance_of_le (l := 15 + 1) le_rfl, sub_zero, smul_eq_mul, cutFactor, ← ENNReal.ofReal_mul (inv_pos.2 c).le,
      inv_mul_cancel_left₀ c.ne', ENNReal.toReal_ofReal (chance_mem l).1]
  · rw [reach, (edge_spec hn _).2, chance_of_le le_rfl, mul_zero, add_zero]

theorem smul_within (hn : 0 < n) {l : ℕ} (h : l < 16) : ENNReal.ofReal (chance l - chance (l + 1)) • within n l =
    ENNReal.ofReal cutFactor • (chiLaw n).restrict (Set.Ioc (edge n l) (edge n (l + 1))) := by
  have c := sub_pos.2 cut_mem.2; have p := sub_pos.2 (chance_lt h)
  rw [within, ProbabilityTheory.cond, reach, chi_edges hn l.le_succ, smul_smul, ← ENNReal.ofReal_inv_of_pos (mul_pos c p),
    ← ENNReal.ofReal_mul p.le, cutFactor]
  congr 2; field_simp

theorem sum_restrict (hn : 0 < n) (k : ℕ) : ∑ l ∈ range k, (chiLaw n).restrict (Set.Ioc (edge n l) (edge n (l + 1))) =
    (chiLaw n).restrict (Set.Ioc (edge n 0) (edge n k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, ← Measure.restrict_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
      Set.Ioc_union_Ioc_eq_Ioc (edge_mono hn k.zero_le) (edge_mono hn k.le_succ)]

theorem sum_within (hn : 0 < n) : ∑ l ∈ range 16, ENNReal.ofReal (chance l - chance (l + 1)) • within n l = cutChi n := by
  rw [sum_congr rfl fun l hl => smul_within hn (mem_range.1 hl), ← smul_sum, sum_restrict hn, cutChi_eq hn, restrict_Iic hn]

theorem radius : Radius := fun n σ hn => by rw [bind_shell, sum_within hn]

/-! ## The latent -/

/-- The latent for a radius from `ν`. -/
def spread (O : Vec n ≃ₗᵢ[ℝ] Vec n) (ν : Measure ℝ) : Measure (Vec n) := (ν.prod (sphereLaw n)).map fun x => x.1 • O x.2

theorem measurable_spread (O : Vec n ≃ₗᵢ[ℝ] Vec n) : Measurable fun x : ℝ × Vec n => x.1 • O x.2 := by fun_prop

theorem spread_apply (hn : 0 < n) (O : Vec n ≃ₗᵢ[ℝ] Vec n) (ν : Measure ℝ) {s : Set (Vec n)} (hs : MeasurableSet s) :
    spread O ν s = ∫⁻ r, sphereLaw n {u | r • O u ∈ s} ∂ν := by
  haveI := sphereLaw_prob hn
  rw [spread, Measure.map_apply (measurable_spread O) hs, Measure.prod_apply (measurable_spread O hs)]; rfl

theorem spread_sum (hn : 0 < n) (O : Vec n ≃ₗᵢ[ℝ] Vec n) (c : ℕ → ℝ≥0∞) (ν : ℕ → Measure ℝ) (t : Finset ℕ) :
    ∑ l ∈ t, c l • spread O (ν l) = spread O (∑ l ∈ t, c l • ν l) := by
  ext s hs
  simp only [Measure.finset_sum_apply, Measure.smul_apply, spread_apply hn O _ hs, lintegral_finset_sum_measure,
    lintegral_smul_measure]

theorem spread_le (hn : 0 < n) (O : Vec n ≃ₗᵢ[ℝ] Vec n) {c : ℝ≥0∞} {ν ν' : Measure ℝ} (h : ν ≤ c • ν') :
    spread O ν ≤ c • spread O ν' := Measure.le_iff.2 fun s hs => by
  rw [Measure.smul_apply, spread_apply hn O _ hs, spread_apply hn O _ hs, ← lintegral_smul_measure]
  exact lintegral_mono' h le_rfl

theorem spread_chi (hn : 0 < n) (O : Vec n ≃ₗᵢ[ℝ] Vec n) : spread O (chiLaw n) = stdGaussian (Vec n) := by
  haveI := chiLaw_prob hn; haveI := sphereLaw_prob hn
  have e : (chiLaw n).prod (sphereLaw n) = ((chiLaw n).prod (sphereLaw n)).map (Prod.map id O) := by
    rw [← Measure.map_prod_map _ _ measurable_id O.continuous.measurable, Measure.map_id, sphereInvariant]
  rw [← polar n hn, e, Measure.map_map (by fun_prop) (by fun_prop)]; rfl

theorem spread_prob (hn : 0 < n) (O : Vec n ≃ₗᵢ[ℝ] Vec n) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (spread O ν) :=
  haveI := sphereLaw_prob hn
  (Measure.isProbabilityMeasure_map_iff (measurable_spread O).aemeasurable).2 inferInstance

theorem cutChi_prob (hn : 0 < n) : IsProbabilityMeasure (cutChi n) := ⟨by
  have c := sub_pos.2 cut_mem.2
  rw [cutChi_eq hn, restrict_Iic hn, Measure.smul_apply, Measure.restrict_apply_univ, chi_edges hn (by norm_num), chance_zero,
    chance_of_le le_rfl, sub_zero, mul_one, smul_eq_mul, cutFactor, ← ENNReal.ofReal_mul (inv_pos.2 c).le,
    inv_mul_cancel₀ c.ne', ENNReal.ofReal_one]⟩

theorem latent_eq (hn : 0 < n) (O : Vec n ≃ₗᵢ[ℝ] Vec n) (σ : ℤ) : latent n O σ = spread O (cutChi n) := by
  rw [← sum_within hn, ← spread_sum hn, ← bind_shell (fun l => spread O (within n l)) σ]; rfl

theorem latentDensity : LatentDensity := fun n O σ hn => by
  haveI := chiLaw_prob hn; haveI := sphereLaw_prob hn; haveI := cutChi_prob hn
  have e : latent n O σ = ENNReal.ofReal cutFactor • (stdGaussian (Vec n)).restrict (Metric.closedBall 0 (reach n 15)) := by
    rw [latent_eq hn, cutChi_eq hn, spread, Measure.prod_smul_left, Measure.map_smul _ (measurable_spread O).aemeasurable, ← spread_chi hn O, spread,
      Measure.restrict_map (measurable_spread O) measurableSet_closedBall, Measure.restrict_prod_eq_prod_univ]
    congr 2
    refine Measure.restrict_congr_set ?_
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (chi_ae_pos n),
      measurePreserving_snd.quasiMeasurePreserving.ae (sphereLaw_ae_norm n)] with x h1 h2
    refine propext ?_
    change x ∈ Set.Iic _ ×ˢ Set.univ ↔ x.1 • O x.2 ∈ Metric.closedBall 0 _
    simp [norm_smul, h2, abs_of_pos h1]
  refine ⟨latent_eq hn O σ ▸ spread_prob hn O _, e, e ▸ Measure.le_iff'.2 fun s => ?_⟩
  exact mul_le_mul_right (Measure.restrict_le_self s) _

end Pingo.Scores.Proof
