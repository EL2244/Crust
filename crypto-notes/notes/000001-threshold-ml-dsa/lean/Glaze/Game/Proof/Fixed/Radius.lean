import Glaze.Game.Proof.Fixed.RadiusCell
import Common.Tools.Mean

/-! # A radius behind each word

The words with one rounding share out the radii with this rounding in their order, each with the same chance. -/
noncomputable section
namespace Glaze.Game.Fixed
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Prem Finset Classical Function
open scoped ENNReal
namespace Radius
variable {s : ℕ} {k : ℤ}

theorem measurable_cell (k : ℤ) : MeasurableSet (cellOf ⁻¹' {k}) := measurable_cellOf (measurableSet_singleton k)
theorem within_cell (h : s < 63) (l : Live s k) : within s (cellOf ⁻¹' {k}) = .ofReal (mass s k) := by
  have e : Set.Ico (endAt s) (endAt (s + 1)) ∩ cellOf ⁻¹' {k} = Set.Ico (endAt s) (endAt (s + 1)) ∩ Set.Ico (lo s k) (hi s k) :=
    Set.ext fun r => by simp only [Set.mem_inter_iff, mem_cell, Set.mem_preimage, Set.mem_singleton_iff]; tauto
  rw [within_le h, e, ← within_le h, within_Ico h (x := lo s k) (y := hi s k) (le_max_left ..)
    (by linarith [(length_mem h l).1, show (0 : ℝ) < 2⁻¹ ^ 18 by positivity]) (min_le_left ..), mass]

theorem slack_le {w : ℝ} (w0 : 0 < w) (l : Live s k → w ≤ hi s k - lo s k) :
    0 ≤ slack s k ∧ slack s k ≤ (if Mid k then 2.03 else 49) * 2⁻¹ ^ 64 / w := by
  have p : (0 : ℝ) < (if Mid k then 2.03 else 49) * 2⁻¹ ^ 64 := by split_ifs <;> positivity
  rw [slack]
  by_cases c : Live s k
  · rw [if_pos c]; exact ⟨div_nonneg p.le (w0.le.trans (l c)), div_le_div_of_nonneg_left p.le w0 (l c)⟩
  · rw [if_neg c]; exact ⟨le_rfl, by positivity⟩
theorem slack_mem (h : s < 63) (k : ℤ) : 0 ≤ slack s k ∧ slack s k ≤ 49 * 2⁻¹ ^ 46 :=
  (slack_le (w := 2⁻¹ ^ 18) (by positivity) fun l => (length_mem h l).1).imp_right fun c => c.trans (by split_ifs <;> norm_num)

theorem outside_real (h : s < 63) : (within s).real (Set.Icc 12 21)ᶜ ≤ 2⁻¹ ^ 20 :=
  ENNReal.toReal_le_of_le_ofReal (by positivity) (outside h)

theorem slack_cell (h : s < 63) (hm : Live s k → mass s k ≤ 132 * (hi s k - lo s k)) :
    (within s).real (cellOf ⁻¹' {k}) * slack s k ^ 2 ≤ 38 * 2⁻¹ ^ 106 := by
  have := within_prob h
  obtain ⟨s0, s1⟩ := slack_mem h k
  by_cases l : Live s k
  swap; · rw [slack, if_neg l]; norm_num
  by_cases c : Mid k
  · have len := (length_mem h l).1
    have p : 0 < hi s k - lo s k := lt_of_lt_of_le (by positivity) len
    have m : (within s).real (cellOf ⁻¹' {k}) ≤ 132 * (hi s k - lo s k) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) ((within_cell h l).trans_le (ENNReal.ofReal_le_ofReal (hm l)))
    refine (mul_le_mul_of_nonneg_right m (sq_nonneg _)).trans ?_
    rw [slack, if_pos l, if_pos c, div_pow, sq (hi s k - lo s k), ← div_div, mul_assoc, mul_div_cancel₀ _ p.ne', ← mul_div_assoc,
      div_le_iff₀ p]
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left len (by positivity))
  · have m := (measureReal_mono (μ := within s) (s₁ := cellOf ⁻¹' {k}) fun r hr b => c (hr ▸ mid_of_mem b)).trans (outside_real h)
    exact (mul_le_mul m (pow_le_pow_left₀ s0 s1 2) (sq_nonneg _) (by positivity)).trans (by norm_num)

theorem moment (h : s < 63) (hm : ∀ k, Live s k → mass s k ≤ 132 * (hi s k - lo s k)) :
    ∫ r, slack s (cellOf r) ^ 2 ∂within s ≤ 78 * 2⁻¹ ^ 106 := by
  have := within_prob h
  have i {t : Set ℝ} (ht : MeasurableSet t) (c : ℝ) : Integrable (t.indicator fun _ => c) (within s) := (integrable_const c).indicator ht
  have out : MeasurableSet (Set.Icc (12 : ℝ) 21)ᶜ := measurableSet_Icc.compl
  have n (t : Set ℝ) (c r : ℝ) : 0 ≤ t.indicator (fun _ => c ^ 2) r := Set.indicator_nonneg (fun _ _ => sq_nonneg c) r
  refine (integral_mono_of_nonneg (g := fun r => ((2.03 * 2⁻¹ ^ 54) ^ 2 + (Set.Icc 12 21)ᶜ.indicator (fun _ => (49 * 2⁻¹ ^ 54) ^ 2) r) +
    ((cellOf ⁻¹' {cellOf (endAt s)}).indicator (fun _ => slack s (cellOf (endAt s)) ^ 2) r +
      (cellOf ⁻¹' {cellOf (endAt (s + 1))}).indicator (fun _ => slack s (cellOf (endAt (s + 1))) ^ 2) r))
    (.of_forall fun r => sq_nonneg _) (((integrable_const _).add (i out _)).add ((i (measurable_cell _) _).add (i (measurable_cell _) _)))
    (.of_forall fun r => ?_)).trans ?_
  · dsimp only
    have n1 := n (Set.Icc 12 21)ᶜ (49 * 2⁻¹ ^ 54) r
    have n2 := n (cellOf ⁻¹' {cellOf (endAt s)}) (slack s (cellOf (endAt s))) r
    have n3 := n (cellOf ⁻¹' {cellOf (endAt (s + 1))}) (slack s (cellOf (endAt (s + 1)))) r
    have n4 := sq_nonneg (2.03 * 2⁻¹ ^ 54 : ℝ)
    by_cases a : cellOf r = cellOf (endAt s)
    · rw [Set.indicator_of_mem (show r ∈ cellOf ⁻¹' {cellOf (endAt s)} from a), a]; linarith
    by_cases b : cellOf r = cellOf (endAt (s + 1))
    · rw [Set.indicator_of_mem (show r ∈ cellOf ⁻¹' {cellOf (endAt (s + 1))} from b), b]; linarith
    obtain ⟨s0, s1⟩ := slack_le (k := cellOf r) (w := 2⁻¹ ^ 10) (by positivity) fun l =>
      (((length_mem h l).2.resolve_right fun c => c.elim a b)).ge
    have s2 := pow_le_pow_left₀ s0 s1 2
    split_ifs at s2 with c
    · linarith [s2.trans_eq (show _ = (2.03 * 2⁻¹ ^ 54 : ℝ) ^ 2 by norm_num)]
    · rw [Set.indicator_of_mem (show r ∈ (Set.Icc 12 21)ᶜ from fun b => c (mid_of_mem b))]
      linarith [s2.trans_eq (show _ = (49 * 2⁻¹ ^ 54 : ℝ) ^ 2 by norm_num)]
  · rw [integral_add ((integrable_const _).fun_add (i out _)) ((i (measurable_cell _) _).fun_add (i (measurable_cell _) _)),
      integral_add (integrable_const _) (i out _), integral_add (i (measurable_cell _) _) (i (measurable_cell _) _), integral_const,
      integral_indicator_const _ out, integral_indicator_const _ (measurable_cell _), integral_indicator_const _ (measurable_cell _),
      probReal_univ]
    simp only [smul_eq_mul]
    exact (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_right (outside_real h) (sq_nonneg _)) _)
      (add_le_add (slack_cell h (hm _)) (slack_cell h (hm _)))).trans (by norm_num)

theorem map_unif {N : ℕ} [Nonempty (Fin N)] (key : Fin N → ℤ) (k : ℤ) :
    (Common.unif (Fin N)).map key k = .ofReal (#{u | key u = k} / N) := by
  have p : (0 : ℝ) < N := by exact_mod_cast Fin.pos_iff_nonempty.2 inferInstance
  rw [PMF.map_apply, tsum_fintype, ENNReal.ofReal_div_of_pos p, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  simp only [unif_apply, Fintype.card_fin, eq_comm (a := k), ← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]

theorem exists_behind (hS : Second) (h : s < 63) {N : ℕ} [Nonempty (Fin N)] (hN : (N : ℝ) = 2 ^ 128) {x rad : Fin N → ℝ}
    (x0 : ∀ u, 0 ≤ x u) (hx : ∀ u, level s (x u) = u.val / 2 ^ 128) (near : ∀ u, |rad u - x u| ≤ 2⁻¹ ^ 64) :
    ∃ (behind : _ → Measure ℝ) (f : ℝ → ℝ≥0∞), Behind (Common.unif (Fin N)) behind (within s) f ∧ (∀ r, f r ^ (16384 : ℝ) ≤ 2) ∧
      ∫⁻ r, f r ^ (16384 : ℝ) ∂within s ≤ .ofReal (exp (16383 * 2 ^ (-86.5 : ℝ))) ∧ ∀ u, ∀ᵐ r ∂(behind u), 0 ≤ r ∧ r ≤ 23.6 ∧
        round (2 ^ 10 * r) = round (2 ^ 10 * rad u) ∧ |r - x u| ≤ if r ∈ Set.Icc 12 21 then 1.01 * 2⁻¹ ^ 64 else 2⁻¹ ^ 57 := by
  have := within_prob h
  have a := (ends_mem h.le).1
  have b := (ends_mem (s := s + 1) h).2.1
  let key (u : Fin N) := cellOf (rad u)
  let U (k : ℤ) : Finset (Fin N) := {u | key u = k}
  have own (u) : u ∈ U (key u) := mem_filter.2 ⟨mem_univ _, rfl⟩
  have cell (k) (l : Live s k) := cell h l hN x0 hx near (U := U k) fun u => by simp only [U, key, mem_filter, mem_univ, true_and]
  have live (u) : Live s (key u) := live_of_near h (le_of_level h (x0 u) (by rw [level_low, hx]; positivity))
    (le_of_level h (end_spec _).1 (by
      rw [level_high h, hx, div_le_one (by positivity), ← hN]; exact_mod_cast u.2.le)) (near u)
  let P := (Common.unif (Fin N)).map key
  let g (k : ℤ) := P k / within s (cellOf ⁻¹' {k})
  have mg : Measurable fun r => g (cellOf r) := (Measurable.of_discrete (f := g)).comp measurable_cellOf
  have eg (k) (l : Live s k) : g k = .ofReal (#(U k) / 2 ^ 128 / mass s k) := by
    rw [ENNReal.ofReal_div_of_pos (cell k l).1, ← within_cell h l, ← hN, ← map_unif]
  have ae : ∀ᵐ r ∂within s, .ofReal (1 - slack s (cellOf r)) ≤ g (cellOf r) ∧ g (cellOf r) ≤ .ofReal (1 + slack s (cellOf r)) :=
    (ae_cond_mem measurableSet_Ico).mono fun r hr => by
      obtain ⟨c0, -, -, c, -⟩ := cell _ (live_of_mem hr)
      obtain ⟨c1, c2⟩ := abs_le.1 c
      rw [eg _ (live_of_mem hr)]
      exact ⟨ENNReal.ofReal_le_ofReal ((le_div_iff₀ c0).2 (by linarith)), ENNReal.ofReal_le_ofReal ((div_le_iff₀ c0).2 (by linarith))⟩
  obtain ⟨f, mf, f1, f2, f3⟩ := hS ℝ (within s) ((within s).withDensity fun r => g (cellOf r)) (fun r => slack s (cellOf r)) 0
    ((Measurable.of_discrete (f := slack s)).comp measurable_cellOf)
    (fun r => (slack_mem h _).imp_right fun c => c.trans (by norm_num)) le_rfl (by
      rw [withDensity_apply _ .univ, Measure.restrict_univ, ← lintegral_map Measurable.of_discrete measurable_cellOf,
        lintegral_countable', add_zero, ENNReal.ofReal_one, ← P.tsum_coe]
      refine ENNReal.tsum_le_tsum fun k => ?_
      rw [Measure.map_apply measurable_cellOf (measurableSet_singleton k), mul_comm]
      exact ENNReal.mul_div_le) fun t ht => by
      rw [withDensity_apply _ ht]
      exact ⟨lintegral_mono_ae (ae_restrict_of_ae (ae.mono fun _ c => c.1)), lintegral_mono_ae (ae_restrict_of_ae (ae.mono fun _ c => c.2))⟩
  let y (k : ℤ) (j : ℝ) := level s (lo s k) + j / #(U k) * mass s k
  have ymono (k) (l : Live s k) {i j : ℝ} (c : i ≤ j) : y k i ≤ y k j :=
    add_le_add_right (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right c (Nat.cast_nonneg _)) (cell k l).1.le) _
  have ymem (k) (l : Live s k) {j : ℝ} (j0 : 0 ≤ j) (j1 : j ≤ #(U k)) : level s (lo s k) ≤ y k j ∧ y k j ≤ level s (hi s k) ∧
      0 ≤ atLevel s (y k j) ∧ level s (atLevel s (y k j)) = y k j := by
    have n : (0 : ℝ) < #(U k) := by exact_mod_cast (cell k l).2.2.1
    have p := ymono k l j0
    have q := ymono k l j1
    simp only [y, zero_div, zero_mul, add_zero, div_self n.ne', one_mul, mass, add_sub_cancel] at p q
    exact ⟨p, q, atLevel_spec h ((level_ends h k).1.trans p) (le_trans q (level_ends h k).2)⟩
  let j (u : Fin N) : ℝ := rank (U (key u)) u
  have j1 (u) : j u + 1 ≤ #(U (key u)) := by simp only [j]; exact_mod_cast rank_lt (own u)
  have j0 (u) : 0 ≤ j u := Nat.cast_nonneg _
  have y0 (u) := ymem _ (live u) (j0 u) (by linarith [j1 u])
  have y1 (u) := ymem _ (live u) (j := j u + 1) (by linarith [j0 u]) (j1 u)
  let I (u : Fin N) := Set.Ico (atLevel s (y (key u) (j u))) (atLevel s (y (key u) (j u + 1)))
  have left (u) : lo s (key u) ≤ atLevel s (y (key u) (j u)) := le_of_level h (y0 u).2.2.1 ((y0 u).1.trans_eq (y0 u).2.2.2.symm)
  have right (u) : atLevel s (y (key u) (j u + 1)) ≤ hi s (key u) := le_of_level h
    (le_min (end_spec _).1 (by linarith [(live u).2]))
    ((y1 u).2.2.2.trans_le (y1 u).2.1)
  have sub (u) : I u ⊆ Set.Ico (lo s (key u)) (hi s (key u)) := Set.Ico_subset_Ico (left u) (right u)
  have size (u) : within s (I u) = .ofReal (mass s (key u) / #(U (key u))) := by
    rw [within_Ico h ((le_max_left ..).trans (left u)) (le_of_level h (y1 u).2.2.1 (by
      rw [(y0 u).2.2.2, (y1 u).2.2.2]; exact ymono _ (live u) (by linarith))) ((right u).trans (min_le_left ..)), (y0 u).2.2.2,
      (y1 u).2.2.2]
    congr 1; simp only [y]; ring
  have pos (u) : 0 < mass s (key u) / #(U (key u)) := div_pos (cell _ (live u)).1 (by linarith [j0 u, j1 u])
  have apart (u v) (l : u < v) : Disjoint (I u) (I v) := Set.disjoint_left.2 fun r p q => by
    have e : key u = key v := (mem_cell.1 (sub u p)).2.symm.trans (mem_cell.1 (sub v q)).2
    have c : j u + 1 ≤ j v := by simp only [j, ← e]; exact_mod_cast rank_lt_rank (own u) l
    refine (p.2.trans_le (le_of_level h (y0 v).2.2.1 ?_)).not_ge q.1
    rw [(y0 v).2.2.2, (y1 u).2.2.2, ← e]; exact ymono _ (live u) c
  refine ⟨fun u => (within s)[|I u], f, ⟨fun u => cond_isProbabilityMeasure (size u ▸ (ENNReal.ofReal_pos.2 (pos u)).ne'), mf,
    fun t ht => ?_⟩, fun r => ?_, f3.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by norm_num)))),
    fun u => (ae_cond_mem measurableSet_Ico).mono fun r hr => ?_⟩
  · rw [← f2 t ht, withDensity_apply _ ht]
    refine le_trans ?_ (lintegral_mono_set (Set.iUnion_subset fun u => Set.inter_subset_right (s := I u)))
    rw [lintegral_iUnion (fun u => measurableSet_Ico.inter ht) fun u v c => (c.lt_or_gt.elim (apart u v) fun l => (apart v u l).symm).mono
      Set.inter_subset_left Set.inter_subset_left]
    refine ENNReal.tsum_le_tsum fun u => le_of_eq ?_
    have m : MeasurableSet (I u) := measurableSet_Ico
    dsimp only
    rw [setLIntegral_congr_fun (m.inter ht) (g := fun _ => g (key u)) fun r hr => congrArg g (mem_cell.1 (sub u hr.1)).2,
      setLIntegral_const, cond_apply m, ← mul_assoc, size, eg _ (live u), unif_apply, Fintype.card_fin,
      ← ENNReal.ofReal_natCast, hN, ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos (pos u),
      ← ENNReal.ofReal_mul (by positivity), inv_div]
    congr 2; ring
  · obtain ⟨s0, s1⟩ := slack_mem h (cellOf r)
    refine (ENNReal.rpow_le_rpow ((f1 r).trans (ENNReal.ofReal_le_ofReal ((add_comm ..).trans_le
      ((add_one_le_exp _).trans (exp_le_exp.2 s1))))) (by norm_num)).trans ?_
    rw [ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul, ← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (exp_small (by norm_num) (by norm_num) (by norm_num))
  · have p : (0.7 * 2⁻¹ ^ 86 : ℝ) ≤ 2 ^ (-86.5 : ℝ) := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by
      rw [← rpow_natCast ((2 : ℝ) ^ _), ← rpow_mul zero_le_two, show (-86.5 : ℝ) * (2 : ℕ) = -(173 : ℕ) by norm_num,
        rpow_neg zero_le_two, rpow_natCast]; norm_num)
    have := moment h fun k l => (cell k l).2.1
    refine le_trans ?_ p
    norm_num at this ⊢; linarith
  · obtain ⟨m, e⟩ := mem_cell.1 (sub u hr)
    obtain ⟨c0, -, -, -, c⟩ := cell _ (live u)
    have n : (0 : ℝ) < #(U (key u)) := by linarith [j0 u, j1 u]
    have p := level_mono h hr.1
    have q := level_mono h hr.2.le
    rw [(y0 u).2.2.2] at p
    rw [(y1 u).2.2.2] at q
    simp only [y] at p q
    refine ⟨by linarith [m.1], by linarith [m.2], e, (c u (own u) r (sub u hr)
      ((level s r - level s (lo s (key u))) / mass s (key u) * #(U (key u))) ?_ ?_ (by field_simp; ring)).trans ?_⟩
    · rw [← div_le_iff₀ n, le_div_iff₀ c0]; linarith
    · rw [← le_div_iff₀ n, div_le_iff₀ c0]; linarith
    · split_ifs with c1 c2 c2
      exacts [le_rfl, by norm_num, absurd (e ▸ mid_of_mem c2) c1, le_rfl]

end Radius

theorem radiusPart_of (hS : Second) : RadiusPart := fun s h => by
  have spec (u : Word 128) := Radius.atLevel_spec h (v := u.val / 2 ^ 128) (by positivity)
    ((div_le_one (by positivity)).2 (by exact_mod_cast u.2.le))
  refine ⟨(Radius.outside h).trans_eq ?_, fun rad near => Radius.exists_behind hS h (by norm_num) (fun u => (spec u).1)
    (fun u => (spec u).2) near⟩
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

end Glaze.Game.Fixed
