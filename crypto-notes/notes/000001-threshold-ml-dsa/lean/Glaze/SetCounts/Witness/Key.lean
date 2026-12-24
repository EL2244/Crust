import Glaze.SetCounts.Statement.KeyControls
import Glaze.SetCounts.Proof.Key.Joined
import Glaze.SetCounts.Proof.Rows
import Glaze.Counted.Proof.Ledger
/-! # Witnesses and controls on the key, the embedding and the join -/
set_option maxRecDepth 2000
noncomputable section
namespace SetCounts.Keys
open Common Common.Gauss Real Classical Function MeasureTheory ProbabilityTheory
open Glaze.Game.Joined
open JointTest (Chal)
open Finset hiding pi image
open scoped ENNReal NNReal

theorem facts : ∀ x ∈ table, (1 ≤ x.key.top ∧ 1 ≤ x.key.T ∧ x.key.T ≤ x.key.N ∧ 2 ≤ x.key.h ∧ x.key.h ≤ 5 ∧ x.key.top ≤ min x.key.m 9 ∧ x.key.m ≤ 9 ∧ x.key.m ≤ x.key.T) ∧
    (x.key.N < q ∧ x.inner ≤ 297 ∧ x.key.α' = x.key.α ∧ 0 < x.key.pools ∧ 556 ≤ x.key.bound) ∧
    (∀ p ∈ [(x.var.1, x.width.1), (x.var.2, x.width.2)], 0 < p.1 ∧ 0 < p.2 ∧ 0 < x.releases p.1 1 ∧ x.key.copies x.key.α p.2 + x.releases p.1 1 * p.2 ^ 2 ≤ 1) ∧
    (x.format = 65 → x.peak = 556 ∧ 32 * 1183 ^ 2 ≤ x.var.1 / 10 ∧ 1183 ^ 2 ≤ x.var.2 / 10 ∧ (x.dev.2.2 ≠ 0 → x.var.2 ≤ x.second x.dev.2.2)) := by decide +kernel
theorem range_of {x : Entry} (hx : x ∈ table) (h n first) : (x.keyOn h n first).InRange := by
  obtain ⟨⟨-, a, b, c, d, e, f, -⟩, ⟨-, -, α, -⟩, -⟩ := facts x hx
  refine ⟨a, b, c, d, e, f.trans (by norm_num), fun z hz k => ?_⟩
  have := (weights x hx).2.2.2.2.2 z hz
  simp only [Key.steps, Key.ρ, α, ite_self]; split_ifs
  exacts [this.1, this.2]
theorem large : ∀ x ∈ table, let κ := x.key; ∀ T' ∈ Icc (κ.N - κ.top + 1) κ.N, ∀ t ∈ Icc (T' - κ.T + 1) κ.m, ∑ z ∈ Icc 1 κ.top, ∑ j ∈ Icc 1 z,
    (κ.fold z * (t - 1).choose (j - 1) * (κ.m - t).choose (z - j) : ℕ) * (if j = 1 then 1 / (κ.fold z * z * κ.m.choose z) else 0 : ℚ) = 1 / t := by decide +kernel
theorem rowsMeet : RowsMeet := fun x hx => by
  obtain ⟨⟨h, -, -, -, -, -, m, mT⟩, ⟨N, inner, α, -⟩, parts, fmt⟩ := facts x hx
  refine ⟨h, fun n first => ⟨range_of hx h n first, N, m, inner, ⟨(weights x hx).1.elim fun _ w => ⟨_, w.1⟩, fun T' h => ⟨_, large x hx T' h⟩⟩, fun U hU k => ?_, fun f => ⟨?_, ?_, by simp [Entry.caps, pos_iff_ne_zero], fun U => funext fun k => ?_⟩⟩⟩
  · have e := precision_eq ⟨range_of hx h n first, hU⟩ k
    have one : ∃ p ∈ [(x.var.1, x.width.1), (x.var.2, x.width.2)], (if k.divNat.val < first then x.var.1 else x.var.2) = p.1 ∧ (x.keyOn h n first).ρ k = p.2 := by
      simp only [Key.ρ]; split_ifs <;> simp
    obtain ⟨p, hp, v, w⟩ := one
    obtain ⟨-, w0, r0, b⟩ := parts p hp
    simp only [α, ite_self, w] at e
    rw [Entry.load, v, w]
    have w' : (0 : ℝ) < p.2 := by exact_mod_cast w0
    refine ⟨by exact_mod_cast r0, ?_, w0⟩
    rw [le_div_iff₀ (by positivity), add_mul, e]
    exact_mod_cast b
  · exact Rat.cast_pos.2 (parts (x.var.1, x.width.1) (by simp)).1
  · exact Rat.cast_pos.2 (parts (x.var.2, x.width.2) (by simp)).1
  · simp only [SetCounts.first, Frame.first, Frame.sets, Frame.weight, Entry.load, Entry.releases, Entry.caps, Counted.Class.leak, (fmt f).1]
    rw [sum_congr rfl fun t ht => by rw [if_pos ((mem_Icc.1 ht).2.trans mT)]]
    split_ifs <;> push_cast <;> norm_num [Counted.Class.m]

section
variable {n : ℕ} {W : Type} [AddCommGroup W] [Fintype W] {F : Frame n W}
theorem signer_wins (fit : F.Fits) (even : F.Even) (s : Vec n ℤ) {l : F.Lane} {v : Vec n ℝ} {ch : Chal} (start : (Book.empty : Book F Unit).Starts l 1 v)
    (peak : ∀ j, Counted.power ch j ≤ F.peak) (room : F.peak ≤ F.bound) (low : F.chance ≤ 1) :
    mean (lawWith (firstHalf s) (signer l v ch (F.image (scale ch s))) .empty) (fun x => if x.1 then 1 else 0) = 1 := by
  refine (mean_congr _ fun x hx => if_pos ?_).trans (mean_const ..)
  simp only [signer, lawWith, firstHalf, if_pos start, PMF.mem_support_bind_iff] at hx
  obtain ⟨_, a, hx⟩ := hx
  obtain rfl := (PMF.mem_support_pure_iff ..).1 a
  have arms : (Book.empty.started l 1 v : Book F Unit).arms l ⟨ch, 0, 0, pure (), fun _ _ => True⟩ = some ⟨1, l.elim (fun _ => F.p 1) fun _ => 1 / (1 : ℕ), v, []⟩ := by
    simp only [Book.arms, Book.started, update_self]
    exact Option.filter_some.trans (if_pos (@decide_eq_true _ (_) ⟨peak, by rw [← mean_ind]; simpa [ind, mean_const] using low⟩))
  simp only [arms, Option.elim_some] at hx
  obtain ⟨_, a, hx⟩ := hx
  obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 a
  have rel : ((Book.empty.started l 1 v : Book F Unit).armed l ⟨1, l.elim (fun _ => F.p 1) fun _ => 1 / (1 : ℕ), v, []⟩ ⟨ch, 0, 0, pure (), fun _ _ => True⟩ w.1).releases l 0 =
      some (⟨1, l.elim (fun _ => F.p 1) fun _ => 1 / (1 : ℕ), v, [(⟨ch, 0, 0, pure (), fun _ _ => True⟩, w.1)]⟩, ⟨ch, 0, 0, pure (), fun _ _ => True⟩, w.1) := by
    simp only [Book.releases, Book.armed, update_self, Book.started, Book.empty]
    exact if_pos fun _ k _ j => by simpa using (peak j).trans room
  simp only [rel, Option.elim_some] at hx
  obtain ⟨_, a, hx⟩ := hx
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 a
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hx
  refine ⟨w, rfl, z, rfl, ?_⟩
  have fits := (release n W Unit F fit even _ s _ w.1 le_rfl start.2.2.1).support_subset hz
  have wide := wide_le fit start.2.2.1 (t := 1) le_rfl
  refine (fun this => ?_) (given_passes (event_ne_zero_iff.2 ?_) fits)
  · rw [last_iff] at this; simpa [add_comm] using this
  · obtain ⟨y, hy⟩ : ∃ y, F.image y = F.image (scale ch s) + w.1 := by
      by_contra k
      exact mass_ne fit even wide 0 (F.image (scale ch s) + w.1) (by simp [mass, not_exists.1 k])
    refine ⟨y, (last_iff ..).2 (by simpa using hy), ?_⟩
    exact (each_gauss_pos (fun i => (sqrt_pos.2 (pos_of fit wide i)).ne') _ _).ne'
end
theorem signs : Signs := fun x hx f h U hU => by
  obtain ⟨⟨-, T1, TN, -, -, -, -, -⟩, ⟨-, -, -, pools, room⟩, parts, fmt⟩ := facts x hx
  obtain ⟨-, v₁, v₂, v₀⟩ := fmt f
  have fine : Fine (x.keyOn h 11 5) U := ⟨range_of hx .., hU⟩
  obtain ⟨_, l⟩ := rowsMeet x hx
  replace l := (l 11 5).2.2.2.2.2.2
  refine ⟨?_, (Counted.overflows (49, 4476, 556) (by simp [Counted.formats])).1, fun k ch _ one adm => ⟨fun _ _ _ => ?_, ?_⟩⟩
  · obtain ⟨i, hi⟩ : (Uᶜ).Nonempty := card_pos.1 (fine.outside ▸ m_pos _)
    have hi := mem_compl.1 hi
    exact ⟨((⟨insert i U, by rw [card_insert_of_notMem hi, hU]; omega⟩, ⟨0, pools⟩), 0), by rw [insert_sdiff_of_notMem _ hi, sdiff_self]; rfl⟩
  · have low : (2⁻¹ ^ 11 : ℝ≥0∞) ≤ 1 := pow_le_one₀ zero_le (by simp)
    simp [signer, Prog.Calls, Call.arms, Call.over, Call.under, Counted.Class.m, Entry.caps]
    exact low.trans_eq ((PMF.tsum_coe _).symm.trans (tsum_fintype _))
  · have win (A) (g : Good A) (s : Vec 11 ℤ) := signer_wins (frame_fits fine (l f).1 (l f).2.1 (Nat.cast_nonneg _) (by simp [Entry.caps, pos_iff_ne_zero]) A) (smooths _ U x.caps A g) s (l := .inl k) (v := x.narrow) (ch := ch)
      ⟨rfl, le_rfl, fun i => ?_, fun k' e => ⟨by cases e; rw [← one, sdiff_eq_inter_compl], fun i => ?_⟩⟩
      (fun j => ((Counted.charges (49, 4476, 556) (by simp [Counted.formats]) ch adm).2.1 j).2) (show (556 : ℝ) ≤ x.key.bound by exact_mod_cast room) (pow_le_one₀ zero_le (by simp))
    · have e (A : Mat) : (mean (deal (x.keyOn h 11 5) q) fun d => if Good A then mean (lawWith (firstHalf (d.hidden U))
          (signer (F := frame U x.caps A) (.inl k) x.narrow ch (scale ch (imageOf A (d.hidden U)))) .empty) fun x => if x.1 then 1 else 0 else 0) = ind (Good A) := by
        refine (mean_congr _ fun d _ => ?_).trans (mean_const ..)
        exact ite_congr rfl (fun g => imageOf_scale A ch _ ▸ win A g _) fun _ => rfl
      have sum := mean_ind_add_not (Common.unif Mat) Good
      have bad : mean (Common.unif Mat) (fun A => ind ¬ Good A) ≤ 1 / 2 ^ 219 := JointTest.goodMatrices
      rw [inFirstHalf, funext e, sub_le_iff_le_add]
      have := toReal_le_add (mean_ind_ne_top _ _) (by simp) (sum.ge.trans (add_le_add_right bad _))
      simpa using this
    · have a : (32 * 1183 ^ 2 : ℝ) ≤ x.var.1 / 10 := by exact_mod_cast v₁
      have b : (1183 ^ 2 : ℝ) ≤ x.var.2 / 10 := by exact_mod_cast v₂
      have d : i.divNat.val < 5 ↔ i.val < 5 * 256 := by simp only [Fin.divNat]; omega
      simp only [Pi.smul_apply, Entry.narrow, smul_eq_mul, d]
      split_ifs with c c'
      · linarith
      · have : (x.var.2 : ℝ) ≤ x.second x.dev.2.2 := by exact_mod_cast v₀ c'.2
        linarith
      · linarith
    · simp only [Entry.narrow, Entry.caps]
      split_ifs with c c'
      exacts [le_rfl, by exact_mod_cast v₀ c'.2, le_rfl]

theorem unbalanced : Unbalanced := fun n κ r _ U c _ hU => by
  have f : Fine κ U := ⟨c, hU⟩
  refine ⟨fun S d W bal hS ne => ?_, fun n0 => ?_⟩
  · intro γ i hi e
    refine ne ?_
    have t := signers_mem f hS.ge
    rw [hS, Nat.sub_self] at t
    have D : (κ.D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (D_pos κ).ne'
    have w (z j) : γ z j = κ.weight W z j + if z = 1 ∧ j = 1 then (1 / κ.D : ℚ) else 0 := by
      simp only [γ, Counted.Class.weight, update_apply]; split_ifs <;> simp_all
    have more := rest_split (U := U) (S := S) (i := i) d γ (e := κ.scaled #(S \ U) + 1) (by
      rw [sum_weights f _ hi]
      simp only [w, mul_add, sum_add_distrib]
      rw [bal _ t, ← scaled_eq, sum_eq_single_of_mem 1 (mem_Icc.2 ⟨le_rfl, κ.single⟩) fun z _ ne => by simp [ne]]
      have : κ.fold 1 = 1 := if_pos (by have := c.2.2.1; omega)
      simp [this, D])
    rw [rest_held, rest_held, more, add_smul, one_smul, add_left_inj] at e
    exact add_eq_left.1 e
  · have m := m_pos κ
    refine ⟨made 0 (fun _ _ => 32 * κ.m) 0, ?_, fun e => ?_⟩
    · have pos {ι : Type} [Fintype ι] {s : ι → Fin (n * 256) → ℝ} (hs : ∀ x k, s x k ≠ 0) (y) : y ∈ (indep fun x => indep fun k => gauss (s x k)).support := by
        simp only [PMF.mem_support_iff, indep_apply]
        exact prod_ne_zero_iff.2 fun x _ => prod_ne_zero_iff.2 fun k _ => (gauss_pos (hs x k) ..).ne'
      exact (PMF.mem_support_bind_iff ..).2 ⟨_, pos (fun x k => (sqrt_pos.2 (by linarith [steps_gt c x k])).ne') _, (PMF.mem_support_bind_iff ..).2
        ⟨_, pos (fun _ _ => by positivity) _, (PMF.mem_support_bind_iff ..).2 ⟨0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩⟩
    · have one : ((0 : ℤ) + 32 * κ.m + 16 * κ.m) / (32 * κ.m) = 1 := by
        rw [zero_add, add_comm, Int.add_ediv_of_dvd_right dvd_rfl, Int.ediv_self (by positivity), Int.ediv_eq_zero_of_lt (by positivity) (by omega), zero_add]
      have := congrFun e ⟨0, by omega⟩
      simp only [Deal.hidden, Finset.sum_apply, Deal.part, made, Pi.zero_apply, one, sum_const, nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at this
      rw [show ({i | i ∉ U} : Finset _) = Uᶜ from by ext; simp, f.outside] at this
      omega

theorem narrow_mass {ρ : ℝ} (h : 0 < ρ) (a : ℝ) : gaussianReal 0 (ρ ^ 2).toNNReal {y | |y + a| < ρ / 10} ≤ .ofReal 0.1 := by
  have v : (ρ ^ 2).toNNReal ≠ 0 := by simpa using h.ne'
  rw [gaussianReal_apply _ v, show {y | |y + a| < ρ / 10} = Set.Ioo (-(ρ / 10) - a) (ρ / 10 - a) from Set.ext fun y => by
    simp only [Set.mem_ofPred_eq, abs_lt, Set.mem_Ioo]; constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith]
  refine (lintegral_mono (g := fun _ => .ofReal (2 * ρ)⁻¹) fun y => ENNReal.ofReal_le_ofReal ?_).trans ?_
  · rw [gaussianPDFReal_def, coe_toNNReal _ (sq_nonneg _)]
    refine (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by simp [sq_nonneg]) (by positivity)))).trans (inv_anti₀ (by positivity) (le_sqrt_of_sq_le ?_))
    nlinarith [pi_gt_three, sq_pos_of_pos h]
  · rw [setLIntegral_const, volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp; ring))
theorem wide_mass {ρ : ℝ} (h : 0 < ρ) : .ofReal 0.99 ≤ gaussianReal 0 (10 ^ 4 / ρ ^ 2)⁻¹.toNNReal {y | |y| < ρ / 10} := by
  have c := meas_ge_le_variance_div_sq (memLp_id_gaussianReal (μ := 0) (v := (10 ^ 4 / ρ ^ 2)⁻¹.toNNReal) 2) (c := ρ / 10) (by positivity)
  simp only [id, integral_id_gaussianReal, sub_zero, variance_id_gaussianReal, coe_toNNReal _ (show 0 ≤ (10 ^ 4 / ρ ^ 2)⁻¹ by positivity)] at c
  rw [show (10 ^ 4 / ρ ^ 2)⁻¹ / (ρ / 10) ^ 2 = 0.01 by field_simp; norm_num] at c
  rw [show {y : ℝ | |y| < ρ / 10} = {y | ρ / 10 ≤ |y|}ᶜ from Set.ext fun y => by simp, prob_compl_eq_one_sub (measurableSet_le measurable_const (by fun_prop))]
  refine le_trans (le_of_eq ?_) (tsub_le_tsub_left c _)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
theorem overBudget : OverBudget := fun κ r _ U c pos => by
  intro P
  have ρ : (0 : ℝ) < κ.ρ 0 := by exact_mod_cast pos 0
  have hP (k) : 0 < P k := by have : (0 : ℝ) < κ.ρ k := by exact_mod_cast pos k
                              positivity
  have mi {X : Type} [MeasurableSpace X] {f : X → ℝ} (hf : Measurable f) : Measurable fun x => ind (|f x| < κ.ρ 0 / 10) :=
    Measurable.ite (measurableSet_lt hf.abs measurable_const) measurable_const measurable_const
  have event {X : Type} [MeasurableSpace X] (μ : Measure X) {f : X → ℝ} (hf : Measurable f) : ∫⁻ x, ind (|f x| < κ.ρ 0 / 10) ∂μ = μ {x | |f x| < κ.ρ 0 / 10} :=
    lintegral_indicator_one (measurableSet_lt hf.abs measurable_const)
  have back (s y : ℝ) : s - P 0 * (s - y) / P 0 = y := by have := (hP 0).ne'; field_simp; ring
  refine ⟨fun _ s V => ind (|s 0 - V 0 / P 0| < κ.ρ 0 / 10), fun _ _ => mi (by fun_prop), fun _ _ _ => ind_le_one _, ?_⟩
  have real : .ofReal 0.99 ≤ onDeal (r := r) U P fun _ s V => ind (|s 0 - V 0 / P 0| < κ.ρ 0 / 10) := le_mean _ fun d _ => by
    rw [← (copy_law hP _).lintegral_comp (mi (by fun_prop))]
    simp only [back]
    exact (wide_mass ρ).trans_eq ((event _ measurable_id).symm.trans ((measurePreserving_eval (fun k => gaussianReal 0 (P k)⁻¹.toNNReal) 0).lintegral_comp (mi measurable_id)).symm)
  have made : ∫⁻ e, onSample (r := r) U P (fun _ s V => ind (|s 0 - V 0 / P 0| < κ.ρ 0 / 10)) e ∂errors κ ≤ .ofReal 0.1 := by
    simp only [onSample, back, mean_const]
    rw [lintegral_lintegral_swap (mi (f := fun p : Vec 11 ℝ × _ => points U P p.1 p.2 none 0) (by unfold points; fun_prop)).aemeasurable]
    refine (lintegral_mono fun ω => ?_).trans_eq (by simp : ∫⁻ _, ENNReal.ofReal 0.1 ∂reals U P = _)
    simp only [points, add_assoc, add_sub_assoc]
    rw [errors, (measurePreserving_eval (fun k => gaussianReal 0 ((κ.ρ k : ℝ) ^ 2).toNNReal) 0).lintegral_comp (mi (measurable_add_const _)), event _ (measurable_add_const _)]
    exact narrow_mass ρ _
  refine lt_of_le_of_lt (mul_le_mul' (ENNReal.ofReal_le_ofReal (loss_small c)) made) (lt_of_lt_of_le ?_ real)
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_lt_ofReal_iff (by norm_num)]; norm_num

theorem few_near {ι W : Type} [Fintype ι] [Fintype W] [Nonempty W] (f : (ι → ℤ) → W) (c : ι → ℝ) :
    mean (Common.unif W) (fun t => ind (∃ s : ι → ℤ, (∀ k, |s k - c k| < 2000) ∧ f s = t)) ≤ (4001 ^ Fintype.card ι : ℕ) / Fintype.card W := by
  let box : Finset (ι → ℤ) := Fintype.piFinset fun k => Icc (⌊c k⌋ - 2000) (⌊c k⌋ + 2000)
  have size : #box = 4001 ^ Fintype.card ι := by
    rw [Fintype.card_piFinset, prod_congr rfl (g := fun _ => 4001) fun k _ => by rw [Int.card_Icc]; omega, prod_const, card_univ]
  refine (mean_mono _ fun t _ => ind_mono ?_).trans (mean_unif_set (↑(box.image f)) _ (by
    rw [Set.encard_coe_eq_coe_finsetCard]; exact Nat.cast_le.2 (card_image_le.trans size.le)))
  rintro ⟨s, near, e⟩
  refine mem_coe.2 (mem_image.2 ⟨s, Fintype.mem_piFinset.2 fun k => ?_, e⟩)
  obtain ⟨a, b⟩ := abs_lt.1 (near k)
  have lo := Int.floor_le (c k); have hi := Int.lt_floor_add_one (c k)
  exact mem_Icc.2 ⟨by exact_mod_cast (by linarith : (⌊c k⌋ - 2000 : ℝ) ≤ s k), Int.lt_add_one_iff.1 (by exact_mod_cast (by linarith : (s k : ℝ) < ⌊c k⌋ + 2000 + 1))⟩
theorem searches : Searches := by
  refine ⟨fun x hx f k => ?_, fun κ r _ U P hP => ?_⟩
  · have := (by decide +kernel : ∀ x ∈ table, x.format = 65 → 1 / 400 ≤ x.releases x.var.1 1 ∧ 1 / 400 ≤ x.releases x.var.2 1) x hx f
    have c {y : ℚ} (h : 1 / 400 ≤ y) : (1 / 400 : ℝ) ≤ y := by simpa using (Rat.cast_le (K := ℝ)).2 h
    unfold Entry.load; split_ifs
    exacts [c this.1, c this.2]
  intro G
  have pos (k) : 0 < P k := lt_of_lt_of_le (by norm_num) (hP k)
  have m (o A t) : Measurable (G o A t) := Measurable.ite (by
    simp only [Set.setOf_exists, Set.setOf_and, Set.setOf_forall]
    exact .iUnion fun s => .inter (.iInter fun k => measurableSet_lt (by fun_prop) measurable_const) (.const _)) measurable_const measurable_const
  have one (o A t V) : G o A t V ≤ 1 := by dsimp only [G]; split_ifs <;> simp
  refine ⟨m, ?_, ?_⟩
  · have near : .ofReal 0.7 ≤ (Measure.pi fun k => gaussianReal 0 (P k)⁻¹.toNNReal) {y : Vec 11 ℝ | ∀ k, |y k| < 2000} := by
      have far (k) : (Measure.pi fun k => gaussianReal 0 (P k)⁻¹.toNNReal) {y : Vec 11 ℝ | 2000 ≤ |y k|} ≤ .ofReal (1 / 10 ^ 4) := by
        have c := meas_ge_le_variance_div_sq (memLp_id_gaussianReal (μ := 0) (v := (P k)⁻¹.toNNReal) 2) (c := 2000) (by norm_num)
        simp only [id, integral_id_gaussianReal, sub_zero, variance_id_gaussianReal, coe_toNNReal _ (inv_pos.2 (pos k)).le] at c
        refine ((measurePreserving_eval (fun k => gaussianReal 0 (P k)⁻¹.toNNReal) k).measure_preimage
          (measurableSet_le measurable_const (by fun_prop) : MeasurableSet {y : ℝ | 2000 ≤ |y|}).nullMeasurableSet).trans_le (c.trans (ENNReal.ofReal_le_ofReal ?_))
        have := inv_anti₀ (by norm_num) (hP k)
        linarith
      rw [show {y : Vec 11 ℝ | ∀ k, |y k| < 2000} = (⋃ k, {y : Vec 11 ℝ | 2000 ≤ |y k|})ᶜ from Set.ext fun y => by simp,
        prob_compl_eq_one_sub (.iUnion fun k => measurableSet_le measurable_const (by fun_prop))]
      refine le_trans ?_ (tsub_le_tsub_left ((measure_iUnion_fintype_le ..).trans (sum_le_card_nsmul _ _ _ fun k _ => far k)) _)
      rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    refine (ENNReal.ofReal_le_iff_le_toReal (mean_ne_top _ fun A => mean_le_one _ fun d => (lintegral_mono fun V => one (known U d) A _ V).trans_eq (by simp))).1 (le_mean _ fun A _ => le_mean _ fun d _ => ?_)
    rw [← (copy_law pos _).lintegral_comp (m (known U d) A _)]
    refine near.trans ((lintegral_indicator_one (by
      simp only [Set.setOf_forall]; exact .iInter fun k => measurableSet_lt (by fun_prop) measurable_const)).symm.trans_le (lintegral_mono fun y => Set.indicator_apply_le' (fun hy => ?_) fun _ => zero_le))
    refine (if_pos ⟨d.hidden U, fun k => ?_, rfl⟩).ge
    have := (pos k).ne'
    rw [show (d.hidden U k : ℝ) - P k * (d.hidden U k - y k) / P k = y k by field_simp; ring]; exact hy k
  · refine ENNReal.toReal_le_of_le_ofReal (by positivity) (mean_le _ fun A _ => mean_le _ fun d _ => (lintegral_mono (g := fun _ => .ofReal (2⁻¹ ^ 1000)) fun V => ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one]))
    refine (le_of_eq_of_le (by dsimp only [G]; congr!) (few_near (imageOf A) fun k => V k / P k)).trans ?_
    rw [Fintype.card_fin]
    · have big : 4001 ^ (11 * 256) * 2 ^ 1000 ≤ q ^ 1536 := by decide +kernel
      rw [card_images]
      generalize 4001 ^ (11 * 256) = a at big
      have : (a : ℝ) * 2 ^ 1000 ≤ (q : ℝ) ^ 1536 := by exact_mod_cast big
      have p : (0 : ℝ) < (q : ℝ) ^ 1536 := pow_pos (by norm_num [q]) _
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos p]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ p, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]; exact this

end SetCounts.Keys
