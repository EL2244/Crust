import Glaze.Finer.Game.Proof.Honest.Passing
import Glaze.Finer.Game.Proof.Premises.Top
-- A copy of `Glaze.Game.Proof.Signing.ReleasesMass` for cells of 11 bits and more signers.
/-! # A pass releases nonces on cosets: the masses -/
noncomputable section
namespace Glaze.Game.Signing.Releasing
open Common hiding Vec
open MeasureTheory Classical JointTest Prem Run.Passing Real
open Finset hiding image pi
open scoped ENNReal
variable {ι : Type} [Fintype ι] {ρ : Row} {A : Mat} {P : ι → Glaze.Party (11 * 256) 256} {w : ι → Common.Vec 6 Fq}

theorem tsum_gap {Y : Type} {U I T : Y → ℝ≥0∞} {a : ℝ≥0∞} (le : ∀ y, I y ≤ U y) (one : ∀ y, T y ≤ 1) (fin : ∑' y, I y ≠ ⊤)
    (h : ∑' y, U y ≤ ∑' y, I y + a) : ∑' y, U y * T y ≤ ∑' y, I y * T y + a := by
  have d : ∑' y, (U y - I y) ≤ a := (ENNReal.add_le_add_iff_left fin).1 (le_of_eq_of_le
    (ENNReal.tsum_add.symm.trans (tsum_congr fun y => add_tsub_cancel_of_le (le y))) h)
  refine le_trans (ENNReal.tsum_le_tsum fun y => ?_) (ENNReal.tsum_add.trans_le (add_le_add le_rfl d))
  refine (mul_le_mul_left le_add_tsub _).trans ((add_mul ..).trans_le (add_le_add le_rfl (mul_le_of_le_one_right' (one y))))
theorem gap_le {U J p X Y : ℝ≥0∞} {e : ℝ} (e0 : 0 ≤ e) (a : U ≤ .ofReal 1.00001 * (p * X)) (b : p * Y ≤ .ofReal 1.00001 * J) (c : J ≤ U)
    (d : X ≤ .ofReal (0.9702 * e)) (f : X ≤ Y + .ofReal (0.0037 * e)) : U ≤ J + p * .ofReal (0.00375 * e) := by
  have k : ENNReal.ofReal 1.00001 * .ofReal 1.00001 ≤ 1 + .ofReal 0.00003 := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  calc U ≤ .ofReal 1.00001 * (p * (Y + .ofReal (0.0037 * e))) := a.trans (by gcongr)
    _ ≤ .ofReal 1.00001 * (.ofReal 1.00001 * J + p * .ofReal (0.0037 * e)) := by rw [mul_add p]; gcongr
    _ ≤ (1 + .ofReal 0.00003) * J + .ofReal 1.00001 * (p * .ofReal (0.0037 * e)) := by rw [mul_add, ← mul_assoc]; gcongr
    _ ≤ J + .ofReal 0.00003 * (.ofReal 1.00001 * (p * .ofReal (0.9702 * e))) + .ofReal 1.00001 * (p * .ofReal (0.0037 * e)) := by
        rw [add_mul, one_mul]; gcongr; exact c.trans (a.trans (by gcongr))
    _ = J + p * (.ofReal 0.00003 * (.ofReal 1.00001 * .ofReal (0.9702 * e)) + .ofReal 1.00001 * .ofReal (0.0037 * e)) := by ring
    _ ≤ _ := by
        gcongr
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
theorem es_pow {n : ℕ} (h : n ≤ 25) : ENNReal.ofReal Numbers.es ^ n ≤ .ofReal 1.00001 := by
  have a := zero_le_one.trans one_le_es
  rw [← ENNReal.ofReal_pow a]
  exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ a (es_le.trans (show _ ≤ (1.0000001 : ℝ) by norm_num)) _).trans
    ((pow_le_pow_right₀ (by norm_num) h).trans (by norm_num)))

/-- The mass that the terms with `K` in `I` give to the window. -/
def win (ρ : Row) (I : Set ℤ) (μ : ℤ → ℝ≥0∞) : ℝ≥0∞ := ∑' v, terms I μ v * ind (Spans ρ v)
theorem win_le {I I' : Set ℤ} (sub : I ⊆ I') {μ μ' : ℤ → ℝ≥0∞} {k : ℝ≥0∞} (h : ∀ n, μ n ≤ k * μ' n) : win ρ I μ ≤ k * win ρ I' μ' :=
  (ENNReal.tsum_le_tsum fun v => (mul_le_mul_left ((terms_subset sub _ v).trans (terms_le h v)) _).trans_eq (mul_assoc ..)).trans_eq
    ENNReal.tsum_mul_left
theorem win_mul (I : Set ℤ) (μ : ℤ → ℝ≥0∞) (c : ℝ≥0∞) : win ρ I (fun n => c * μ n) = c * win ρ I μ := by
  simp only [win, terms_mul, mul_assoc, ENNReal.tsum_mul_left]
theorem win_tsum {β : Type} (I : Set ℤ) (μ : β → ℤ → ℝ≥0∞) : win ρ I (fun n => ∑' b, μ b n) = ∑' b, win ρ I (μ b) := by
  simp only [win, terms_tsum, ← ENNReal.tsum_mul_right]
  exact ENNReal.tsum_comm
theorem win_coin (r : ρ ∈ rows) (μ : ℤ → ℝ≥0∞) :
    win ρ (Set.Ico 0 ρ.chain) μ ≤ ∑' n, μ n * mean ρ.coin fun E => ind (ρ.InWindow (E.1 + n : ℤ)) := by
  simp only [win, ← coin_terms, ← ENNReal.tsum_mul_right, ← mean_mul, mul_assoc]
  rw [ENNReal.tsum_comm, ← mean_tsum]
  simp only [ENNReal.tsum_mul_left]
  rw [← mean_ind_snd ρ.coin true fun e => ∑' v, μ (v - e) * ind (Spans ρ v)]
  refine mean_mono _ fun E _ => (mul_le_of_le_one_left' (ind_le_one _)).trans ?_
  rw [← (Equiv.addLeft E.1).tsum_eq]
  exact ENNReal.tsum_le_tsum fun n => by
    rw [Equiv.coe_addLeft, add_sub_cancel_left]
    exact mul_le_mul_right (ind_mono (inWindow r)) _
theorem rows_chain : ∀ ρ ∈ rows, 10 * ρ.level + 59800 ≤ 6931 * ρ.chain := by decide +kernel
theorem far_mass (r : ρ ∈ rows) : ∑' v, terms (Set.Ici ρ.chain) (uncut ρ ρ.T') v ≤ .ofReal (0.0026 * exp (-(ρ.level / 1000))) := by
  have a : (10 : ℝ) * ρ.level + 59800 ≤ 6931 * ρ.chain := by exact_mod_cast rows_chain ρ r
  refine (tsum_terms_le subset_rfl _).trans ?_
  rw [show ∑' n, uncut ρ ρ.T' n = 1 from PMF.tsum_coe _, mul_one, ← Qty.Honest.ofReal_two_zpow, ← Real.rpow_intCast, Real.rpow_def_of_pos two_pos]
  refine ENNReal.ofReal_le_ofReal ((exp_le_rel (y := -(ρ.level / 1000) + 0.02) 6 ?_).trans ?_)
  · push_cast; nlinarith [log_two_gt_d9, (Nat.cast_nonneg ρ.chain : (0 : ℝ) ≤ ρ.chain)]
  · have e : exp (-(ρ.level / 1000) + 0.02 : ℝ) * exp (-0.02) = exp (-(ρ.level / 1000)) := by rw [← exp_add, add_neg_cancel_right]
    nlinarith [exp_pos (-(ρ.level / 1000) + 0.02 : ℝ), add_one_le_exp (-0.02)]
/-- The ideal mass of the window exceeds that of the coin and the radii between the ends by little. -/
theorem win_uncut (r : ρ ∈ rows) (size : Fintype.card ι = ρ.T') : win ρ Set.univ (sumMass fun _ : ι => freeMass ρ.B (chiLaw 257)) ≤
    win ρ (Set.Ico 0 ρ.chain) (sumMass fun _ : ι => freeMass ρ.B inner) + .ofReal (0.0037 * exp (-(ρ.level / 1000))) := by
  have p := exp_pos (-(ρ.level / 1000 : ℝ))
  have e := funext (uncut_split (ι := ι) ρ)
  rw [← uncut_eq, size] at *
  have one (v : ℤ) : terms Set.univ (uncut ρ ρ.T') v * ind (Spans ρ v) ≤
      terms (Set.Ico 0 ρ.chain) (sumMass fun _ : ι => freeMass ρ.B inner) v * ind (Spans ρ v) +
      (terms (Set.Iio 0) (uncut ρ ρ.T') v * ind (ρ.start ≤ v) + terms (Set.Ico 0 ρ.chain) (beyond ρ ρ.T') v +
        terms (Set.Ici ρ.chain) (uncut ρ ρ.T') v) := by
    by_cases c : Spans ρ v
    · have e' := congrArg (terms (Set.Ico 0 ρ.chain) · v) e
      simp only [terms_add] at e'
      rw [ind_pos c, ind_pos c.1, mul_one, mul_one, mul_one, terms_split ρ.chain,
        show terms (Set.Ico 0 ρ.chain) (uncut ρ ρ.T') v = _ from e']
      exact le_of_eq (by ring)
    · rw [ind_neg c, mul_zero]; exact zero_le
  refine (ENNReal.tsum_le_tsum one).trans ?_
  simp only [ENNReal.tsum_add]
  refine add_le_add le_rfl ((add_le_add (add_le_add (low_mass r) (cut_mass r)) (far_mass r)).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The masses of nonces on the cosets of `w` and of the sum of their scores. -/
def mass (A : Mat) (P : ι → Glaze.Party (11 * 256) 256) (w : ι → Common.Vec 6 Fq) (ν : Measure ℝ) (y : ι → Coef) : ℤ → ℝ≥0∞ :=
  sumMass fun i n => ind (image A (parts (y i)) = w i) * massOf A (P i) (spherical ν) (y i) n
theorem mass_le {ν ν' : Measure ℝ} [SFinite ν] [SFinite ν'] (l : ν ≤ ν') (y : ι → Coef) (n : ℤ) : mass A P w ν y n ≤ 1 * mass A P w ν' y n := by
  simpa only [prod_const_one, mass] using sumMass_le (c := fun _ => 1) (fun i n => (mul_le_mul_right
    (massOf_le (k := 1) (by rwa [one_smul]) (y i) n) _).trans_eq (mul_left_comm ..)) n
theorem terms_mass (ν : Measure ℝ) (I : Set ℤ) (y : ι → Coef) (v : ℤ) : terms I (mass A P w ν y) v =
    onImages A w (fun y => terms I (sumMass fun i => massOf A (P i) (spherical ν) (y i)) v) y := by
  rw [mass, funext (sumMass_mul _ _), terms_mul, onImages]
  split_ifs with a
  · simp only [a, ind_pos, prod_const_one, one_mul]
  · obtain ⟨i, hi⟩ := not_forall.1 a
    rw [prod_eq_zero (mem_univ i) (ind_neg hi), zero_mul]
theorem tsum_mass {σ : ℝ × ℝ} (s : ∀ i, Signer A ρ.B σ (P i)) (h : Fintype.card ι ≤ 25) (ν : Measure ℝ) [SFinite ν] (n : ℤ) :
    Within (.ofReal 1.00001) (∑' y, mass A P w ν y n) ((∏ i, inside (w i)) * sumMass (fun _ : ι => freeMass ρ.B ν) n) := by
  rw [← sumMass_mul]
  simp only [mass]
  rw [tsum_sumMass fun i y n => ind (image A (parts y) = w i) * massOf A (P i) (spherical ν) y n]
  refine (Within.sumMass (fun i n => ?_) n).mono (es_pow h)
  simpa only [(s i).len, ← mul_ind, mul_comm (ind _)] using massOf_coset (s i).honest ν (w i) n
theorem tsum_win {σ : ℝ × ℝ} (s : ∀ i, Signer A ρ.B σ (P i)) (h : Fintype.card ι ≤ 25) (ν : Measure ℝ) [SFinite ν] (I : Set ℤ) :
    Within (.ofReal 1.00001) (∑' y, win ρ I (mass A P w ν y)) ((∏ i, inside (w i)) * win ρ I (sumMass fun _ : ι => freeMass ρ.B ν)) := by
  rw [← win_tsum, ← win_mul]
  exact ⟨win_le subset_rfl fun n => (tsum_mass s h ν n).1, win_le subset_rfl fun n => (tsum_mass s h ν n).2⟩
attribute [local irreducible] images in
theorem inside_zero {t : Common.Vec 6 Fq} (h : ¬ Inside t) : inside t = 0 := by
  have z {α : Type} {G : Finset α} (some : G.Nonempty) {t : α} (h : t ∉ G) : PMF.uniformOfFinset G some t = 0 := by
    rw [PMF.uniformOfFinset_apply, if_neg h]
  exact (congrArg (fun p : PMF _ => p t) (Proof.inside_eq 0 (Proof.good_nonempty 0))).trans (z _ fun c => h ((Proof.mem_good 0 t).1 c))
/-- The uncut masses cover the weights on the cosets. -/
theorem uncut_ge (r : ρ ∈ rows) (size : Fintype.card ι = ρ.T') {σ : ℝ × ℝ} (s : ∀ i, Signer A ρ.B σ (P i)) (y : ι → Coef) :
    .ofReal (0.9693 * exp (-(ρ.level / 1000))) * ((∏ i, inside (w i)) * indep (fun i => onCoset (images A) (P i) (w i)) y) ≤
      win ρ Set.univ (mass A P w (chiLaw 257) y) := by
  obtain ⟨⟨t1, t2⟩, -⟩ := rows_rate ρ r
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  by_cases good : ∀ i, Inside (w i); swap
  · obtain ⟨i, hi⟩ := not_forall.1 good
    rw [prod_eq_zero (f := fun i => inside (w i)) (mem_univ i) (inside_zero hi), zero_mul, mul_zero]
    exact zero_le
  generalize hQ : indep (fun i => onCoset (images A) (P i) (w i)) y = Q
  have one (v : ℤ) : .ofReal 0.9998 * top ρ ρ.T' v * ((∏ i, inside (w i)) * Q) ≤ terms Set.univ (mass A P w (chiLaw 257) y) v := by
    obtain ⟨K, K1, K2⟩ := uncut_near s (by omega) w good v
    obtain ⟨e, he, -, h⟩ := K2 y
    rw [hQ, ← terms_mass] at h
    refine (ENNReal.mul_le_mul_iff_right (a := .ofReal (1 + 2⁻¹ ^ 80)) (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).1
      (le_trans ?_ h)
    simp only [← mul_assoc, inside_good A (good _), prod_const, card_univ]
    refine mul_le_mul_left ((mul_le_mul_left (mul_le_mul_right (top_mem r v).2 _) _).trans ?_) _
    have G := size_pos' A
    have u := Grid.unit_mem.1
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (mul_le_mul K1 (show 1 - 2⁻¹ ^ 40 ≤ 1 + e by linarith [(abs_le.1 he).1, eps_le])
      (by norm_num) (le_trans (by positivity) K1)))
    have : 0 ≤ (kept A)⁻¹ ^ Fintype.card ι * (unit * exp (-(v * unit))) := by positivity
    have c : (1 + 2⁻¹ ^ 80) * 0.9998 * 1.0001 ≤ 0.9999 * (1 - 2⁻¹ ^ 40 : ℝ) := by norm_num
    nlinarith [mul_le_mul_of_nonneg_right c this]
  refine le_trans ?_ (ENNReal.tsum_le_tsum fun v => mul_le_mul_left (one v) _)
  simp only [mul_right_comm _ (_ * Q), mul_assoc (ENNReal.ofReal 0.9998), ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
  rw [← mul_assoc (ENNReal.ofReal 0.9998)]
  refine mul_le_mul_left (le_trans ?_ (mul_le_mul_right (top_window r).1 _)) _
  rw [← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith [exp_pos (-(ρ.level / 1000 : ℝ))])
/-- **The masses of a pass** cover the weights on the cosets, up to a small remainder. -/
theorem pass_mass (r : ρ ∈ rows) (size : Fintype.card ι = ρ.T') {σ : ℝ × ℝ} (s : ∀ i, Signer A ρ.B σ (P i)) {T : (ι → Coef) → ℝ≥0∞}
    (one : ∀ y, T y ≤ 1) :
    .ofReal (0.9693 * exp (-(ρ.level / 1000))) * ((∏ i, inside (w i)) * mean (indep fun i => onCoset (images A) (P i) (w i)) T) ≤
      ∑' y, (∑' n, mass A P w shells y n * mean ρ.coin fun E => ind (ρ.InWindow (E.1 + n : ℤ))) * T y +
        (∏ i, inside (w i)) * .ofReal (0.00375 * exp (-(ρ.level / 1000))) := by
  have := shells_prob
  have t : Fintype.card ι ≤ 25 := size ▸ (rows_rate ρ r).1.2
  have le (y) : win ρ (Set.Ico 0 ρ.chain) (mass A P w inner y) ≤ win ρ Set.univ (mass A P w (chiLaw 257) y) :=
    (win_le (Set.subset_univ _) (mass_le inner_le y)).trans_eq (one_mul _)
  have top : win ρ Set.univ (sumMass fun _ : ι => freeMass ρ.B (chiLaw 257)) ≤ .ofReal (0.9702 * exp (-(ρ.level / 1000))) := by
    rw [← uncut_eq, size]; exact (top_window r).2
  have up := (tsum_win (w := w) s t (chiLaw 257) Set.univ).1
  have fin := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
    (ENNReal.prod_ne_top fun i _ => PMF.apply_ne_top _ _) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top top))) ((ENNReal.tsum_le_tsum le).trans up)
  refine le_trans ?_ ((tsum_gap le one fin (gap_le (exp_pos _).le up (tsum_win s t inner _).2 (ENNReal.tsum_le_tsum le) top
    (win_uncut r size))).trans (add_le_add (ENNReal.tsum_le_tsum fun y => mul_le_mul_left ?_ _) le_rfl))
  · simp only [mean, ← ENNReal.tsum_mul_left, ← mul_assoc]
    exact ENNReal.tsum_le_tsum fun y => mul_le_mul_left ((mul_assoc ..).trans_le (uncut_ge r size s y)) _
  · exact ((win_le subset_rfl (mass_le (shells_eq ▸ Measure.le_add_right le_rfl) y)).trans_eq (one_mul _)).trans (win_coin r _)

end Glaze.Game.Signing.Releasing
