import Ml87.Glaze.Game.Rate.Proof.Rounded
-- A copy of `Glaze.Game.Rate.Proof.Bridge` at the constants of ML-DSA-87.
/-! # From a covered vector of energies to a rest that passes, and from one rest to the rate -/
noncomputable section
namespace Glaze.Game.Rate
open Common hiding Vec
open Common.Spectrum Classical Finset Real Glaze.Proof
open scoped ENNReal ComplexConjugate

/-- The place of a root in the upper half plane. -/
abbrev upper (j : Fin 128) : Fin 256 := j.castLE (by norm_num)

theorem value_rev (x : Elt) (j : Fin 256) : value x j.rev = conj (value x j) := by
  rw [value_eq, value_eq, ← Spectral.ev_conj, Spectral.conj_zz j j.2, Fin.val_rev]
  congr 2; omega
theorem all_roots {p : Fin 256 → Prop} (h : ∀ j, p j → p j.rev) (h' : ∀ j, p (upper j)) (j : Fin 256) : p j := by
  by_cases e : j.val < 128
  · exact h' ⟨j, e⟩
  · have := h _ (h' ⟨255 - j, by omega⟩)
    convert this
    rw [Fin.ext_iff, Fin.val_rev]; simp; omega
theorem avg_half {f : Fin 256 → ℝ} (h : ∀ j, f j.rev = f j) : avg f = (∑ j, f (upper j)) / 128 := by
  have e : ∑ j, f j = ∑ j, f (upper j) + ∑ j : Fin 128, f (Fin.natAdd 128 j) := Fin.sum_univ_add (a := 128) (b := 128) f
  have e' : ∑ j : Fin 128, f (Fin.natAdd 128 j) = ∑ j, f (upper j) := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine sum_congr rfl fun j _ => ?_
    rw [← h (upper j)]
    congr 1
    rw [Fin.ext_iff]; simp [Fin.val_rev]; omega
  rw [avg, e, e']; ring
theorem stat_half {f : Fin 256 → ℝ} (h : ∀ j, f j.rev = f j) (τ A : ℝ) : τ * avg f + A * sd f = stat τ A fun j => f (upper j) := by
  rw [sd, avg_half (f := fun j => (f j - avg f) ^ 2) fun j => by rw [h], avg_half h, stat]

theorem value_selfAdjoint (κ : Fin 128 → ℤ) (S : ℝ) (j : Fin 128) :
    (value (fun t => selfAdjoint κ t / S) (upper j)).re = vals (fun t => κ t) j / S := by
  let a : ℕ → ℝ := fun k => if h : k < 128 then κ ⟨k, h⟩ else if h' : k = 128 then 0 else -κ ⟨256 - k, by omega⟩
  have e : ∀ k : Fin 256, (selfAdjoint κ k : ℝ) = a k := fun k => by
    simp only [selfAdjoint, a]; split_ifs <;> simp
  have f := sum_fold (fun k => a k * (Spectral.zz j ^ k).re) (fun k hk => by
    rw [re_mirror _ _ hk]
    suffices a (256 - k) = -a k by rw [this, neg_mul_neg]
    simp only [a]
    split_ifs <;> first | omega | simp
    all_goals congr 2; omega) (by simp [a])
  rw [value_eq, Spectral.ev, Complex.re_sum]
  simp only [Complex.re_ofReal_mul, e, div_mul_eq_mul_div, ← sum_div]
  congr 1
  refine f.trans (sum_congr rfl fun t _ => ?_)
  simp only [a, dif_pos t.2, cs, mul_assoc]
theorem adjoint_selfAdjoint (κ : Fin 128 → ℤ) (S : ℝ) : SelfAdjoint fun t => selfAdjoint κ t / S := by
  intro m hm
  have h0 : m.val ≠ 0 := fun e => hm (Fin.ext e)
  have h1 : (-m).val = 256 - m.val := by rw [Fin.val_neg, if_neg hm]
  have : selfAdjoint κ (-m) = -selfAdjoint κ m := by
    have := m.2
    simp only [selfAdjoint, h1]
    split_ifs <;> first | omega | simp
    all_goals congr 2; omega
  simp only [this]; push_cast; ring

theorem Mgf.div {X : Type} {P : PMF X} {s : X → Fin 128 → ℝ} {a b μ k : ℝ} {C : ℝ≥0∞} (h : Mgf P s a b μ C) (hk : 0 < k) :
    Mgf P (fun x j => s x j / k) (a / k) (b / k) (μ * k) C := by
  intro l hl
  have := h (fun j => l j / k) fun j => ⟨by rw [le_div_iff₀ hk]; linarith [(hl j).1],
    by rw [div_mul_eq_mul_div, mul_div_assoc]; exact (hl j).2.1, by rw [div_mul_eq_mul_div, mul_div_assoc]; exact (hl j).2.2⟩
  simpa only [gen, div_mul_eq_mul_div, mul_div_assoc] using this

/-- Rational bounds on the scale, and the reserve. -/
def _root_.Glaze.Game.Row.scaleHi (ρ : Row) : ℚ := 9 ^ 6 * 6 / (ρ.m₀ * 0.6931471803)
def _root_.Glaze.Game.Row.scaleLo (ρ : Row) : ℚ := 9 ^ 6 * 6 / (ρ.m₀ * 0.6931471808)
def _root_.Glaze.Game.Row.spare (ρ : Row) : ℚ := max (1200 ^ 2 / ρ.var₂) (32 * 941 ^ 2 / ρ.var₁)
/-- The numbers of a job fit the row, where energies are counted in units of `w`. -/
def Meets (ρ : Row) (J : Job) (w : ℚ) : Prop :=
  J.w = 60 ∧ J.A = 54.9 ∧ 0 < w ∧ 0 ≤ J.U ∧ 0 < ρ.m₀ ∧ (0 < ρ.var₁ ∧ 0 < ρ.var₂) ∧ ρ.spare < 1 ∧
  ρ.scaleHi ^ 2 * w * (1 + 10⁻¹ ^ 9) ≤ J.U ^ 2 * (1 - ρ.spare) ∧ ρ.scaleHi / 1024 * (1 + 10⁻¹ ^ 9) ≤ J.floor ∧ 0 ≤ J.b₀ ∧ J.b₀ ≤ ⌊ρ.scaleLo * ρ.bt / 10000⌋ ∧
  J.b₀ ≤ 7 * 29524 ∧ J.q * w + 0.016 ^ 2 + 10⁻¹ ^ 10 ≤ (J.b₀ / ρ.scaleHi) ^ 2
instance (ρ : Row) (J : Job) (w : ℚ) : Decidable (Meets ρ J w) := by unfold Meets; infer_instance

variable {ρ : Row} {J : Job} {w : ℚ}
theorem scale_facts (h : Meets ρ J w) : 0 < ρ.scale ∧ ρ.scale ≤ ρ.scaleHi ∧ ρ.scaleLo ≤ ρ.scale ∧ (0 : ℝ) < 1 - ρ.spare ∧
    ∀ x κ, (ρ.checked x κ).reserve = ρ.spare := by
  obtain ⟨-, -, -, -, m0, hv, ω1, -⟩ := h
  have l1 := log_two_gt_d9
  have l2 := log_two_lt_d9
  have m0' : (0 : ℝ) < ρ.m₀ := by exact_mod_cast m0
  refine ⟨by unfold Row.scale; positivity, ?_, ?_, by exact_mod_cast sub_pos.2 ω1, fun x κ => ?_⟩
  · rw [Row.scaleHi, Row.scale]; push_cast
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left (by norm_num at l1 ⊢; linarith) m0'.le)
  · rw [Row.scaleLo, Row.scale]; push_cast
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left (by norm_num at l2 ⊢; linarith) m0'.le)
  · obtain ⟨d1, d2⟩ := dev_sq hv
    simp only [Row.checked, d1, d2, Row.spare]; push_cast; rfl

theorem clears_of_values (h : Meets ρ J w) (x : Pair) (h4 : stat J.w J.A (fun j => loads ρ x j / w) ≤ J.q) {z : Fin 128 → ℤ}
    (z1 : ∀ t, t ≠ 0 → |z t| ≤ 364) (z2 : ∀ j, ρ.scale ^ 2 * (loads ρ x j * (1 + 10⁻¹ ^ 9)) ≤ vals (fun t => z t) j ^ 2 * (1 - ρ.spare) ∧
      ρ.scale / 1024 * (1 + 10⁻¹ ^ 9) ≤ vals (fun t => z t) j) (z3 : stat J.w J.A (fun j => vals (fun t => z t) j ^ 2) ≤ J.b₀ ^ 2) :
    ρ.Clears x z := by
  obtain ⟨S0, Shi, Slo, ω1', res⟩ := scale_facts h
  obtain ⟨ew, eA, w0, -, -, -, -, -, -, b0, hb, hb', hq⟩ := h
  rw [ew, eA] at h4 z3
  have w0' : (0 : ℝ) < w := by exact_mod_cast w0
  set hi := ρ.scaleHi
  have b0' : (0 : ℝ) ≤ J.b₀ := by exact_mod_cast b0
  have bb : (J.b₀ : ℝ) ≤ ρ.b := by
    have : ⌊ρ.scaleLo * ρ.bt / 10000⌋ ≤ ρ.b := by
      rw [← Rat.floor_cast (α := ℝ), Row.b]; push_cast
      exact Int.floor_mono (by gcongr)
    exact le_trans (by exact_mod_cast hb) (Int.cast_le.2 this)
  have val := value_selfAdjoint z ρ.scale
  have c : ((54.9 : ℚ) : ℝ) = 54.9 := by norm_num
  rw [c, Rat.cast_ofNat] at h4 z3
  have rl : ∀ j, (ρ.checked x z).load j.rev = (ρ.checked x z).load j := fun j => by
    simp only [Checked.load, value_rev, Complex.norm_conj]
  have rk : ∀ j, (value (ρ.checked x z).kappa j.rev).re = (value (ρ.checked x z).kappa j).re := fun j => by
    rw [value_rev, Complex.conj_re]
  have rs : ∀ j, (ρ.checked x z).kappaSq j.rev = (ρ.checked x z).kappaSq j := fun j => by simp only [Checked.kappaSq, rk]
  have sq : ∀ j, (ρ.checked x z).kappaSq (upper j) = (ρ.scale ^ 2)⁻¹ * vals (fun t => z t) j ^ 2 := fun j => by
    rw [Checked.kappaSq, show (value (ρ.checked x z).kappa (upper j)).re = _ from val j, div_pow, div_eq_inv_mul]
  refine ⟨fun t => ?_, all_roots (fun j h => by rwa [rk]) fun j => ?_,
    all_roots (fun j h => by rwa [rl, rs]) fun j => ?_, ?_, ?_⟩
  · split_ifs with ht
    swap; · exact z1 t ht
    subst ht
    have p := mean_vals_sq fun t => (z t : ℝ)
    have p1 : (z 0 : ℝ) ^ 2 ≤ ∑ t, twice t * (z t : ℝ) ^ 2 := le_trans (by simp [twice]) (single_le_sum
      (f := fun t => twice t * (z t : ℝ) ^ 2) (fun t _ => by unfold twice; positivity) (mem_univ 0))
    have p2 : 60 * ((∑ j, vals (fun t => (z t : ℝ)) j ^ 2) / 128) ≤ J.b₀ ^ 2 := le_trans (le_add_of_nonneg_right (by positivity)) z3
    have p3 : (J.b₀ : ℝ) ≤ 7 * 29524 := by exact_mod_cast hb'
    have : |(z 0 : ℝ)| ≤ 29524 := abs_le_of_sq_le_sq' (by nlinarith) (by norm_num) |> abs_le.2
    exact_mod_cast this
  · rw [show (value (ρ.checked x z).kappa (upper j)).re = _ from val j, le_div_iff₀ S0]
    linarith [(z2 j).2]
  · rw [sq, res, load_eq, div_mul_eq_mul_div, div_le_iff₀ ω1', mul_assoc, le_inv_mul_iff₀ (by positivity)]
    exact (z2 j).1
  · rw [stat_half rs]
    simp only [sq]
    rw [stat_mul (by positivity), show (ρ.checked x z).len = ρ.b / ρ.scale from rfl, div_pow, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (z3.trans (by gcongr)) (by positivity)
  · rw [stat_half rl, show (ρ.checked x z).len = ρ.b / ρ.scale from rfl]
    simp only [div_eq_inv_mul _ (w : ℝ)] at h4
    rw [stat_mul (by positivity), inv_mul_le_iff₀ w0'] at h4
    have a1 : (J.q : ℝ) * w + 0.016 ^ 2 + 10⁻¹ ^ 10 ≤ (J.b₀ / hi) ^ 2 := by
      have := (Rat.cast_le (K := ℝ)).2 hq
      push_cast at this; norm_num at this ⊢; linarith
    have a2 : ((J.b₀ : ℝ) / hi) ^ 2 ≤ (ρ.b / ρ.scale) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg b0' (S0.le.trans Shi)) (div_le_div₀ (b0'.trans bb) bb S0 Shi) 2
    change stat 60 54.9 (loads ρ x) ≤ _
    linarith

theorem clears_of_covered (h : Meets ρ J w) (x : Pair) (h4 : stat J.w J.A (fun j => loads ρ x j / w) ≤ J.q)
    {z : Fin 128 → ℤ} (h3 : J.Covers (fun j => loads ρ x j / w) z) : ρ.Clears x z := by
  obtain ⟨S0, Shi, -, ω1', -⟩ := scale_facts h
  refine clears_of_values h x h4 h3.1 (fun j => ?_) h3.2.2
  obtain ⟨-, -, w0, U0, -, -, -, hU, hf, -⟩ := h
  have w0' : (0 : ℝ) < w := by exact_mod_cast w0
  have g0 : 0 ≤ loads ρ x j := by rw [loads_eq]; exact energy_nonneg _ _ _
  have a1 := pow_le_pow_left₀ (by positivity) (h3.2.1 j).1 2
  rw [mul_pow, sq_sqrt (by positivity)] at a1
  have hU := (Rat.cast_le (K := ℝ)).2 hU
  have hf := (Rat.cast_le (K := ℝ)).2 hf
  push_cast at hU hf
  have a2 : ρ.scale ^ 2 * w * (1 + 10⁻¹ ^ 9) ≤ J.U ^ 2 * (1 - ρ.spare) := le_trans (by gcongr) hU
  refine ⟨?_, le_trans (le_trans (by gcongr) hf) (h3.2.1 j).2⟩
  calc ρ.scale ^ 2 * (loads ρ x j * (1 + 10⁻¹ ^ 9)) = ρ.scale ^ 2 * w * (1 + 10⁻¹ ^ 9) * (loads ρ x j / w) := by field_simp
    _ ≤ J.U ^ 2 * (1 - ρ.spare) * (loads ρ x j / w) := by gcongr
    _ ≤ _ := by nlinarith

theorem passes_of_clears (hω : (0 : ℝ) < 1 - ρ.spare ∧ ∀ x κ, (ρ.checked x κ).reserve = ρ.spare) {x : Pair} {κ : Fin 128 → ℤ}
    (h : ρ.Clears x κ) : Short κ ∧ (ρ.checked x κ).Passes 60 54.9 0.0159925 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, adjoint_selfAdjoint κ _, fun j => le_trans (by norm_num) (h2 j), fun j => le_trans (le_mul_of_one_le_right ?_ (by norm_num)) (h3 j),
    h4, h5.trans (by linarith)⟩
  exact div_nonneg (sum_nonneg fun _ _ => by positivity) (by rw [hω.2]; exact hω.1.le)

theorem Mgf.job {X : Type} {P : PMF X} {s : X → Fin 128 → ℝ} {a b : ℚ} {C : ℝ≥0∞} (w0 : 0 < w) (e : J.a = a / w ∧ J.b = b / w)
    (m : Mgf P s a b (J.μ / w : ℚ) C) : Mgf P (fun ω j => s ω j / w) J.a J.b J.μ C := by
  have w0 : (0 : ℝ) < w := by exact_mod_cast w0
  convert Mgf.div m w0 using 1
  · rw [e.1, Rat.cast_div]
  · rw [e.2, Rat.cast_div]
  · push_cast; field_simp

/-- The rules of a certificate. -/
def rules (J : Job) (w : ℚ) (H : Spectrum.Chain) : List Rule := (H.S :: H.links.map (·.S)).map (rule J w)

/-- Some rule of the list has only roundings that clear. -/
def Served (ρ : Row) (l : List Rule) (x : Pair) : Prop := ∃ a ∈ l, ∀ κ, ρ.Rounds x a κ → ρ.Clears x κ

/-- The chance that a rest is not served, from the generating function and a certificate. -/
theorem miss_le {X : Type} {P : PMF X} {x : X → Pair} {a b : ℚ} {C : ℝ≥0∞} {H : Spectrum.Chain} (h : Meets ρ J w)
    (e : J.a = a / w ∧ J.b = b / w) (m : Mgf P (fun ω => loads ρ (x ω)) a b (J.μ / w : ℚ) C) (h1 : J.first H = true)
    (h2 : J.Later H.δ' H.n' H.last H.S.s H.links) : mean P (fun ω => ind ¬ Served ρ (rules J w H) (x ω)) ≤ C * .ofReal (J.total H) := by
  refine le_trans (mean_ind_mono P fun ω _ hn => ?_) (Job.chain_sound (Mgf.job h.2.2.1 e m)
    (fun ω _ j => div_nonneg (by rw [loads_eq]; exact energy_nonneg _ _ _) (by exact_mod_cast h.2.2.1.le)) h1 h2
    (E := fun ω => ∃ r ∈ rules J w H, ∀ κ, ρ.Rounds (x ω) r κ → J.Covers (fun j => loads ρ (x ω) j / w) κ)
    fun S hS ω k => ⟨_, List.mem_map_of_mem hS, fun κ hκ => k _ (rounds_of h.1 h.2.1 hκ)⟩)
  exact fun ⟨c, r, hr, k⟩ => hn ⟨r, hr, fun κ hκ => clears_of_covered h _ c (k κ hκ)⟩

/-- The union bound over all rests. -/
theorem pass_ge {good : Deal ρ → Finset (Party ρ) → Party ρ → Prop} {ε : ℝ} (ε0 : 0 ≤ ε)
    (h : ∀ S, #S = ρ.T' → ∀ i ∈ S, mean (deal ρ) (fun d => ind ¬ good d S i) ≤ .ofReal ε) {pass : Deal ρ → Prop}
    (keep : ∀ d, (∀ S, #S = ρ.T' → ∀ i ∈ S, good d S i) → pass d) :
    1 - ρ.N.choose ρ.T' * ρ.T' * ε ≤ ((deal ρ).toOuterMeasure {d | pass d}).toReal := by
  have fail : mean (deal ρ) (fun d => ind ¬ pass d) ≤ .ofReal (ρ.N.choose ρ.T' * ρ.T' * ε) := by
    refine (mean_ind_mono _ (E' := fun d => ∃ p ∈ (powersetCard ρ.T' univ).sigma fun S => S, ¬ good d p.1 p.2) fun d _ hd => ?_).trans
      ((mean_ind_exists_le _ _ _).trans ((sum_le_card_nsmul _ _ (.ofReal ε) fun p hp => ?_).trans_eq ?_))
    · by_contra k
      exact hd (keep d fun S hS i hi => by_contra fun e => k ⟨⟨S, i⟩, mem_sigma.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hS⟩, hi⟩, e⟩)
    · exact h _ (mem_powersetCard.1 (mem_sigma.1 hp).1).2 _ (mem_sigma.1 hp).2
    · rw [card_sigma, sum_congr rfl (g := fun _ => ρ.T') fun S hS => (mem_powersetCard.1 hS).2, sum_const, card_powersetCard, card_univ,
        Fintype.card_fin, smul_eq_mul, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ← Nat.cast_mul, ENNReal.ofReal_natCast]
  have sum := mean_ind_add_not (deal ρ) pass
  rw [mean_ind] at sum
  have := toReal_le_add_ofReal (ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans sum.le)) (by positivity)
    (sum.ge.trans (add_le_add le_rfl fail))
  rw [ENNReal.toReal_one] at this; linarith

theorem first_clears (σ : Row) (x : Pair) (h : ∃ κ ∈ σ.tries x, σ.Clears x κ) : σ.Clears x (((σ.tries x).find? (σ.Clears x ·)).getD 0) := by
  obtain ⟨r, hr, k⟩ := h
  rcases e : (σ.tries x).find? (σ.Clears x ·) with _ | κ
  · exact absurd (decide_eq_true k) (List.find?_eq_none.1 e _ hr)
  · have := List.find?_some e
    exact of_decide_eq_true this
theorem trier_sound (size : ℕ → Size) (h : ∀ t, ∃ J w, Meets (ρ.sized (size t)) J w) (L) {R : ℝ} (R0 : 0 < R)
    (hp : 1 ≤ R * ((deal ρ).toOuterMeasure {d | (ρ.trier size L).pass d}).toReal) : ∃ r ≤ R, (ρ.trier size L).Sound r := by
  have p0 := (mul_pos_iff_of_pos_left R0).1 (zero_lt_one.trans_le hp)
  refine ⟨_, by rw [inv_le_iff_one_le_mul₀ p0]; exact hp, fun d hd S hS hL i hi => ?_, mul_inv_cancel₀ p0.ne'⟩
  obtain ⟨J, w, m⟩ := h #S
  exact passes_of_clears (scale_facts m).2.2.2 (first_clears _ _ (hd S hS hL i hi))

theorem cut_even (h : ρ ∈ rows.drop 9) : ρ.cut = fun _ _ _ => 0 := by
  have : ∀ ρ ∈ rows.drop 9, weights.lookup (ρ.T, ρ.N, ρ.T') = none := by decide +kernel
  funext S i e
  simp [Row.cut, Row.weight, this ρ h, Prod.ext_iff, funext_iff]
end Glaze.Game.Rate
