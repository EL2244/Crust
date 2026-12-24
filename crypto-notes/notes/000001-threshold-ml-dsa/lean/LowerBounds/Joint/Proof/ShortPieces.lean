import LowerBounds.Joint.Proof.ShortPiecesTools

/-! # Short pieces against key-free simulators

For two keys whose shifts are far apart, project on the direction in which their difference has length 1. -/

open Finset

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint

open Real
variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ} {C K Ω Ω' : Type} [Fintype C] [Fintype K] [Fintype Ω] [Fintype Ω']

theorem costH_nonneg (x y : ℝ) : 0 ≤ costH x y := sq_nonneg _
theorem costL_nonneg (x y : ℝ) : 0 ≤ costL x y := abs_nonneg _

theorem dist'_nonneg {T : Type} {cost : ℝ → ℝ → ℝ} (h : ∀ x y, 0 ≤ cost x y) (w : Ω → ℝ) (g : Ω → T) (w' : Ω' → ℝ)
    (g' : Ω' → T) : 0 ≤ dist' cost w g w' g' := finsum_nonneg fun _ => h _ _

theorem dist'_chain {cost : ℝ → ℝ → ℝ} (c0 : cost 0 0 = 0) {k : ℝ}
    (hc : ∀ x₀ x₁ x₂ x₃ x₄, cost x₀ x₄ ≤ k * (cost x₀ x₁ + cost x₂ x₁ + cost x₂ x₃ + cost x₄ x₃))
    (w w' : Ω → ℝ) (γ γ' : Ω' → ℝ) (X₀ X₂ X₄ : Ω → ℝ) (X₁ X₃ : Ω' → ℝ) : dist' cost w X₀ w X₄ ≤
      k * (dist' cost w X₀ γ X₁ + dist' cost w' X₂ γ X₁ + dist' cost w' X₂ γ' X₃ + dist' cost w X₄ γ' X₃) := by
  classical
  set S := univ.image X₀ ∪ univ.image X₂ ∪ univ.image X₄ ∪ univ.image X₁ ∪ univ.image X₃
  have h0 : ∀ ω, X₀ ω ∈ S := fun ω => by simp [S]
  have h2 : ∀ ω, X₂ ω ∈ S := fun ω => by simp [S]
  have h4 : ∀ ω, X₄ ω ∈ S := fun ω => by simp [S]
  have h1 : ∀ ω, X₁ ω ∈ S := fun ω => by simp [S]
  have h3 : ∀ ω, X₃ ω ∈ S := fun ω => by simp [S]
  rw [dist'_eq c0 _ _ h0 h4, dist'_eq c0 _ _ h0 h1, dist'_eq c0 _ _ h2 h1, dist'_eq c0 _ _ h2 h3, dist'_eq c0 _ _ h4 h3]
  simp only [← sum_add_distrib, mul_sum]
  exact sum_le_sum fun u _ => hc ..

theorem part_sq_le {w f X : Ω → ℝ} (w0 : ∀ ω, 0 ≤ w ω) (wf : ∀ ω, w ω ≤ f ω) (s : ℝ) :
    ∑ ω, w ω * X ω ^ 2 ≤ s * ∑ ω, w ω + ∑ ω, f ω * max 0 (X ω ^ 2 - s) := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  nlinarith [mul_le_mul_of_nonneg_right (wf ω) (le_max_left 0 (X ω ^ 2 - s)),
    mul_le_mul_of_nonneg_left (le_max_right 0 (X ω ^ 2 - s)) (w0 ω)]

namespace ShortRun
variable (R : ShortRun ι D C K Ω)

/-- The squared distance of two shifts, in deviations. -/
noncomputable def len (c : C) (a a' : K) : ℝ := ∑ k, ((R.shift c a k - R.shift c a' k) / R.σ k) ^ 2

/-- The direction in which the difference of the shifts has length 1. -/
noncomputable def dir (c : C) (a a' : K) (k : Fin D) : ℝ := (R.shift c a k - R.shift c a' k) / R.σ k ^ 2 / R.len c a a'

variable {R} {c : C} {a a' : K} {b : ℝ}

theorem dir_spec (hb : 0 < b) (h : b ^ 2 / 2 ≤ R.len c a a') : (R.shift c a - R.shift c a') ⬝ᵥ R.dir c a a' = 1 ∧
    R.dir c a a' ≠ 0 ∧ R.proxy (R.dir c a a') ≤ 2 / b ^ 2 := by
  have l0 : 0 < R.len c a a' := lt_of_lt_of_le (by positivity) h
  have one : (R.shift c a - R.shift c a') ⬝ᵥ R.dir c a a' = 1 := by
    rw [← div_self l0.ne']
    conv_rhs => rw [len, sum_div, ← len]
    exact sum_congr rfl fun k _ => by simp only [dir, Pi.sub_apply]; ring
  refine ⟨one, fun e => by simp [e] at one, ?_⟩
  have : R.proxy (R.dir c a a') = R.len c a a' / R.len c a a' ^ 2 := by
    conv_rhs => rw [len, sum_div, ← len]
    exact sum_congr rfl fun k _ => by have := (R.σ_pos k).ne'; simp only [dir]; field_simp
  rw [this, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

theorem rate_le (R : ShortRun ι D C K Ω) : R.rate ≤ 1 := by
  rw [← R.data_prob.2]
  refine sum_le_sum fun c _ => mul_le_of_le_one_right (R.data_prob.1 c) ?_
  rw [← (R.key_prob c).2]
  exact sum_le_sum fun a _ => mul_le_of_le_one_right ((R.key_prob c).1 a)
    ((sum_le_sum fun ω _ => R.pass_le c a ω).trans_eq (R.before_prob c a).2)

/-- The mean over data and one key. -/
noncomputable def avg (R : ShortRun ι D C K Ω) (g : C → K → ℝ) : ℝ := ∑ c, R.data c * ∑ a, R.key c a * g c a

theorem avg_mono {g g' : C → K → ℝ} (h : ∀ c a, g c a ≤ g' c a) : R.avg g ≤ R.avg g' :=
  sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h c a) ((R.key_prob c).1 a)) (R.data_prob.1 c)

theorem avg_lin (g g' : C → K → ℝ) (x y z : ℝ) : R.avg (fun c a => x * g c a + y * g' c a + z) = x * R.avg g + y * R.avg g' + z := by
  simp only [avg, mul_add, sum_add_distrib, mul_left_comm _ x, mul_left_comm _ y, ← mul_sum, ← sum_mul, (R.key_prob _).2,
    R.data_prob.2, one_mul]

theorem avg_swap (g : C → K → ℝ) : R.avg (fun c _ => ∑ a', R.key c a' * g c a') = R.avg g := by
  simp only [avg, ← sum_mul, (R.key_prob _).2, one_mul]

theorem avg_sum {J : Type} [Fintype J] (g : J → C → K → ℝ) : R.avg (fun c a => ∑ j, g j c a) = ∑ j, R.avg (g j) := by
  simp only [avg, mul_sum]
  rw [sum_congr rfl fun c _ => sum_comm, sum_comm]

/-- If long pairs force `Y ≤ u + u'`, with `u` a cost of the first key and `u'` of the second, then `η E[Y] ≤ E[u] + E[u']`. -/
theorem long_mean {η : ℝ} (hL : R.Long b η) (Y u u' : C → K → ℝ) (u0 : ∀ c a, 0 ≤ u c a) (u0' : ∀ c a, 0 ≤ u' c a)
    (η0 : 0 ≤ η) (h : ∀ c a a', b ^ 2 / 2 ≤ R.len c a a' → Y c a ≤ u c a + u' c a') :
    η * R.avg Y ≤ R.avg u + R.avg u' := by
  classical
  have := avg_mono (R := R) (g := fun c a => η * Y c a + 0 * Y c a + 0)
    (g' := fun c a => 1 * u c a + 1 * (∑ a', R.key c a' * u' c a') + 0) fun c a => by
      have m : η * Y c a ≤ η * max 0 (Y c a) := mul_le_mul_of_nonneg_left (le_max_right _ _) η0
      have := mul_le_mul_of_nonneg_right (hL c a) (le_max_left 0 (Y c a))
      rw [pr, sum_mul] at this
      have t := sum_le_sum (s := univ) fun a' _ => show (if b ^ 2 / 2 ≤ R.len c a a' then R.key c a' else 0) * max 0 (Y c a) ≤
          R.key c a' * (u c a + u' c a') by
        split_ifs with l
        · exact mul_le_mul_of_nonneg_left (max_le (add_nonneg (u0 ..) (u0' ..)) (h c a a' l)) ((R.key_prob c).1 a')
        · rw [zero_mul]; exact mul_nonneg ((R.key_prob c).1 a') (add_nonneg (u0 ..) (u0' ..))
      simp only [mul_add, sum_add_distrib, ← sum_mul, (R.key_prob c).2] at t
      have e : (∑ a', (if b ^ 2 / 2 ≤ ∑ k, ((R.shift c a k - R.shift c a' k) / R.σ k) ^ 2 then R.key c a' else 0) *
        max 0 (Y c a)) = (∑ a', if b ^ 2 / 2 ≤ R.len c a a' then R.key c a' else 0) * max 0 (Y c a) := by
        rw [sum_mul]; congr
      have this' : η * max 0 (Y c a) ≤ (∑ a', if b ^ 2 / 2 ≤ R.len c a a' then R.key c a' else 0) * max 0 (Y c a) := by
        rw [← e]; convert this
      linarith
  rw [avg_lin, avg_lin, avg_swap] at this
  linarith

end ShortRun
open ShortRun

theorem short_core (R : ShortRun ι D C K Ω) (m : C → K → ι → Fin D → ℝ) (Q : C → K → ι → (Fin D → ℝ) → ℝ)
    (γ : ι → C → Ω' → ℝ) (out : ι → C → Ω' → (ι → Fin D → ℝ) × (Fin D → ℝ)) {b η E : ℝ} (hT : 2 ≤ Fintype.card ι)
    (hb : 0 < b) (hp : 0 < R.rate) (hL : R.Long b η) (η0 : 0 ≤ η)
    (ht : ∀ c a i, Tails (R.before c a) (R.piece · i) (m c a i) (Q c a i)) (hQ : ∀ c a v, ∑ i, Q c a i v ≤ R.proxy v)
    (γ0 : ∀ h c ω', 0 ≤ γ h c ω') {cost : ℝ → ℝ → ℝ} (hc : Merges cost) (c0 : ∀ x y, 0 ≤ cost x y) {k x y : ℝ} (k0 : 0 ≤ k)
    (y0 : 0 ≤ y) (chain : ∀ x₀ x₁ x₂ x₃ x₄, cost x₀ x₄ ≤ k * (cost x₀ x₁ + cost x₂ x₁ + cost x₂ x₃ + cost x₄ x₃))
    (core : ∀ (w X : Ω → ℝ), (∀ ω, 0 ≤ w ω) → x * ∑ ω, w ω - y * ∑ ω, w ω * X ω ^ 2 ≤ dist' cost w X w fun ω => X ω + 1)
    (hE : ∀ h, R.err cost {h}ᶜ (γ h) (out h) ≤ E) :
    η * ((x - y * (4 * ((1 + log (2 / R.rate)) / (Fintype.card ι * b ^ 2)))) * R.rate) ≤ 4 * k * E := by
  have T0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega)
  choose g hg using fun h : ι => Fintype.exists_ne_of_one_lt_card (by omega) h
  set lam := log (2 / R.rate) with hlam
  have lam0 : 0 ≤ lam := log_nonneg (by rw [le_div_iff₀ hp]; linarith [R.rate_le])
  let e : ι → C → K → ℝ := fun h c a => dist' cost (R.pass c a) (R.view {h}ᶜ c a) (γ h c) (out h c)
  let u : C → K → ℝ := fun c a => k / Fintype.card ι * ∑ h, (e (g h) c a + e h c a)
  have u0 : ∀ c a, 0 ≤ u c a := fun c a => mul_nonneg (by positivity)
    (sum_nonneg fun h _ => add_nonneg (dist'_nonneg c0 ..) (dist'_nonneg c0 ..))
  have uE : R.avg u ≤ 2 * k * E := by
    have := avg_lin (R := R) (fun c a => ∑ h, (e (g h) c a + e h c a)) (fun _ _ => 0) (k / Fintype.card ι) 0 0
    simp only [mul_zero, add_zero, zero_mul] at this
    rw [show R.avg u = _ from this, avg_sum, div_mul_eq_mul_div, div_le_iff₀ T0]
    have := sum_le_card_nsmul univ (fun h => R.avg fun c a => e (g h) c a + e h c a) (2 * E) fun h _ => by
      have := avg_lin (R := R) (e (g h)) (e h) 1 1 0
      simp only [one_mul, add_zero] at this
      rw [this]; linarith [show R.avg (e (g h)) ≤ E from hE (g h), show R.avg (e h) ≤ E from hE h]
    rw [nsmul_eq_mul, card_univ] at this
    nlinarith
  have main := long_mean hL (fun c a => (x - y * (4 * lam / (Fintype.card ι * b ^ 2))) * (∑ ω, R.pass c a ω) + 0 * 0 +
      -(y * (4 / (Fintype.card ι * b ^ 2)) * R.rate)) u u u0 u0 η0 fun c a a' l => by
    obtain ⟨d1, d0, dp⟩ := dir_spec hb l
    set v := R.dir c a a'
    have one : ∀ h, x * ∑ ω, R.pass c a ω - y * (2 * Q c a h v * (lam * ∑ ω, R.pass c a ω + R.rate)) ≤
        k * (e (g h) c a + e h c a + (e (g h) c a' + e h c a')) := fun h => by
      obtain ⟨q0, tl⟩ := ht c a h v d0
      let X : Ω → ℝ := fun ω => (R.piece ω h - m c a h) ⬝ᵥ v
      let φ : (ι → Fin D → ℝ) × (Fin D → ℝ) → ℝ := fun t => (t.1 h - m c a h) ⬝ᵥ v
      let ψ : (ι → Fin D → ℝ) × (Fin D → ℝ) → ℝ := fun t => (t.2 - ∑ i, t.1 i - R.shift c a' - m c a h) ⬝ᵥ v
      have e1 : ∀ a₁, (fun ω => φ (R.view {g h}ᶜ c a₁ ω)) = X := fun a₁ => funext fun ω => by
        simp [φ, X, view, (hg h).symm]
      have e2 : ∀ a₁ ω, ψ (R.view {h}ᶜ c a₁ ω) = X ω + (R.shift c a₁ - R.shift c a') ⬝ᵥ v := fun a₁ ω => by
        have : ∑ i, (if i ∈ ({h}ᶜ : Finset ι) then R.piece ω i else 0) = ∑ i, R.piece ω i - R.piece ω h := by
          rw [sum_ite_mem, univ_inter, eq_sub_iff_add_eq, ← sum_compl_add_sum {h}, sum_singleton]
        simp only [ψ, X, view, resp, this, ← add_dotProduct]; congr 1; abel
      have m1 := fun a₁ => dist'_map hc (R.pass_nonneg c a₁) (γ0 (g h) c) (R.view {g h}ᶜ c a₁) (out (g h) c) φ
      have m2 := fun a₁ => dist'_map hc (R.pass_nonneg c a₁) (γ0 h c) (R.view {h}ᶜ c a₁) (out h c) ψ
      have m3 := m2 a; have m4 := m2 a'
      simp only [e1] at m1
      simp only [e2, d1, sub_self, zero_dotProduct, add_zero] at m3 m4
      have ch := dist'_chain hc.zero chain (R.pass c a) (R.pass c a') (γ (g h) c) (γ h c) X X (fun ω => X ω + 1)
        (fun ω => φ (out (g h) c ω)) fun ω => ψ (out h c ω)
      have M := (part_sq_le (X := X) (R.pass_nonneg c a) (R.pass_le c a) (2 * Q c a h v * lam)).trans
        (add_le_add le_rfl (excess_le q0 (by positivity) tl))
      rw [show -(2 * Q c a h v * lam) / (2 * Q c a h v) = -lam by field_simp, exp_neg, hlam, exp_log (by positivity),
        ← hlam, inv_div] at M
      have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (m1 a) (m1 a')) m4) m3) k0
      have co := core (R.pass c a) X (R.pass_nonneg c a)
      have := mul_le_mul_of_nonneg_left M y0
      simp only [e]; linarith
    have s := sum_le_sum (s := univ) fun h _ => one h
    have p0 : 0 ≤ lam * ∑ ω, R.pass c a ω + R.rate :=
      add_nonneg (mul_nonneg lam0 (sum_nonneg fun ω _ => R.pass_nonneg c a ω)) hp.le
    have q := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((hQ c a v).trans dp) p0) y0
    simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, mul_assoc, ← sum_mul] at s
    rw [sum_add_distrib] at s
    refine le_of_mul_le_mul_left ?_ T0
    have e1 : Fintype.card ι * (u c a + u c a') = k * (∑ h, (e (g h) c a + e h c a) + ∑ h, (e (g h) c a' + e h c a')) := by
      simp only [u]; field_simp
    have e2 : Fintype.card ι * ((x - y * (4 * lam / (Fintype.card ι * b ^ 2))) * (∑ ω, R.pass c a ω) + 0 * 0 +
        -(y * (4 / (Fintype.card ι * b ^ 2)) * R.rate)) = Fintype.card ι * (x * ∑ ω, R.pass c a ω) -
        2 * (y * (2 / b ^ 2 * (lam * ∑ ω, R.pass c a ω + R.rate))) := by field_simp; ring
    rw [e1, e2]; linarith
  rw [avg_lin (R := R) (fun c a => ∑ ω, R.pass c a ω) (fun _ _ => 0)] at main
  refine le_trans (le_of_eq ?_) (main.trans (by linarith))
  rw [show R.avg (fun c a => ∑ ω, R.pass c a ω) = R.rate from rfl]; ring

theorem claimShortPieces : ClaimShortPieces := by
  intro ι _ _ D C K Ω Ω' _ _ _ _ R m Q γ out b η E hT hb hp hL ht hQ γ0 κ
  have T0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega)
  have κ0 : 0 ≤ κ := div_nonneg (add_nonneg zero_le_one (log_nonneg (by rw [le_div_iff₀ hp]; linarith [R.rate_le])))
    (by positivity)
  obtain ⟨h₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have E0 : ∀ {cost : ℝ → ℝ → ℝ}, (∀ x y, 0 ≤ cost x y) → R.err cost {h₀}ᶜ (γ h₀) (out h₀) ≤ E → 0 ≤ E := fun c0 h =>
    le_trans (sum_nonneg fun c _ => mul_nonneg (R.data_prob.1 c) (sum_nonneg fun a _ =>
      mul_nonneg ((R.key_prob c).1 a) (finsum_nonneg fun _ => c0 _ _))) h
  refine ⟨fun hE => ?_, fun hE => ?_⟩ <;> rcases le_total η 0 with η0 | η0
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) hp.le)
      (E0 costH_nonneg (hE h₀))
  · have := short_core R m Q γ out hT hb hp hL η0 ht hQ γ0 merges_H costH_nonneg (k := 4)
      (x := 2 * (1 + 16 * κ)⁻¹ - (1 + 16 * κ)⁻¹ ^ 2) (y := 4 * (1 + 16 * κ)⁻¹ ^ 2) (by norm_num) (by positivity)
      (fun x₀ x₁ x₂ x₃ x₄ => by
        have := sq_sum_le_card_mul_sum_sq (s := univ) (f := ![√x₀ - √x₁, -(√x₂ - √x₁), √x₂ - √x₃, -(√x₄ - √x₃)])
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, card_univ, Fintype.card_fin, Matrix.cons_val_zero,
          Matrix.cons_val_succ, Nat.cast_ofNat] at this
        push_cast at this
        unfold costH; linarith)
      (fun w X hw => le_trans (le_of_eq (by ring)) (shift_H hw X (1 + 16 * κ)⁻¹)) hE
    refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) this) (by norm_num : (0 : ℝ) < 4 * 4)
    change _ = η * ((_ - _ * (4 * κ)) * _)
    field_simp; ring
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
      (by positivity)) (E0 costL_nonneg (hE h₀))
  · obtain ⟨s, hs⟩ : ∃ s, s = √(1 + 48 * κ) := ⟨_, rfl⟩
    have s0 : 0 < s := hs ▸ sqrt_pos.2 (by positivity)
    have s2 : κ = (s ^ 2 - 1) / 48 := by rw [hs, sq_sqrt (by positivity)]; ring
    have := short_core R m Q γ out hT hb hp hL η0 ht hQ γ0 merges_L costL_nonneg (k := 1)
      (x := 3 / (2 * (s / 2) ^ 3) * ((s / 2) ^ 2 - 1 / 12)) (y := 3 / (2 * (s / 2) ^ 3)) zero_le_one (by positivity)
      (fun x₀ x₁ x₂ x₃ x₄ => by
        unfold costL
        linarith [abs_sub_le x₀ x₁ x₄, abs_sub_le x₁ x₂ x₄, abs_sub_le x₂ x₃ x₄, abs_sub_comm x₁ x₂, abs_sub_comm x₃ x₄])
      (fun w X hw => le_trans (le_of_eq (by ring)) (shift_L w hw X (half_pos s0))) hE
    refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) this) (by norm_num : (0 : ℝ) < 4 * 1)
    change _ = η * ((_ - _ * (4 * κ)) * _)
    rw [← hs, s2]; field_simp; ring

end LowerBounds.Joint
