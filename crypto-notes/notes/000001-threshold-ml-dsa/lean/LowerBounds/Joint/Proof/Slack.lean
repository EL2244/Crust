import LowerBounds.Joint.Statement.Shares
import LowerBounds.Joint.Proof.Product

/-! # Slack, whole pieces, and the map onto `𝔽₂` -/

open Finset

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint

theorem mean_gap {Ω : Type} [Fintype Ω] {p₀ p₁ g : Ω → ℝ} {ε W : ℝ} (h₀ : IsProb p₀) (h₁ : IsProb p₁)
    (hW : Width W g) (hc : Close ε p₀ p₁ g) : |∑ ω, p₀ ω * g ω - ∑ ω, p₁ ω * g ω| ≤ ε * W := by
  obtain ⟨a, ha⟩ := hW
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans (hc (fun _ => 0) fun _ => ⟨le_rfl, zero_le_one⟩)
  by_cases W0 : W ≤ 0
  · obtain ⟨ω₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero (h₀.2 ▸ one_ne_zero : ∑ ω, p₀ ω ≠ 0)
    have : W = 0 := by linarith [(ha ω₀).1, (ha ω₀).2]
    have e : ∀ ω, g ω = a := fun ω => by linarith [(ha ω).1, (ha ω).2]
    simp [e, ← sum_mul, h₀.2, h₁.2, this]
  push Not at W0
  have := hc (fun t => max 0 (min ((t - a) / W) 1)) fun t => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have e : ∀ ω, max 0 (min ((g ω - a) / W) 1) = (g ω - a) / W := fun ω => by
    rw [min_eq_left ((div_le_one W0).2 (by linarith [(ha ω).2])), max_eq_right (div_nonneg (by linarith [(ha ω).1]) W0.le)]
  simp only [e, ← mul_div_assoc, ← sum_div, ← sub_div, mul_sub, sum_sub_distrib, ← sum_mul, h₀.2, h₁.2] at this
  rw [abs_div, abs_of_pos W0, div_le_iff₀ W0] at this
  refine le_trans (le_of_eq (congrArg _ ?_)) this; ring

theorem claimSlackTest : ClaimSlackTest := by
  intro Ω J _ _ p₀ p₁ g q s₀ s₁ W ε h₀ h₁ c₀ c₁ hW hq hc
  have gap := fun j => mean_gap h₀ h₁ (hW j) (hc j)
  choose a ha using hW
  have hs : ∀ ω, ∑ j, a j ≤ ∑ j, g j ω ∧ ∑ j, g j ω ≤ ∑ j, a j + ∑ j, W j := fun ω =>
    ⟨sum_le_sum fun j _ => (ha j ω).1, by rw [← sum_add_distrib]; exact sum_le_sum fun j _ => (ha j ω).2⟩
  obtain ⟨ω₀, -, n₀⟩ := exists_ne_zero_of_sum_ne_zero (h₀.2 ▸ one_ne_zero : ∑ ω, p₀ ω ≠ 0)
  obtain ⟨k₀, e₀⟩ := c₀ ω₀ (lt_of_le_of_ne (h₀.1 _) n₀.symm)
  have same : ∀ (s : ℝ) (p : Ω → ℝ), IsProb p → |s - s₀| ≤ |s₀ - s₁| →
      (∀ ω, 0 < p ω → ∃ k : ℤ, ∑ j, g j ω = s + q * k) → ∑ j, ∑ ω, p ω * g j ω = s + q * k₀ := fun s p hp hs' c => by
    rw [sum_comm, ← one_mul (s + q * k₀), ← hp.2, sum_mul]
    refine sum_congr rfl fun ω _ => ?_
    rcases (hp.1 ω).eq_or_lt with z | z
    · simp [← z]
    obtain ⟨k, e⟩ := c ω z
    have : q * ((k - k₀ : ℤ) : ℝ) = 0 := Var.int_mul_small (by
      have := abs_le.1 hs'
      push_cast; rw [abs_lt]
      constructor <;> linarith [(hs ω).1, (hs ω).2, (hs ω₀).1, (hs ω₀).2])
    push_cast at this
    rw [← mul_sum, e]; congr 1; linarith
  have m₀ := same s₀ p₀ h₀ (by simp) c₀
  have m₁ := same s₁ p₁ h₁ (by rw [abs_sub_comm]) c₁
  rw [show s₀ - s₁ = ∑ j, (∑ ω, p₀ ω * g j ω - ∑ ω, p₁ ω * g j ω) by rw [sum_sub_distrib, m₀, m₁]; ring]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => gap j)

/-- If no estimate linear in `g` does well, the covariance of `s` with `g` is small. -/
theorem cov_le {Ω : Type} [Fintype Ω] {w : Ω → ℝ} (g s : Ω → ℝ) {ε : ℝ}
    (h : ∀ a b : ℝ, (1 - ε) * variance w s ≤ ∑ ω, w ω * (s ω - (a + b * g ω)) ^ 2) :
    (∑ ω, w ω * ((s ω - ∑ ω', w ω' * s ω') * (g ω - ∑ ω', w ω' * g ω'))) ^ 2 ≤ ε * variance w s * variance w g := by
  set ms := ∑ ω', w ω' * s ω'
  set mg := ∑ ω', w ω' * g ω'
  set c := ∑ ω, w ω * ((s ω - ms) * (g ω - mg))
  have q : ∀ t : ℝ, 0 ≤ variance w g * (t * t) + -(2 * c) * t + ε * variance w s := fun t => by
    have := h (ms - t * mg) t
    have e : ∑ ω, w ω * (s ω - (ms - t * mg + t * g ω)) ^ 2 = variance w s - 2 * t * c + t ^ 2 * variance w g := by
      simp only [variance, c, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun ω _ => by ring
    rw [e] at this; nlinarith
  have := discrim_le_zero q
  rw [discrim] at this; nlinarith

theorem claimSlackVar : ClaimSlackVar := by
  intro Ω J _ _ w s g ε hw hε hs h
  have v0 : ∀ f : Ω → ℝ, 0 ≤ variance w f := fun f => sum_nonneg fun ω _ => mul_nonneg (hw.1 ω) (sq_nonneg _)
  have a := fun j => Real.le_sqrt_of_sq_le (cov_le (g j) s (h j))
  have e : variance w s = ∑ j, ∑ ω, w ω * ((s ω - ∑ ω', w ω' * s ω') * (g j ω - ∑ ω', w ω' * g j ω')) := by
    have m : ∑ ω', w ω' * s ω' = ∑ j, ∑ ω', w ω' * g j ω' := by
      simp only [hs, mul_sum]; exact sum_comm
    rw [sum_comm, variance]
    exact sum_congr rfl fun ω _ => by rw [← mul_sum, ← mul_sum, sum_sub_distrib, ← m, ← hs, sq]
  simp only [Real.sqrt_mul (mul_nonneg hε (v0 s)), Real.sqrt_mul hε] at a
  rcases (Real.sqrt_nonneg (variance w s)).eq_or_lt with z | z
  · rw [← z]; positivity
  refine le_of_mul_le_mul_left ?_ z
  rw [Real.mul_self_sqrt (v0 s), mul_left_comm, ← mul_assoc, mul_sum]
  exact e.trans_le (sum_le_sum fun j _ => a j)

theorem claimPieces : ClaimPieces := by
  intro ι P _ _ _ holders T f hT hf
  have big : ∀ p, #(holders p)ᶜ ≤ T - 1 := fun p => by
    by_contra c
    obtain ⟨S, hS, cS⟩ := exists_subset_card_eq (s := (holders p)ᶜ) (n := T) (by omega)
    obtain ⟨i, hi⟩ := hT S cS p
    exact mem_compl.1 (hS (mem_inter.1 hi).1) (mem_inter.1 hi).2
  choose g hg using hf
  constructor
  · rw [← card_univ, ← card_powersetCard]
    refine (card_le_card (t := univ.biUnion fun p => powersetCard f (holders p)ᶜ) fun J hJ => ?_).trans
      (card_biUnion_le.trans ?_)
    · have c := (mem_powersetCard.1 hJ).2
      exact mem_biUnion.2 ⟨g J c, mem_univ _, mem_powersetCard.2 ⟨subset_compl_iff_disjoint_right.2 (hg J c), c⟩⟩
    · rw [← card_univ, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun p _ => by rw [card_powersetCard]; exact Nat.choose_le_choose f (big p)
  · intro e i
    have eq : ∀ J c, (holders (g J c))ᶜ = J := fun J c =>
      (eq_of_subset_of_card_le (subset_compl_iff_disjoint_right.2 (hg J c)) (by rw [c, e]; exact big _)).symm
    rw [← card_univ, ← card_erase_of_mem (mem_univ i), ← card_powersetCard]
    refine card_le_card_of_surjOn (fun p => (holders p)ᶜ) fun J hJ => ?_
    obtain ⟨s, c⟩ := mem_powersetCard.1 hJ
    refine ⟨g J c, mem_filter.2 ⟨mem_univ _, ?_⟩, eq J c⟩
    by_contra n
    exact notMem_erase i univ (s (eq J c ▸ mem_compl.2 n))

theorem claimRingOneShare : ClaimRingOneShare := by
  intro R ι _ _ _ φ e T row σ h1 hN hrec hpriv
  have two : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
  by_contra hσ
  have pair : ∀ (S : Finset ι) (lam : ι → R) (κ : Fin (e + 1) → R), ∑ i ∈ S, lam i • row i = Pi.single 0 σ → φ (κ 0) = 1 →
      ∑ i ∈ S, φ (lam i) * φ (row i ⬝ᵥ κ) = 1 := fun S lam κ h k0 => by
    have := congrArg (fun v => φ (v ⬝ᵥ κ)) h
    simpa [sum_dotProduct, k0, two _ hσ] using this
  have all : ∀ S : Finset ι, #S = T → ∀ κ : Fin (e + 1) → R, φ (κ 0) = 1 → ∑ i ∈ S, φ (row i ⬝ᵥ κ) = 1 :=
      fun S c κ k0 => by
    obtain ⟨lam, hl⟩ := hrec S c
    rw [← pair S lam κ hl k0]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨κ', k0', hk⟩ := hpriv (S.erase i) (by rw [card_erase_of_mem hi, c])
    have := pair S lam κ' hl k0'
    rw [← add_sum_erase _ _ hi, sum_eq_zero fun j hj => by rw [hk j hj, map_zero, mul_zero], add_zero] at this
    rw [two (φ (lam i)) (left_ne_zero_of_mul (this ▸ one_ne_zero)), one_mul]
  obtain ⟨U, -, cU⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := T + 1) (by simpa using hN)
  obtain ⟨J, hJ, cJ⟩ := exists_subset_card_eq (s := U) (n := T - 1) (by omega)
  obtain ⟨κ, k0, hk⟩ := hpriv J cJ
  obtain ⟨j, hj⟩ := card_pos.1 (show 0 < #J by omega)
  have same : ∀ i ∈ U, φ (row i ⬝ᵥ κ) = 0 := fun i hi => by
    have a := all (U.erase i) (by rw [card_erase_of_mem hi, cU]; rfl) κ k0
    have b := all (U.erase j) (by rw [card_erase_of_mem (hJ hj), cU]; rfl) κ k0
    have a' := add_sum_erase U (fun i => φ (row i ⬝ᵥ κ)) hi
    have b' := add_sum_erase U (fun i => φ (row i ⬝ᵥ κ)) (hJ hj)
    rw [a] at a'; rw [b, hk j hj, map_zero] at b'
    exact add_right_cancel (a'.trans b'.symm)
  have := all (U.erase j) (by rw [card_erase_of_mem (hJ hj), cU]; rfl) κ k0
  rw [sum_eq_zero fun i hi => same i (mem_of_mem_erase hi)] at this
  exact zero_ne_one this

open Polynomial in
theorem claimRingOntoF2 : ClaimRingOntoF2 := by
  intro n
  refine ⟨AdjoinRoot.lift (Int.castRingHom (ZMod 2)) 1 (by simp; rfl), fun σ => ?_⟩
  set I := Ideal.span {2, 1 - AdjoinRoot.root ((X : ℤ[X]) ^ n + 1)}
  constructor
  · induction σ using AdjoinRoot.induction_on with
    | ih p =>
      intro h
      rw [AdjoinRoot.lift_mk, show (1 : ZMod 2) = Int.castRingHom (ZMod 2) 1 by simp, eval₂_hom, eq_intCast,
        ZMod.intCast_zmod_eq_zero_iff_dvd] at h
      obtain ⟨k, hk⟩ := h
      obtain ⟨r, hr⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := 1)
      have : p = C k * 2 + -r * (1 - X) := by
        rw [hk] at hr
        simp only [Nat.cast_ofNat, map_mul, map_ofNat, map_one] at hr
        linear_combination hr
      rw [this, map_add, map_mul, map_mul, map_sub, map_one, map_ofNat, AdjoinRoot.mk_X]
      exact Ideal.mem_span_pair.2 ⟨_, _, rfl⟩
  · intro h
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 h
    simp only [map_add, map_mul, map_sub, map_one, map_ofNat, AdjoinRoot.lift_root, sub_self, mul_zero, add_zero]
    rw [show (2 : ZMod 2) = 0 from rfl, mul_zero]

end LowerBounds.Joint
