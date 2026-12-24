import LatticeCommitment.Key
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! The statistical errors ε₁, ε₂ and g of Section A, leftover hashing (Lemma 3) and guessing (Lemma 6). -/
open Finset BigOperators FiniteLaw

namespace LatticeCommitment

section defs
variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]

/-- The sum r + r' of two bit vectors over the integers. -/
def addBits (ρ : (ι → Fin 2) × (ι → Fin 2)) (c : ι) : Fin 3 := ⟨ρ.1 c + ρ.2 c, by omega⟩

/-- ε₁ = SD(f(r), U). -/
noncomputable def eps1 (f : (ι → Fin 2) → V) : ℝ := SD (law (unif _) f) (unif V)

/-- ε₂ = SD((r + r', f(r)), (r + r', U)). -/
noncomputable def eps2 (f : (ι → Fin 2) → V) : ℝ :=
  SD (law (unif _) fun ρ => (addBits ρ, f ρ.1)) (law (unif _) fun s : _ × V => (addBits s.1, s.2))

/-- The mean of F(W) for W binomial with parameters (m, 1/2). -/
noncomputable def binomialMean (m : ℕ) (F : ℕ → ℝ) : ℝ := ∑ w ∈ range (m + 1), (m.choose w : ℝ) / 2 ^ m * F w

/-- E(a) of Lemma 3. -/
noncomputable def E (L : ℝ) (m : ℕ) (a : ℝ) : ℝ := binomialMean m fun w => min 1 (2 ^ ((a + L - w) / 2 - 1))

/-- g of Section A. -/
noncomputable def g (L : ℝ) (m : ℕ) : ℝ := binomialMean m fun w => min 1 (2 ^ (L - w))

/-- Distinct inputs collide with probability at most 1/|V| over the key. -/
def Universal {K S : Type*} [Fintype K] (h : K → S → V) : Prop :=
  ∀ r r', r ≠ r' → prob (fun k => h k r = h k r') ≤ 1 / Fintype.card V
end defs

section general
variable {Ω T V K : Type*} [Fintype Ω] [Fintype V] [DecidableEq V] [Fintype K]

theorem prob_mono {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) : prob P ≤ prob Q :=
  expect_le_expect fun ω _ => by
    by_cases hp : P ω
    · simp [hp, h ω hp]
    · simp only [hp, if_false]; split_ifs <;> norm_num

theorem prob_or_le (P Q : Ω → Prop) : prob (fun ω => P ω ∨ Q ω) ≤ prob P + prob Q := by
  unfold prob
  rw [← expect_add_distrib]
  exact expect_le_expect fun ω _ => by by_cases P ω <;> by_cases Q ω <;> simp [*]

theorem prob_exists_le {J : Type*} (s : Finset J) (P : J → Ω → Prop) :
    prob (fun ω => ∃ j ∈ s, P j ω) ≤ ∑ j ∈ s, prob (P j) := by
  unfold prob
  rw [← expect_sum_comm]
  refine expect_le_expect fun ω _ => ?_
  have h0 : ∀ j ∈ s, (0 : ℝ) ≤ @ite _ (P j ω) (Classical.propDecidable _) 1 0 := fun j _ => by split_ifs <;> norm_num
  split_ifs with h
  · obtain ⟨j, hj, hp⟩ := h
    simpa [hp] using single_le_sum h0 hj
  · exact sum_nonneg h0

theorem markov {F : Ω → ℝ} (h0 : ∀ ω, 0 ≤ F ω) {c t : ℝ} (hc : 0 ≤ c) (ht : 0 < t) (h : 𝔼 ω, F ω ≤ c) :
    prob (fun ω => t * c < F ω) ≤ 1 / t := by
  rcases hc.eq_or_lt with rfl | hc
  · have hz := (expect_eq_zero_iff_of_nonneg fun ω _ => h0 ω).1 (le_antisymm h (expect_nonneg fun ω _ => h0 ω))
    have : prob (fun ω => t * 0 < F ω) = 0 := expect_eq_zero fun ω m => by simp [hz ω m]
    rw [this]; positivity
  · calc _ ≤ 𝔼 ω, F ω / (t * c) := expect_le_expect fun ω _ => by
          split_ifs with hh
          · rw [le_div_iff₀ (by positivity)]; linarith
          · have := h0 ω; positivity
      _ ≤ c / (t * c) := by rw [← expect_div]; gcongr
      _ = _ := by field_simp

theorem SD_le_one {p q : V → ℝ} (hp : IsDist p) (hq : IsDist q) : SD p q ≤ 1 := by
  have : ∑ x, |p x - q x| ≤ ∑ x, (p x + q x) := sum_le_sum fun x _ => by
    have := hp.nonneg x; have := hq.nonneg x; rw [abs_le]; constructor <;> linarith
  rw [sum_add_distrib, hp.sum_one, hq.sum_one] at this
  unfold SD; linarith

/-- χ of the proof of Lemma 3. -/
noncomputable def chi (p : V → ℝ) : ℝ := Fintype.card V * ∑ z, p z ^ 2 - 1

variable [Nonempty V]

theorem chi_eq {p : V → ℝ} (hp : IsDist p) : chi p = ∑ z, Fintype.card V * (p z - unif V z) ^ 2 := by
  have : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : ∀ z, Fintype.card V * (p z - unif V z) ^ 2 = Fintype.card V * p z ^ 2 - 2 * p z + unif V z := fun z => by
    unfold unif; field_simp; ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hp.sum_one, unif_isDist.sum_one, chi]
  ring

theorem chi_nonneg {p : V → ℝ} (hp : IsDist p) : 0 ≤ chi p := by rw [chi_eq hp]; positivity

/-- SD ≤ √χ / 2, in the linear form that holds for every u > 0. -/
theorem SD_le_chi {p : V → ℝ} (hp : IsDist p) {u : ℝ} (hu : 0 < u) : SD p (unif V) ≤ (chi p / u + u) / 4 := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have : ∑ z, |p z - unif V z| ≤ ∑ z, (Fintype.card V * (p z - unif V z) ^ 2 / u + u * unif V z) / 2 :=
    sum_le_sum fun z _ => by
      rw [← sq_abs]
      generalize |p z - unif V z| = d
      have : Fintype.card V * d ^ 2 / u + u * unif V z - 2 * d = (Fintype.card V * d - u) ^ 2 / (u * Fintype.card V) := by
        unfold unif; field_simp; ring
      have h2 : 0 ≤ (Fintype.card V * d - u) ^ 2 / (u * Fintype.card V) := by positivity
      linarith
  rw [← sum_div, sum_add_distrib, ← sum_div, ← chi_eq hp, ← mul_sum, unif_isDist.sum_one] at this
  unfold SD; linarith

/-- The uniform distribution on a finite set. -/
noncomputable def unifOn [DecidableEq Ω] (Z : Finset Ω) (ω : Ω) : ℝ := if ω ∈ Z then 1 / Z.card else 0

theorem unifOn_isDist [DecidableEq Ω] {Z : Finset Ω} (hZ : Z.Nonempty) : IsDist (unifOn Z) := by
  have : (Z.card : ℝ) ≠ 0 := by exact_mod_cast hZ.card_pos.ne'
  refine ⟨fun ω => by unfold unifOn; split_ifs <;> positivity, ?_⟩
  simp [unifOn, this]

theorem expect_chi [DecidableEq Ω] [Nonempty K] {h : K → Ω → V} {Z : Finset Ω} (hZ : Z.Nonempty)
    (hu : ∀ r ∈ Z, ∀ r' ∈ Z, r ≠ r' → prob (fun k => h k r = h k r') ≤ 1 / Fintype.card V) :
    𝔼 k, chi (law (unifOn Z) (h k)) ≤ Fintype.card V / Z.card := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hc : (0 : ℝ) < Z.card := by exact_mod_cast hZ.card_pos
  have hd := unifOn_isDist hZ
  have e : ∀ k, ∑ z, law (unifOn Z) (h k) z ^ 2
      = ∑ r, ∑ r', unifOn Z r * unifOn Z r' * @ite _ (h k r = h k r') (Classical.propDecidable _) 1 0 := fun k => by
    simp only [sq]
    rw [sum_law_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [law, mul_sum]
    exact sum_congr rfl fun r' _ => by by_cases hh : h k r = h k r' <;> simp [hh, eq_comm]
  have b : ∑ r, ∑ r', unifOn Z r * unifOn Z r' * prob (fun k => h k r = h k r')
      ≤ ∑ r, ∑ r', (unifOn Z r * unifOn Z r' / Fintype.card V + if r = r' then unifOn Z r / Z.card else 0) :=
    sum_le_sum fun r _ => sum_le_sum fun r' _ => by
      unfold unifOn
      by_cases m : r ∈ Z <;> by_cases m' : r' ∈ Z <;> by_cases e : r = r' <;> simp only [*, if_true, if_false]
      · simp [prob, div_eq_mul_inv]; positivity
      · have := hu r m r' m' e
        rw [add_zero, div_eq_mul_one_div (_ * _)]; gcongr
      all_goals simp_all
  simp only [sum_add_distrib, ← sum_div, ← mul_sum, hd.sum_one, sum_ite_eq, mem_univ, if_true, mul_one] at b
  simp only [chi, e, expect_sub_distrib, ← mul_expect, expect_sum_comm, Fintype.expect_const]
  have := mul_le_mul_of_nonneg_left b hN.le
  rw [mul_add, mul_one_div_cancel hN.ne', mul_one_div] at this
  simp only [prob, mul_sum] at this ⊢
  linarith

/-- The points with the same value of γ as ω. -/
def fiber [DecidableEq T] (γ : Ω → T) (t : T) : Finset Ω := univ.filter (γ · = t)

theorem fiber_nonempty [DecidableEq T] (γ : Ω → T) (ω : Ω) : (fiber γ (γ ω)).Nonempty := ⟨ω, by simp [fiber]⟩

/-- The distance between (γ, f) and (γ, U) is the mean over γ of the distance for the conditional law of f. -/
theorem SD_joint [DecidableEq Ω] [Fintype T] [DecidableEq T] (γ : Ω → T) (f : Ω → V) :
    SD (law (unif Ω) fun ω => (γ ω, f ω)) (law (unif _) fun s : Ω × V => (γ s.1, s.2))
      = 𝔼 ω, SD (law (unifOn (fiber γ (γ ω))) f) (unif V) := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have w : ∀ t, law (unif Ω) γ t = (fiber γ t).card / Fintype.card Ω := fun t => by
    simp [law, unif, fiber, ← sum_filter, div_eq_mul_inv]
  have := sum_law_mul (unif Ω) γ fun t => SD (law (unifOn (fiber γ t)) f) (unif V)
  rw [expect_eq, sum_div]
  simp only [unif, one_div, ← div_eq_inv_mul] at this ⊢
  rw [← this]
  simp only [SD, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun t _ => sum_congr rfl fun z _ => ?_
  have w0 : 0 ≤ law (unif Ω) γ t := by rw [w]; positivity
  rw [mul_left_comm, ← abs_of_nonneg w0, ← abs_mul, mul_sub]
  congr 3
  · rw [w, law, law, mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h1 : γ ω = t <;> by_cases h2 : f ω = z <;> simp [unifOn, fiber, unif, h1, h2]
    have : ((fiber γ t).card : ℝ) ≠ 0 := by exact_mod_cast (h1 ▸ fiber_nonempty γ ω).card_pos.ne'
    unfold fiber at this
    field_simp
  · simp only [law, Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h1 : γ ω = t <;> simp [h1, unif, mul_comm]

omit [Nonempty V] in
theorem expect_fiber [DecidableEq T] (γ : Ω → T) (G : Ω → ℝ) :
    𝔼 ω, G ω = 𝔼 ω, (∑ ω' ∈ fiber γ (γ ω), G ω') / (fiber γ (γ ω)).card := by
  rw [expect_eq, expect_eq]
  congr 1
  simp only [sum_div, fiber, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun ω' _ => ?_
  have : ((fiber γ (γ ω')).card : ℝ) ≠ 0 := by exact_mod_cast (fiber_nonempty γ ω').card_pos.ne'
  rw [sum_congr rfl (g := fun ω => if γ ω = γ ω' then G ω' / (fiber γ (γ ω')).card else 0) fun ω _ => by
    by_cases h : γ ω = γ ω'
    · simp [h, fiber]
    · simp [h, Ne.symm h], ← sum_filter, sum_const, nsmul_eq_mul]
  exact (mul_div_cancel₀ _ this).symm

omit [Nonempty V] [Fintype Ω] in
/-- For each value of ω, a guess from f(r) alone is right for at most min(|Z|, |V|) points of Z. -/
theorem guessing_fixed {S : Type*} [DecidableEq S] (Z : Finset S) (f : S → V) (ψ : V → S) :
    (((Z.filter fun r => ψ (f r) = r).card : ℝ)) / Z.card ≤ min 1 ((Fintype.card V : ℝ) / Z.card) := by
  refine le_min (div_le_one_of_le₀ (by exact_mod_cast card_filter_le _ _) (by positivity)) ?_
  gcongr
  exact card_le_card_of_injOn f (by simp) fun a ha b hb e => by
    simp only [coe_filter, Set.mem_setOf_eq] at ha hb
    rw [← ha.2, e, hb.2]

omit [Nonempty V] in
/-- **Lemma 6.** Let ω have law μ, and let r be uniform on Z ω given ω. -/
theorem guessing {S : Type*} [DecidableEq S] {μ : Ω → ℝ} (hμ : IsDist μ) (Z : Ω → Finset S) (f : S → V) (ψ : Ω → V → S) :
    ∑ ω, μ ω * ((((Z ω).filter fun r => ψ ω (f r) = r).card : ℝ) / (Z ω).card)
      ≤ ∑ ω, μ ω * min 1 ((Fintype.card V : ℝ) / (Z ω).card) :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (guessing_fixed _ f _) (hμ.nonneg ω)
end general

section cube
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The number W of positions at which r + r' leaves r undetermined. -/
def freeCount (ρ : (ι → Fin 2) × (ι → Fin 2)) : ℕ := (univ.filter fun c => ρ.1 c ≠ ρ.2 c).card

theorem card_cube (ρ : (ι → Fin 2) × (ι → Fin 2)) : (fiber addBits (addBits ρ)).card = 2 ^ freeCount ρ := by
  have : (fiber addBits (addBits ρ)).card = (Fintype.piFinset fun c => univ.filter
      fun p : Fin 2 × Fin 2 => (p.1 : ℕ) + p.2 = ρ.1 c + ρ.2 c).card :=
    card_equiv (Equiv.arrowProdEquivProdArrow _ _ _).symm fun s => by
      simp [fiber, funext_iff, addBits, Equiv.arrowProdEquivProdArrow]
  rw [this, Fintype.card_piFinset, freeCount, ← prod_const, prod_filter]
  refine prod_congr rfl fun c _ => ?_
  generalize ρ.1 c = a, ρ.2 c = b
  revert a b; decide

theorem cube_inj {ρ σ : (ι → Fin 2) × (ι → Fin 2)} (h : addBits ρ = addBits σ) (h1 : ρ.1 = σ.1) : ρ = σ :=
  Prod.ext h1 (funext fun c => by
    have := congrArg Fin.val (congrFun h c)
    simp only [addBits, h1] at this
    exact Fin.ext (by omega))

theorem expect_freeCount (F : ℕ → ℝ) :
    𝔼 ρ : (ι → Fin 2) × (ι → Fin 2), F (freeCount ρ) = binomialMean (Fintype.card ι) F := by
  have hb : Function.Bijective fun ρ : (ι → Fin 2) × (ι → Fin 2) => (ρ.1, univ.filter fun c => ρ.1 c ≠ ρ.2 c) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun ρ σ h => ?_, by simp⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine Prod.ext h1 (funext fun c => ?_)
    have := Finset.ext_iff.1 h2 c
    simp only [mem_filter, mem_univ, true_and, h1] at this
    revert this
    generalize σ.1 c = a, ρ.2 c = b, σ.2 c = d
    revert a b d; decide
  have := ((IsUnif.of_bijective hb).comp isUnif_snd) fun T => F T.card
  refine this.trans ?_
  rw [expect_eq, ← powerset_univ, sum_powerset_apply_card, sum_div, binomialMean]
  refine sum_congr rfl fun w _ => ?_
  simp; ring
theorem expect_split (G : (ι → Fin 2) × (ι → Fin 2) → ℝ) :
    𝔼 ρ, G ρ = ∑ w ∈ range (Fintype.card ι + 1), 𝔼 ρ, if freeCount ρ = w then G ρ else 0 := by
  rw [← expect_sum_comm]
  refine expect_congr rfl fun ρ _ => ?_
  have : freeCount ρ < Fintype.card ι + 1 := Nat.lt_succ_of_le (card_le_univ _)
  simp [this]
end cube

section main
variable {ι V K : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [Nonempty V] [Fintype K] [Nonempty K]
  {h : K → (ι → Fin 2) → V} {L : ℝ}

theorem half (s : ℝ) : ((2 : ℝ) ^ s / 2 ^ (s / 2) + 2 ^ (s / 2)) / 4 = 2 ^ (s / 2 - 1) := by
  rw [← Real.rpow_sub two_pos, show s - s / 2 = s / 2 by ring, Real.rpow_sub two_pos, Real.rpow_one]; ring

theorem expect_chi1 (hu : Universal h) (hL : (Fintype.card V : ℝ) = 2 ^ L) :
    𝔼 k, chi (law (unif _) (h k)) ≤ 2 ^ (L - Fintype.card ι) := by
  have := expect_chi (h := h) univ_nonempty fun r _ r' _ => hu r r'
  rw [show unifOn univ = unif (ι → Fin 2) from funext fun _ => by simp [unifOn, unif], hL] at this
  simpa [Real.rpow_sub] using this

/-- The law of f(r) given r + r'. -/
noncomputable def condLaw (f : (ι → Fin 2) → V) (ρ : (ι → Fin 2) × (ι → Fin 2)) : V → ℝ :=
  law (unifOn (fiber addBits (addBits ρ))) fun σ => f σ.1

theorem condLaw_isDist (f : (ι → Fin 2) → V) (ρ) : IsDist (condLaw f ρ) :=
  law_isDist (unifOn_isDist (fiber_nonempty _ _)) _

theorem eps2_eq (f : (ι → Fin 2) → V) : eps2 f = 𝔼 ρ, SD (condLaw f ρ) (unif V) := SD_joint addBits fun ρ => f ρ.1

theorem expect_chi2 (hu : Universal h) (hL : (Fintype.card V : ℝ) = 2 ^ L) (ρ) :
    𝔼 k, chi (condLaw (h k) ρ) ≤ 2 ^ (L - freeCount ρ) := by
  have := expect_chi (h := fun k (σ : _ × _) => h k σ.1) (fiber_nonempty addBits ρ) fun r m r' m' e =>
    hu _ _ fun e1 => e (cube_inj ((mem_filter.1 m).2.trans (mem_filter.1 m').2.symm) e1)
  rw [card_cube, hL] at this
  simpa [Real.rpow_sub, condLaw] using this

theorem expect_SD_le {p : K → V → ℝ} (hp : ∀ k, IsDist (p k)) {s : ℝ} (hs : 𝔼 k, chi (p k) ≤ 2 ^ s) :
    𝔼 k, SD (p k) (unif V) ≤ 2 ^ (s / 2 - 1) := by
  refine (expect_le_expect fun k _ => SD_le_chi (hp k) (u := 2 ^ (s / 2)) (by positivity)).trans ?_
  rw [← expect_div, expect_add_distrib, ← expect_div, Fintype.expect_const, ← half]
  gcongr

/-- **Lemma 3, ε₁ on average over keys.** -/
theorem eps1_mean (hu : Universal h) (hL : (Fintype.card V : ℝ) = 2 ^ L) :
    𝔼 k, eps1 (h k) ≤ 2 ^ ((L - Fintype.card ι) / 2 - 1) :=
  expect_SD_le (fun _ => law_isDist unif_isDist _) (expect_chi1 hu hL)

/-- **Lemma 3, ε₂ on average over keys.** -/
theorem eps2_mean (hu : Universal h) (hL : (Fintype.card V : ℝ) = 2 ^ L) :
    𝔼 k, eps2 (h k) ≤ E L (Fintype.card ι) 0 := by
  simp only [eps2_eq]
  rw [expect_comm, E, ← expect_freeCount]
  refine expect_le_expect fun ρ _ => le_min ?_ ?_
  · simpa using expect_le_expect (s := univ) fun k _ => SD_le_one (condLaw_isDist (h k) ρ) unif_isDist
  · simpa using expect_SD_le (fun k => condLaw_isDist (h k) ρ) (expect_chi2 hu hL ρ)

/-- ε₁ for all but a fraction 2^(-a) of keys. -/
theorem eps1_tail (hu : Universal h) (hL : (Fintype.card V : ℝ) = 2 ^ L) (a : ℝ) :
    prob (fun k => 2 ^ ((a + L - Fintype.card ι) / 2 - 1) < eps1 (h k)) ≤ 2 ^ (-a) := by
  have := markov (fun k => chi_nonneg (law_isDist unif_isDist (h k))) (by positivity)
    (t := 2 ^ a) (by positivity) (expect_chi1 hu hL)
  rw [one_div, ← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos, ← add_sub_assoc] at this
  refine (prob_mono fun k hk => ?_).trans this
  by_contra hc
  refine hk.not_ge ((SD_le_chi (law_isDist unif_isDist (h k)) (u := 2 ^ ((a + L - Fintype.card ι) / 2))
    (by positivity)).trans ?_)
  rw [← half]; gcongr; exact not_lt.1 hc

/-- ε₂ for all but a fraction 2^(-a) of keys. -/
theorem eps2_tail (hu : Universal h) (hL : (Fintype.card V : ℝ) = 2 ^ L) (a : ℝ) :
    prob (fun k => E L (Fintype.card ι) (a + Real.logb 2 (Fintype.card ι + 1)) < eps2 (h k)) ≤ 2 ^ (-a) := by
  set m := Fintype.card ι
  set a' := a + Real.logb 2 (m + 1)
  let pw (w : ℕ) : ℝ := 𝔼 ρ : (ι → Fin 2) × (ι → Fin 2), if freeCount ρ = w then 1 else 0
  let aw (w : ℕ) (k : K) : ℝ := 𝔼 ρ, if freeCount ρ = w then chi (condLaw (h k) ρ) else 0
  have scale : ∀ w (c : ℝ), 𝔼 ρ : (ι → Fin 2) × (ι → Fin 2), (if freeCount ρ = w then c else 0) = pw w * c :=
    fun w c => by rw [expect_mul]; simp
  have p0 : ∀ w, 0 ≤ pw w := fun w => expect_nonneg fun ρ _ => by split_ifs <;> norm_num
  have mk : ∀ w, prob (fun k => 2 ^ a' * (pw w * 2 ^ (L - w)) < aw w k) ≤ 1 / 2 ^ a' := fun w => by
    refine markov (fun k => expect_nonneg fun ρ _ => ?_) (by have := p0 w; positivity) (by positivity) ?_
    · split_ifs; exacts [chi_nonneg (condLaw_isDist _ _), le_rfl]
    · rw [expect_comm, ← scale]
      refine expect_le_expect fun ρ _ => ?_
      split_ifs with hw
      · exact hw ▸ expect_chi2 hu hL ρ
      · simp
  have tot : ∑ w ∈ range (m + 1), (1 : ℝ) / 2 ^ a' = 2 ^ (-a) := by
    rw [sum_const, card_range, Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) (by positivity),
      Real.rpow_neg two_pos.le, nsmul_eq_mul]
    push_cast; field_simp
  refine (prob_mono fun k hk => ?_).trans
    ((prob_exists_le (range (m + 1)) _).trans ((sum_le_sum fun w _ => mk w).trans tot.le))
  by_contra hc
  simp only [not_exists, not_and, not_lt] at hc
  refine hk.not_ge ?_
  rw [eps2_eq, E, ← expect_freeCount, expect_split, expect_split fun ρ => min _ _]
  refine sum_le_sum fun w hw => ?_
  rw [expect_congr rfl (g := fun ρ => if freeCount ρ = w then min 1 (2 ^ ((a' + L - w) / 2 - 1)) else 0)
    (f := fun ρ => if freeCount ρ = w then min _ _ else _) fun ρ _ => by split_ifs with e <;> simp [*], scale,
    mul_min_of_nonneg _ _ (p0 w)]
  refine le_min ?_ ?_
  · rw [← scale]
    exact expect_le_expect fun ρ _ => by split_ifs; exacts [SD_le_one (condLaw_isDist _ _) unif_isDist, le_rfl]
  · set u : ℝ := 2 ^ ((a' + L - w) / 2)
    calc _ ≤ 𝔼 ρ, ((if freeCount ρ = w then chi (condLaw (h k) ρ) else 0) / u
            + if freeCount ρ = w then u else 0) / 4 :=
          expect_le_expect fun ρ _ => by
            split_ifs; exacts [SD_le_chi (condLaw_isDist _ _) (by positivity), by simp]
      _ = (aw w k / u + pw w * u) / 4 := by rw [← expect_div, expect_add_distrib, ← expect_div, scale]
      _ ≤ (2 ^ a' * (pw w * 2 ^ (L - w)) / u + pw w * u) / 4 := by gcongr; exact hc w hw
      _ = _ := by
          have e : (2 : ℝ) ^ (a' + L - w) = 2 ^ a' * 2 ^ (L - w) := by rw [add_sub_assoc, Real.rpow_add two_pos]
          rw [← half, e]; ring

/-- **Lemma 3, for most keys.** -/
theorem eps_tail (hu : Universal h) (hL : (Fintype.card V : ℝ) = 2 ^ L) (a : ℝ) :
    prob (fun k => ¬ (eps1 (h k) ≤ 2 ^ ((a + L - Fintype.card ι) / 2 - 1) ∧
      eps2 (h k) ≤ E L (Fintype.card ι) (a + Real.logb 2 (Fintype.card ι + 1)))) ≤ 2 ^ (1 - a) := by
  simp only [not_and_or, not_le]
  refine (prob_or_le _ _).trans ((add_le_add (eps1_tail hu hL a) (eps2_tail hu hL a)).trans (le_of_eq ?_))
  rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one]; ring

omit [Nonempty V] in
/-- Lemma 6 for an outsider: a guess of r from f(r) is right with probability at most 2^(L-m). -/
theorem guess_outsider (hL : (Fintype.card V : ℝ) = 2 ^ L) (f : (ι → Fin 2) → V) (ψ : V → ι → Fin 2) :
    prob (fun r => ψ (f r) = r) ≤ 2 ^ (L - Fintype.card ι) := by
  have := (guessing_fixed univ f ψ).trans (min_le_right _ _)
  rw [hL] at this
  rw [prob, expect_eq, Real.rpow_sub two_pos, @sum_boole _ _ _ _ (fun _ => Classical.propDecidable _)]
  simp only [card_univ, Fintype.card_pi, Fintype.card_fin, prod_const, Nat.cast_pow, Nat.cast_ofNat,
    Real.rpow_natCast] at this ⊢
  convert this

omit [Nonempty V] in
/-- Lemma 6 for a closer: a guess of r from r + r' and f(r) is right with probability at most g. -/
theorem guess_closer (hL : (Fintype.card V : ℝ) = 2 ^ L) (f : (ι → Fin 2) → V) (ψ : (ι → Fin 3) → V → ι → Fin 2) :
    prob (fun ρ : (ι → Fin 2) × (ι → Fin 2) => ψ (addBits ρ) (f ρ.1) = ρ.1) ≤ g L (Fintype.card ι) := by
  rw [prob, expect_fiber addBits, g, ← expect_freeCount]
  refine expect_le_expect fun ρ _ => ?_
  set Z := fiber addBits (addBits ρ)
  have inj : Set.InjOn Prod.fst (Z : Set ((ι → Fin 2) × (ι → Fin 2))) := fun r m r' m' e => by
    simp only [Z, fiber, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at m m'
    exact cube_inj (m.trans m'.symm) e
  have := guessing_fixed (Z.image Prod.fst) f (ψ (addBits ρ))
  rw [filter_image, card_image_of_injOn inj, card_image_of_injOn (inj.mono (coe_subset.2 (filter_subset _ _))), hL] at this
  rw [Real.rpow_sub two_pos, Real.rpow_natCast, @sum_boole _ _ _ _ (fun _ => Classical.propDecidable _)]
  convert this using 3
  · congr 1; ext σ
    simp only [mem_filter, and_congr_right_iff]
    exact fun m => by rw [(mem_filter.1 m).2]
  · simp [Z, card_cube]

theorem mean_two_pow (m : ℕ) : binomialMean m (fun w => 2 ^ w) = (3 / 2) ^ m := by
  rw [div_pow, show (3 : ℝ) = 2 + 1 by norm_num, add_pow, sum_div]
  exact sum_congr rfl fun w _ => by ring

/-- A lower bound for every key: given r + r', the value f(r) takes at most 2^W values. So ε₂ is near 1 when m is short. -/
theorem eps2_ge (f : (ι → Fin 2) → V) : 1 - (3 / 2) ^ Fintype.card ι / Fintype.card V ≤ eps2 f := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  rw [eps2_eq, ← mean_two_pow, ← expect_freeCount, expect_div, ← Fintype.expect_const (ι := (ι → Fin 2) × (ι → Fin 2)) (1 : ℝ),
    ← expect_sub_distrib]
  refine expect_le_expect fun ρ _ => ?_
  set Z := fiber addBits (addBits ρ)
  set S := Z.image fun σ => f σ.1
  refine le_trans ?_ (advantage_le_SD (condLaw_isDist f ρ) unif_isDist (fun v => if v ∈ S then 1 else 0)
    (fun v => by split_ifs <;> norm_num) fun v => by split_ifs <;> norm_num)
  have h1 : ∑ v, condLaw f ρ v * (if v ∈ S then 1 else 0) = 1 := by
    rw [condLaw, sum_law_mul]
    refine (sum_congr rfl fun σ _ => ?_).trans (unifOn_isDist (fiber_nonempty addBits ρ)).sum_one
    by_cases m : σ ∈ Z
    · rw [if_pos (mem_image_of_mem _ m), mul_one]
    · simp [unifOn, Z] at m ⊢; simp [m]
  have h2 : (S.card : ℝ) ≤ 2 ^ freeCount ρ := by exact_mod_cast card_image_le.trans (card_cube ρ).le
  rw [h1]
  simp only [unif, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one_div]
  gcongr
end main

section ring
variable {q κ n : ℕ} [Fact q.Prime]

/-- The number of bits of a commitment, L = ℓ log₂ q. -/
noncomputable def bitsL (q κ : ℕ) : ℝ := (64 * κ + 4 : ℕ) * Real.logb 2 q

theorem card_out_eq : (Fintype.card (Out (Top q κ) q) : ℝ) = 2 ^ bitsL q κ := by
  have : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  rw [card_out, bitsL, mul_comm ((_ : ℕ) : ℝ), Real.rpow_mul two_pos.le,
    Real.rpow_logb two_pos (by norm_num) this, Real.rpow_natCast]

/-- The map r ↦ Kr on bit vectors. -/
noncomputable def hash (Kh : Key q κ n) (r : Pos n → Fin 2) : Out (Top q κ) q := keyMap Kh (bits r)

theorem hash_universal (hq : q % 8 = 5) : Universal (hash : Key q κ n → _) := fun r r' h => by
  rw [card_out]; exact (universal hq h).le

/-- **Lemma 3 for the commitment's map**, with m = 64 n. -/
theorem leftover (hq : q % 8 = 5) (a : ℝ) :
    𝔼 Kh : Key q κ n, eps1 (hash Kh) ≤ 2 ^ ((bitsL q κ - (64 * n : ℕ)) / 2 - 1) ∧
    𝔼 Kh : Key q κ n, eps2 (hash Kh) ≤ E (bitsL q κ) (64 * n) 0 ∧
    prob (fun Kh : Key q κ n => ¬ (eps1 (hash Kh) ≤ 2 ^ ((a + bitsL q κ - (64 * n : ℕ)) / 2 - 1) ∧
      eps2 (hash Kh) ≤ E (bitsL q κ) (64 * n) (a + Real.logb 2 ((64 * n : ℕ) + 1)))) ≤ 2 ^ (1 - a) := by
  have hm : Fintype.card (Pos n) = 64 * n := by simp [mul_comm]
  rw [← hm]
  exact ⟨eps1_mean (hash_universal hq) card_out_eq, eps2_mean (hash_universal hq) card_out_eq,
    eps_tail (hash_universal hq) card_out_eq a⟩
end ring

#print axioms eps1_mean
#print axioms eps2_mean
#print axioms eps_tail
#print axioms leftover
#print axioms eps2_ge
#print axioms guessing
#print axioms guess_outsider
#print axioms guess_closer
end LatticeCommitment
