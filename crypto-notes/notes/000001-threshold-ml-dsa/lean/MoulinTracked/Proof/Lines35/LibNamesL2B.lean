import MoulinTracked.Proof.Lines35.LibNamesL2A

open MeasureTheory Matrix Finset
open scoped BigOperators Classical NNReal

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs35.Names

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] {XS : ℕ}

lemma chi_orth (T T' : Finset (Fin XS)) :
    ∑ σ : Fin XS → Bool, chiT σ T * chiT σ T' = if T = T' then (Fintype.card (Fin XS → Bool) : ℝ) else 0 := by
  split_ifs with h
  · subst h
    rw [sum_congr rfl (g := fun _ => (1 : ℝ)) fun σ _ => by
      rw [chiT, ← prod_mul_distrib]; exact prod_eq_one fun x _ => by unfold sgn; split <;> norm_num]
    simp
  · obtain ⟨x, hx⟩ : ∃ x, ¬ (x ∈ T ↔ x ∈ T') := not_forall.1 fun h' => h (Finset.ext h')
    let e : (Fin XS → Bool) ≃ (Fin XS → Bool) := ⟨fun σ => Function.update σ x (!σ x),
      fun σ => Function.update σ x (!σ x), fun σ => by simp, fun σ => by simp⟩
    have k : ∀ (σ : Fin XS → Bool) (T : Finset (Fin XS)), chiT (e σ) T = (if x ∈ T then -1 else 1) * chiT σ T := by
      intro σ T
      have o : ∀ z, z ≠ x → sgn (e σ) z = sgn σ z := fun z hz => by simp [e, sgn, Function.update_of_ne hz]
      unfold chiT
      split_ifs with hT
      · rw [← mul_prod_erase T _ hT, ← mul_prod_erase T _ hT, prod_congr rfl fun z hz => o z (ne_of_mem_erase hz),
          show sgn (e σ) x = -sgn σ x by simp only [e, sgn, Equiv.coe_fn_mk, Function.update_self, ite_not]]
        ring
      · rw [one_mul]; exact prod_congr rfl fun z hz => o z fun h => hT (h ▸ hz)
    refine sum_zero_of_flip e _ fun σ => ?_
    rw [k, k]
    by_cases h1 : x ∈ T <;> by_cases h2 : x ∈ T' <;> simp_all

lemma chiS_orth (S S' : Sub ι XS) :
    ∑ A : ι → Fin XS → Bool, (1 / (Fintype.card (ι → Fin XS → Bool) : ℝ)) * (chiS A S * chiS A S') =
      if S = S' then 1 else 0 := by
  simp only [chiS, ← prod_mul_distrib]
  rw [← mul_sum, ← Fintype.piFinset_univ,
    ← prod_univ_sum (fun _ => univ) (fun a (σ : Fin XS → Bool) => chiT σ (S a) * chiT σ (S' a))]
  simp only [chi_orth]
  split_ifs with h
  · subst h
    simp only [if_true, prod_const, card_univ]
    rw [Fintype.card_fun (α := ι)]; push_cast
    have : (Fintype.card (Fin XS → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  · obtain ⟨a, ha⟩ := Function.ne_iff.1 h
    rw [prod_eq_zero (mem_univ a) (if_neg ha), mul_zero]

lemma avg_sq (F : Finset (Sub ι XS)) (g : Sub ι XS → ℝ) :
    ∑ A : ι → Fin XS → Bool, (1 / (Fintype.card (ι → Fin XS → Bool) : ℝ)) * (∑ S ∈ F, chiS A S * g S) ^ 2 =
      ∑ S ∈ F, g S ^ 2 := by
  have e : ∀ A : ι → Fin XS → Bool, (1 / (Fintype.card (ι → Fin XS → Bool) : ℝ)) * (∑ S ∈ F, chiS A S * g S) ^ 2 =
      ∑ S ∈ F, ∑ S' ∈ F, (1 / (Fintype.card (ι → Fin XS → Bool) : ℝ)) * (chiS A S * chiS A S') * (g S * g S') := by
    intro A
    rw [pow_two, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun S _ => by rw [mul_sum]; exact sum_congr rfl fun S' _ => by ring
  simp only [e]
  rw [sum_comm]
  refine sum_congr rfl fun S hS => ?_
  rw [sum_comm]
  simp only [← sum_mul, chiS_orth, ite_mul, one_mul, zero_mul, sum_ite_eq, if_pos hS, pow_two]

lemma mem_GS (G : PLines ι Pt XS) {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (ρ : ℝ) (S : Sub ι XS) (K : ℕ) (r : ℝ≥0) :
    MemLp (GS G U ρ S K) r (γ ι) := mem_chaos hU _ _ _ _

noncomputable def EvN (G : PLines ι Pt XS) : Finset (Sub ι XS) := (univ.filter (EvenS G)).erase fun _ => ∅

lemma gamma_eq (G : PLines ι Pt XS) {U : Matrix ι ι ℝ} {ρ : ℝ} (hU : Uᵀ * U = 1) (hρ : ρ ≠ 0)
    (A : ι → Fin XS → Bool) (K : ℕ) (y : ι → ℝ) :
    wick (projK (G.src U ρ A) ρ K - projK (G.srcInd U ρ) ρ K) y = ∑ S ∈ EvN G, chiS A S * GS G U ρ S K y := by
  have h0 : (fun _ => ∅ : Sub ι XS) ∈ univ.filter (EvenS G) := mem_filter.2 ⟨mem_univ _, fun p => by simp [inc]⟩
  rw [(wickS0 ι).sub, expand G U ρ hU hρ, zero_term G hU hρ, ← add_sum_erase _ _ h0, EvN]
  simp [chiS, chiT]

lemma gamma_sq (G : PLines ι Pt XS) {U : Matrix ι ι ℝ} {ρ : ℝ} (hU : Uᵀ * U = 1) (hρ : ρ ≠ 0) (K : ℕ) :
    ∑ A, (G.psrc U ρ).u A * ∫ y, wick (projK ((G.psrc U ρ).S A) ρ K - projK (G.srcInd U ρ) ρ K) y ^ 2 ∂(γ ι) =
      ∑ S ∈ EvN G, ∫ y, GS G U ρ S K y ^ 2 ∂(γ ι) := by
  have i1 : ∀ q : MP ι, Integrable (fun y => wick q y ^ 2) (γ ι) := fun q =>
    (by exact_mod_cast (wickS0 ι).memLp q 2 : MemLp (wick q) 2 (γ ι)).integrable_sq
  have i2 : ∀ S, Integrable (fun y => GS G U ρ S K y ^ 2) (γ ι) := fun S =>
    (by exact_mod_cast mem_GS G hU ρ S K 2 : MemLp (GS G U ρ S K) 2 (γ ι)).integrable_sq
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun A _ => (i1 _).const_mul _, ← integral_finsetSum _ fun S _ => i2 S]
  congr 1
  funext y
  rw [← avg_sq]
  exact sum_congr rfl fun A _ => by rw [show (G.psrc U ρ).S A = G.src U ρ A from rfl, gamma_eq G hU hρ]; rfl

lemma nrm2_sq (g : (ι → ℝ) → ℝ) : nrm (γ ι) (2 : ℕ) g ^ 2 = ∫ y, g y ^ 2 ∂(γ ι) := nrm_pow_nat even_two two_ne_zero g

lemma oneLe_two {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) {K : ℕ} {b : ℕ → ℝ} (hb : BetaLe U K b) : OneLe U 2 K b :=
  fun R a hR => by
    rw [nrm2_sq]
    exact ((l2S0 ι).one U R K a hU).trans
      (mul_le_mul_of_nonneg_left (hb.le R hR) (sum_nonneg fun _ _ => sq_nonneg _))

lemma card_inc (S : Sub ι XS) : (inc S).card = ∑ a ∈ lns S, (S a).card := by
  have := prod_inc S fun _ _ => (2 : ℝ)
  simp only [prod_const] at this
  rw [prod_pow_eq_pow_sum] at this
  have e : ∑ a, (S a).card = (inc S).card := pow_right_injective₀ (by norm_num) (by norm_num) this
  rw [← e]
  exact (sum_subset (subset_univ _) fun a _ ha => by rw [S_empty ha, card_empty]).symm

lemma wS_ne (G : PLines ι Pt XS) (ρ : ℝ) {S : Sub ι XS} {K : ℕ} (h : wS G ρ S K ≠ 0) :
    2 * (lns S).card ≤ (inc S).card ∧ (lns S).card ≤ K := by
  obtain ⟨m, hm, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  have h2 : ∀ a ∈ lns S, lc G ρ a (S a) (m a) ≠ 0 := fun a ha h0 => h1 (prod_eq_zero ha (by rw [h0]; simp))
  have hne : ∀ a ∈ lns S, (S a).Nonempty := fun a ha => (mem_filter.1 ha).2
  constructor
  · rw [card_inc, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun a ha => ?_
    have e : Even (S a).card := Nat.not_odd_iff_even.1 fun ho => h2 a ha (lc_odd G ρ a ho _)
    have := card_pos.2 (hne a ha)
    obtain ⟨j, hj⟩ := e
    omega
  · rw [← (mem_piAntidiag.1 hm).1, card_eq_sum_ones]
    refine sum_le_sum fun a ha => Nat.one_le_iff_ne_zero.2 fun h0 => h2 a ha ?_
    rw [h0, lc_zero, if_neg (hne a ha).ne_empty]

lemma even_inc (G : PLines ι Pt XS) {S : Sub ι XS} (h : EvenS G S) : Even (inc S).card := by
  rw [card_eq_sum_card_fiberwise (f := fun e : ι × Fin XS => G.pt e.1 e.2) (t := univ) fun _ _ => mem_univ _]
  exact even_sum _ fun p _ => h p

lemma cs_mu (s : Finset ℕ) (x μ : ℕ → ℝ) (hμ : ∀ r, 0 < μ r) (h1 : ∑ r ∈ s, μ r ≤ 1) :
    (∑ r ∈ s, x r) ^ 2 ≤ ∑ r ∈ s, x r ^ 2 / μ r := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun r => √(μ r)) (fun r => x r / √(μ r))
  have e1 : ∀ r, √(μ r) * (x r / √(μ r)) = x r := fun r => by
    have := Real.sqrt_pos.2 (hμ r); field_simp
  simp only [e1, div_pow, Real.sq_sqrt (hμ _).le] at h
  exact h.trans (mul_le_of_le_one_left (sum_nonneg fun r _ => div_nonneg (sq_nonneg _) (hμ r).le) h1)

theorem GS_sq_le (G : PLines ι Pt XS) {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (ρ : ℝ) {S : Sub ι XS} {p K L : ℕ}
    (hp : 1 ≤ p) {dm B μ : ℕ → ℝ} (hd : LineLe G ρ K dm) (hB : OneLe U p K B) (hB0 : ∀ r, 0 ≤ B r) (hBm : Monotone B)
    (hμ : ∀ r, 0 < μ r) (h1 : ∑ r ∈ range (K + 1), μ r ≤ 1) (hS : (lns S).Nonempty) (hL : (inc S).card = 2 * L) :
    nrm (γ ι) p (GS G U ρ S K) ^ 2 ≤ ∑ r ∈ range (K + 1), ∑ K1 ∈ range (K + 1),
      ((Fintype.card ι).choose r : ℝ) ^ 2 / μ r * B (min L K1 + r) * wS G ρ S K1 * aRK dm r (K - K1) := by
  have h := GP_le G hU ρ S (r0 := 0) hp hd hB hB0 (Or.inl hS)
  rw [filter_true_of_mem fun _ _ => Nat.zero_le _, ← GS_eq, ← Nat.range_succ_eq_Icc_zero] at h
  refine (pow_le_pow_left₀ (nrm_nonneg _ _) h 2).trans ((cs_mu _ _ μ hμ h1).trans (sum_le_sum fun r _ => ?_))
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (cv_nonneg _ _ _ _ _ _) (hB0 _)), cv, sum_mul, mul_sum, sum_div]
  refine sum_le_sum fun K1 _ => ?_
  by_cases h0 : wS G ρ S K1 = 0
  · simp [h0]
  · obtain ⟨k1, k2⟩ := wS_ne G ρ h0
    have hb : B ((lns S).card + r) ≤ B (min L K1 + r) := hBm (by omega)
    have := mul_nonneg (div_nonneg (sq_nonneg ((Fintype.card ι).choose r : ℝ)) (hμ r).le)
      (mul_nonneg (wS_nonneg G ρ S K1) (aRK_nonneg dm r (K - K1)))
    calc _ = ((Fintype.card ι).choose r : ℝ) ^ 2 / μ r * (wS G ρ S K1 * aRK dm r (K - K1)) * B ((lns S).card + r) := by ring
      _ ≤ ((Fintype.card ι).choose r : ℝ) ^ 2 / μ r * (wS G ρ S K1 * aRK dm r (K - K1)) * B (min L K1 + r) :=
        mul_le_mul_of_nonneg_left hb this
      _ = _ := by ring

end MoulinTracked.Proof.Signs35.Names
