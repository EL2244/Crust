import MoulinTracked.Proof.Lines35.LibNamesExp

open MeasureTheory Matrix Finset
open scoped BigOperators Classical NNReal

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs35.Names

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] {XS : ℕ}

lemma sum_pi_eq {κ : Type} [DecidableEq κ] (s : Finset κ) (f : κ → ℕ → ℝ) (K : ℕ) :
    ∑ m ∈ piAntidiag s K, ∏ a ∈ s, f a (m a) = PowerSeries.coeff K (∏ a ∈ s, PowerSeries.mk (f a)) := by
  rw [PowerSeries.coeff_prod, finsuppAntidiag, sum_map]
  simp only [PowerSeries.coeff_mk]
  exact (sum_attach (piAntidiag s K) fun m => ∏ a ∈ s, f a (m a)).symm

lemma aRK_eq (d : ℕ → ℝ) (r K : ℕ) : aRK d r K = PowerSeries.coeff K (PowerSeries.mk (fun k => d k ^ 2) ^ r) := by
  rw [aRK, sum_pi_eq univ (fun _ k => d k ^ 2) K, prod_const, card_univ, Fintype.card_fin]

lemma aRK_nonneg (d : ℕ → ℝ) (r K : ℕ) : 0 ≤ aRK d r K := sum_nonneg fun _ _ => prod_nonneg fun _ _ => sq_nonneg _

lemma wS_nonneg (G : PLines ι Pt XS) (ρ : ℝ) (S : Sub ι XS) (K : ℕ) : 0 ≤ wS G ρ S K :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => sq_nonneg _

noncomputable def cv (G : PLines ι Pt XS) (ρ : ℝ) (S : Sub ι XS) (dm : ℕ → ℝ) (r K : ℕ) : ℝ :=
  ∑ K1 ∈ range (K + 1), wS G ρ S K1 * aRK dm r (K - K1)

lemma cv_nonneg (G : PLines ι Pt XS) (ρ : ℝ) (S : Sub ι XS) (dm : ℕ → ℝ) (r K : ℕ) : 0 ≤ cv G ρ S dm r K :=
  sum_nonneg fun _ _ => mul_nonneg (wS_nonneg _ _ _ _) (aRK_nonneg _ _ _)

noncomputable def cR (G : PLines ι Pt XS) (ρ : ℝ) (S : Sub ι XS) (R : Finset ι) (m : ι → ℕ) : ℝ :=
  if (univ \ lns S).filter (fun a => m a ≠ 0) = R then ∏ a, lc G ρ a (S a) (m a) else 0

lemma S_empty {S : Sub ι XS} {a : ι} (h : a ∉ lns S) : S a = ∅ := by simpa [lns] using h

lemma chaos_split (G : PLines ι Pt XS) (ρ : ℝ) (S : Sub ι XS) (K : ℕ) :
    (chaos univ K fun m => ∏ a, lc G ρ a (S a) (m a)) =
      fun x => ∑ R ∈ (univ \ lns S).powerset, 1 * chaos (lns S ∪ R) K (cR G ρ S R) x := by
  funext x
  have e : ∀ R ∈ (univ \ lns S).powerset, 1 * chaos (lns S ∪ R) K (cR G ρ S R) x =
      ∑ m ∈ piAntidiag univ K, cR G ρ S R m * Hm m x := by
    intro R _
    rw [one_mul, chaos]
    refine sum_subset (fun m hm => ?_) fun m hm hm' => ?_
    · obtain ⟨h1, h2⟩ := mem_piAntidiag.1 hm
      exact mem_piAntidiag.2 ⟨by rw [← h1]; exact (sum_subset (subset_univ _) fun a _ ha => by_contra fun h => ha (h2 a h)).symm,
        fun a _ => mem_univ a⟩
    · rw [cR, if_neg, zero_mul]
      intro hR
      have h2 : ∀ a, m a ≠ 0 → a ∈ lns S ∪ R := fun a ha => by
        by_cases h : a ∈ lns S
        · exact mem_union_left _ h
        · exact mem_union_right _ (hR ▸ mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ a, h⟩, ha⟩)
      exact hm' (mem_piAntidiag.2 ⟨by
        rw [← (mem_piAntidiag.1 hm).1]; exact sum_subset (subset_univ _) fun a _ ha => by_contra fun h => ha (h2 a h), h2⟩)
  rw [sum_congr rfl e, sum_comm, chaos]
  refine sum_congr rfl fun m _ => ?_
  rw [← sum_mul]
  congr 1
  simp only [cR]
  rw [sum_ite_eq, if_pos (mem_powerset.2 (filter_subset _ _))]

lemma nsq_cR (G : PLines ι Pt XS) (ρ : ℝ) (S : Sub ι XS) {K : ℕ} {dm : ℕ → ℝ} (hd : LineLe G ρ K dm) {R : Finset ι}
    (hR : R ∈ (univ \ lns S).powerset) : nsq (lns S ∪ R) K (cR G ρ S R) ≤ cv G ρ S dm R.card K := by
  have hdis : Disjoint (lns S) R := disjoint_left.2 fun a ha ha' => (mem_sdiff.1 (mem_powerset.1 hR ha')).2 ha
  let f : ι → ℕ → ℝ := fun a k => if a ∈ lns S then lc G ρ a (S a) k ^ 2 else dm k ^ 2
  have h1 : nsq (lns S ∪ R) K (cR G ρ S R) ≤ ∑ m ∈ piAntidiag (lns S ∪ R) K, ∏ a ∈ lns S ∪ R, f a (m a) := by
    refine sum_le_sum fun m hm => ?_
    have f0 : 0 ≤ ∏ a ∈ lns S ∪ R, f a (m a) := prod_nonneg fun a _ => by simp only [f]; split_ifs <;> positivity
    rw [cR]
    split_ifs with h
    · obtain ⟨m1, m2⟩ := mem_piAntidiag.1 hm
      rw [← prod_pow, ← prod_subset (subset_univ (lns S ∪ R)) fun a _ ha => ?_]
      · refine prod_le_prod₀ (fun a _ => sq_nonneg _) fun a ha => ?_
        simp only [f]
        split_ifs with h'
        · exact le_rfl
        · have haR : a ∈ R := (mem_union.1 ha).resolve_left h'
          have h0 : m a ≠ 0 := by rw [← h] at haR; exact (mem_filter.1 haR).2
          have hK : m a ≤ K := m1 ▸ single_le_sum (f := m) (fun _ _ => Nat.zero_le _) ha
          rw [S_empty h', ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hd.le a _ (Nat.one_le_iff_ne_zero.2 h0) hK) 2
      · have h0 : m a = 0 := by_contra fun h0 => ha (m2 a h0)
        rw [h0, S_empty fun h' => ha (mem_union_left _ h'), lc_zero]; simp
    · simpa using f0
  refine h1.trans (le_of_eq ?_)
  rw [sum_pi_eq, prod_union hdis, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (∏ a ∈ lns S, PowerSeries.mk (f a)) *
      PowerSeries.coeff j (∏ a ∈ R, PowerSeries.mk (f a)))]
  refine sum_congr rfl fun K1 _ => ?_
  congr 1
  · rw [wS, sum_pi_eq (lns S) (fun a k => lc G ρ a (S a) k ^ 2)]
    congr 1
    exact prod_congr rfl fun a ha => by simp only [f, if_pos ha]
  · rw [aRK_eq, ← prod_const]
    congr 1
    exact prod_congr rfl fun a ha => by simp only [f, if_neg (disjoint_right.1 hdis ha)]

def OneLe (U : Matrix ι ι ℝ) (p K : ℕ) (B : ℕ → ℝ) : Prop :=
  ∀ (R : Finset ι) (a : (ι → ℕ) → ℝ), R.Nonempty → nrm (γ ι) p (Pi (rot U (chaos R K a))) ^ 2 ≤ nsq R K a * B R.card

lemma mem_chaos {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (R : Finset ι) (K : ℕ) (a : (ι → ℕ) → ℝ) (r : ℝ≥0) :
    MemLp (Pi (rot U (chaos R K a))) r (γ ι) := by
  rw [← (wickS0 ι).cp R K a, (wickS0 ι).pi_rot U _ hU]; exact (wickS0 ι).memLp _ _

noncomputable def GP (G : PLines ι Pt XS) (U : Matrix ι ι ℝ) (ρ : ℝ) (S : Sub ι XS) (K : ℕ) (F : Finset (Finset ι))
    (y : ι → ℝ) : ℝ := ∑ R ∈ F, Pi (rot U (chaos (lns S ∪ R) K (cR G ρ S R))) y

lemma GS_eq (G : PLines ι Pt XS) (U : Matrix ι ι ℝ) (ρ : ℝ) (S : Sub ι XS) (K : ℕ) :
    GS G U ρ S K = GP G U ρ S K (univ \ lns S).powerset := by
  funext y
  rw [GS, chaos_split, pi_rot_sum, GP]
  simp only [one_mul]

lemma cv_big (G : PLines ι Pt XS) (ρ : ℝ) (S : Sub ι XS) {dm : ℕ → ℝ} (h0 : dm 0 = 0) {r K : ℕ} (h : K < r) :
    cv G ρ S dm r K = 0 := by
  refine sum_eq_zero fun K1 _ => ?_
  rw [aRK, sum_eq_zero, mul_zero]
  intro m hm
  obtain ⟨i, hi⟩ : ∃ i, m i = 0 := by
    by_contra hc
    have h1 : ∑ _i : Fin r, 1 ≤ ∑ i, m i := sum_le_sum fun i _ => Nat.one_le_iff_ne_zero.2 fun h => hc ⟨i, h⟩
    have h2 : ∑ i, m i = K - K1 := (mem_piAntidiag.1 hm).1
    rw [h2] at h1; simp at h1; omega
  exact prod_eq_zero (mem_univ i) (by rw [hi, h0]; simp)

theorem GP_le (G : PLines ι Pt XS) {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (ρ : ℝ) (S : Sub ι XS) {p K r0 : ℕ} (hp : 1 ≤ p)
    {dm B : ℕ → ℝ} (hd : LineLe G ρ K dm) (hB : OneLe U p K B) (hB0 : ∀ r, 0 ≤ B r)
    (hne : (lns S).Nonempty ∨ 1 ≤ r0) :
    nrm (γ ι) p (GP G U ρ S K ((univ \ lns S).powerset.filter fun R => r0 ≤ R.card)) ≤
      ∑ r ∈ Icc r0 K, ((Fintype.card ι).choose r : ℝ) * √(cv G ρ S dm r K * B ((lns S).card + r)) := by
  refine (L4P.nrm_sum_le _ p hp _ _ fun R _ => mem_chaos hU _ K _ _).trans ?_
  set g : ℕ → ℝ := fun r => √(cv G ρ S dm r K * B ((lns S).card + r)) with hg
  have h1 : ∀ R ∈ (univ \ lns S).powerset.filter (fun R => r0 ≤ R.card),
      nrm (γ ι) p (Pi (rot U (chaos (lns S ∪ R) K (cR G ρ S R)))) ≤ g R.card := by
    intro R hR
    obtain ⟨hR, hr⟩ := mem_filter.1 hR
    have hdis : Disjoint (lns S) R := disjoint_left.2 fun a ha ha' => (mem_sdiff.1 (mem_powerset.1 hR ha')).2 ha
    have hn : (lns S ∪ R).Nonempty := hne.elim (fun h => h.mono subset_union_left)
      fun h => (card_pos.1 (by omega)).mono subset_union_right
    have := hB _ (cR G ρ S R) hn
    rw [card_union_of_disjoint hdis] at this
    exact Real.le_sqrt_of_sq_le (this.trans (mul_le_mul_of_nonneg_right (nsq_cR G ρ S hd hR) (hB0 _)))
  refine (sum_le_sum h1).trans ?_
  have h2 : ∑ R ∈ (univ \ lns S).powerset.filter (fun R => r0 ≤ R.card), g R.card ≤
      ∑ R ∈ (univ : Finset (Finset ι)).filter (fun R => R.card ∈ Icc r0 K), g R.card := by
    rw [← sum_filter_add_sum_filter_not _ (fun R : Finset ι => R.card ≤ K),
      sum_eq_zero (s := filter (fun R : Finset ι => ¬ R.card ≤ K) _) fun R hR => by
        simp only [hg, cv_big G ρ S hd.zero (not_le.1 (mem_filter.1 hR).2), zero_mul, Real.sqrt_zero], add_zero]
    refine sum_le_sum_of_subset_of_nonneg (fun R hR => ?_) fun _ _ _ => Real.sqrt_nonneg _
    simp only [mem_filter, mem_Icc, mem_univ, true_and] at hR ⊢
    exact ⟨hR.1.2, hR.2⟩
  refine h2.trans (le_of_eq ?_)
  rw [← sum_fiberwise_of_maps_to (t := Icc r0 K) (g := card) fun R hR => (mem_filter.1 hR).2]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_congr rfl (g := fun _ => g r) fun R hR => by rw [(mem_filter.1 hR).2], sum_const, nsmul_eq_mul]
  congr 2
  rw [← card_univ, ← card_powersetCard]
  congr 1
  ext R
  simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hr, h⟩⟩

end MoulinTracked.Proof.Signs35.Names
