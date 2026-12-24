import MoulinTracked.Proof.Lines35.ZeroTailGen

open MeasureTheory Matrix Finset
open scoped Classical Nat

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Lines35.High

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names

lemma prod_partial {κ : Type} (f : κ → ℕ → ℝ) (h0 : ∀ a k, 0 ≤ f a k) {X : κ → ℝ}
    (hX : ∀ a n, ∑ k ∈ range n, f a k ≤ X a) (R : Finset κ) :
    (∀ K, 0 ≤ PowerSeries.coeff K (∏ a ∈ R, PowerSeries.mk (f a))) ∧
      ∀ n, ∑ K ∈ range n, PowerSeries.coeff K (∏ a ∈ R, PowerSeries.mk (f a)) ≤ ∏ a ∈ R, X a := by
  have X0 : ∀ a, 0 ≤ X a := fun a => by simpa using hX a 0
  induction R using Finset.induction_on with
  | empty =>
    simp only [prod_empty, PowerSeries.coeff_one]
    exact ⟨fun K => by split_ifs <;> norm_num, fun n => by rw [sum_ite_eq']; split_ifs <;> norm_num⟩
  | insert a R ha ih =>
    obtain ⟨i0, i1⟩ := ih
    simp only [prod_insert ha, PowerSeries.coeff_mul, PowerSeries.coeff_mk]
    refine ⟨fun K => sum_nonneg fun p _ => mul_nonneg (h0 _ _) (i0 _), fun n => ?_⟩
    simp only [Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => f a i * PowerSeries.coeff j (∏ a ∈ R, PowerSeries.mk (f a)))]
    rw [sum_range_diag_flip n fun i j => f a i * PowerSeries.coeff j (∏ a ∈ R, PowerSeries.mk (f a))]
    calc _ ≤ ∑ i ∈ range n, f a i * ∏ a ∈ R, X a := sum_le_sum fun i _ => by
          rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (i1 _) (h0 _ _)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hX a n) (prod_nonneg fun a _ => X0 a)

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] {XS : ℕ}
variable (G : PLines ι Pt XS) (ρ : ℝ) (S : Names.Sub ι XS)

noncomputable def sz (R : Finset ι) (K : ℕ) : ℝ := nsq (lns S ∪ R) K (cR G ρ S R)

lemma sz_nn (R : Finset ι) (K : ℕ) : 0 ≤ sz G ρ S R K := sum_nonneg fun _ _ => sq_nonneg _

noncomputable def sq1 (a : ι) (k : ℕ) : ℝ := if a ∈ lns S then lc G ρ a (S a) k ^ 2 else Gen.dl G ρ a k ^ 2

lemma cR_sq {R : Finset ι} {K : ℕ} {m : ι → ℕ} (hm : m ∈ piAntidiag (lns S ∪ R) K) :
    cR G ρ S R m ^ 2 ≤ ∏ a ∈ lns S ∪ R, sq1 G ρ S a (m a) := by
  have f0 : 0 ≤ ∏ a ∈ lns S ∪ R, sq1 G ρ S a (m a) := prod_nonneg fun a _ => by unfold sq1; split_ifs <;> positivity
  rw [cR]
  split_ifs with h
  · rw [← prod_pow, ← prod_subset (subset_univ (lns S ∪ R)) fun a _ ha => ?_]
    · refine le_of_eq (prod_congr rfl fun a ha => ?_)
      unfold sq1
      split_ifs with h'
      · rfl
      · have haR : a ∈ R := (mem_union.1 ha).resolve_left h'
        rw [← h] at haR
        rw [S_empty h', Gen.dl, if_neg (mem_filter.1 haR).2]
    · rw [show m a = 0 from by_contra fun h0 => ha ((mem_piAntidiag.1 hm).2 a h0),
        S_empty fun h' => ha (mem_union_left _ h'), lc_zero]; simp
  · simpa using f0

lemma sz_gen {x ν : ℝ} (hx : 0 ≤ x) {n : ι → Finset (Fin XS) → ℝ}
    (hn : ∀ l T N, ∑ k ∈ range N, x ^ k * lc G ρ l T k ^ 2 ≤ n l T)
    (hν : ∀ l N, ∑ k ∈ range N, x ^ k * Gen.dl G ρ l k ^ 2 ≤ ν) {R : Finset ι} (hR : R ∈ (univ \ lns S).powerset)
    (Ks : Finset ℕ) : ∑ K ∈ Ks, x ^ K * sz G ρ S R K ≤ (∏ l ∈ lns S, n l (S l)) * ν ^ R.card := by
  have hdis : Disjoint (lns S) R := disjoint_left.2 fun a ha ha' => (mem_sdiff.1 (mem_powerset.1 hR ha')).2 ha
  have f0 : ∀ a k, 0 ≤ x ^ k * sq1 G ρ S a k := fun a k => by unfold sq1; split_ifs <;> positivity
  have hp := prod_partial (fun a k => x ^ k * sq1 G ρ S a k) f0
    (X := fun a => if a ∈ lns S then n a (S a) else ν) (fun a N => by
      unfold sq1; split_ifs; exacts [hn a _ N, hν a N]) (lns S ∪ R)
  calc _ ≤ ∑ K ∈ Ks, PowerSeries.coeff K (∏ a ∈ lns S ∪ R, PowerSeries.mk fun k => x ^ k * sq1 G ρ S a k) :=
        sum_le_sum fun K _ => by
          rw [← sum_pi_eq, sz, nsq, mul_sum]
          refine sum_le_sum fun m hm => ?_
          rw [prod_mul_distrib, prod_pow_eq_pow_sum, (mem_piAntidiag.1 hm).1]
          exact mul_le_mul_of_nonneg_left (cR_sq G ρ S hm) (by positivity)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (t := range (Ks.sup id + 1))
        (fun K hK => mem_range.2 (Nat.lt_succ_of_le (le_sup (f := id) hK))) fun K _ _ => hp.1 K
    _ ≤ _ := hp.2 _
    _ = _ := by
        rw [prod_union hdis, prod_congr rfl fun a ha => if_pos ha,
          prod_congr rfl (g := fun _ => ν) fun a ha => if_neg (disjoint_right.1 hdis ha), prod_const]

lemma sz_zero (h4 : ∀ l, ∀ k < 4, Gen.dl G ρ l k = 0) {R : Finset ι} (hR : R ∈ (univ \ lns S).powerset) {K : ℕ}
    (hK : K < (lns S).card + 4 * R.card) : sz G ρ S R K = 0 := by
  have hdis : Disjoint (lns S) R := disjoint_left.2 fun a ha ha' => (mem_sdiff.1 (mem_powerset.1 hR ha')).2 ha
  refine le_antisymm (sum_nonpos fun m hm => (cR_sq G ρ S hm).trans (le_of_eq (by_contra fun h0 => ?_))) (sz_nn G ρ S R K)
  have h1 : ∀ a ∈ lns S ∪ R, sq1 G ρ S a (m a) ≠ 0 := fun a ha e => h0 (prod_eq_zero ha e)
  have h2 : ∑ _a ∈ lns S, 1 ≤ ∑ a ∈ lns S, m a := sum_le_sum fun a ha => Nat.one_le_iff_ne_zero.2 fun e =>
    h1 a (mem_union_left _ ha) (by
      rw [sq1, if_pos ha, e, lc_zero, if_neg (mem_filter.1 ha).2.ne_empty]; simp)
  have h3 : ∑ _a ∈ R, 4 ≤ ∑ a ∈ R, m a := sum_le_sum fun a ha => not_lt.1 fun e =>
    h1 a (mem_union_right _ ha) (by rw [sq1, if_neg (disjoint_right.1 hdis ha), h4 a _ e]; simp)
  have h5 := (mem_piAntidiag.1 hm).1
  rw [sum_union hdis] at h5
  simp only [sum_const, smul_eq_mul] at h2 h3
  omega

variable {U : Matrix ι ι ℝ}

lemma mem_GP (hU : Uᵀ * U = 1) (K : ℕ) (F : Finset (Finset ι)) : MemLp (GP G U ρ S K F) 2 (γ ι) :=
  memLp_finsetSum _ fun R _ => by simpa using mem_chaos hU _ K _ 2

lemma GP_big (hU : Uᵀ * U = 1) (K : ℕ) (F : Finset (Finset ι)) :
    ∫ y, GP G U ρ S K F y ^ 2 ∂(γ ι) ≤ ∑ R ∈ F, sz G ρ S R K := by
  have e1 : (fun x => ∑ R ∈ F, 1 * chaos (lns S ∪ R) K (cR G ρ S R) x) =
      wick (∑ R ∈ F, cp (lns S ∪ R) K (cR G ρ S R)) := by
    funext x; rw [(wickS0 ι).sum]; simp only [one_mul, (wickS0 ι).cp]
  have e2 : GP G U ρ S K F = Pi (rot U (wick (∑ R ∈ F, cp (lns S ∪ R) K (cR G ρ S R)))) := by
    funext y; rw [← e1, pi_rot_sum]; simp only [one_mul, GP]
  rw [e2]
  refine ((wickS0 ι).contract U _ hU (by simpa using (wickS0 ι).memLp _ 2)).2.trans (le_of_eq ?_)
  simp only [pow_two]
  rw [(wickS0 ι).inner, alg.sum_left]
  refine sum_congr rfl fun R hR => ?_
  rw [alg.symm, alg.sum_left, sum_eq_single R, alg.fis_cp, inter_self]
  · exact sum_congr rfl fun m _ => (pow_two _).symm
  · intro R' _ hne
    rw [alg.fis_cp]
    refine sum_eq_zero fun m _ => by_contra fun h0 => hne ?_
    obtain ⟨z1, z2⟩ := mul_ne_zero_iff.1 h0
    have key : ∀ {A : Finset ι}, cR G ρ S A m ≠ 0 → (univ \ lns S).filter (fun a => m a ≠ 0) = A := fun hA =>
      by_contra fun e => hA (if_neg e)
    exact (key z1).symm.trans (key z2)
  · exact fun h => absurd hR h

def Con (U : Matrix ι ι ℝ) (s K : ℕ) (b : ℝ) : Prop :=
  ∀ (R : Finset ι) (a : (ι → ℕ) → ℝ), R.Nonempty → R.card ≤ s →
    ∫ y, Pi (rot U (chaos R K a)) y ^ 2 ∂(γ ι) ≤ nsq R K a * b

noncomputable abbrev dr (d : ℕ) : Finset (Finset ι) := (univ \ lns S).powerset.filter fun R => R.card = d

lemma card_dr (d : ℕ) : ((dr S d).card : ℝ) ≤ (Fintype.card ι).choose d := by
  rw [← card_univ, ← card_powersetCard]
  exact_mod_cast card_le_card fun R hR => mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hR).2⟩

lemma GP_small (hU : Uᵀ * U = 1) (hS : (lns S).Nonempty) {d K : ℕ} {b : ℝ}
    (h : Con U ((lns S).card + d) K b) :
    ∫ y, GP G U ρ S K (dr S d) y ^ 2 ∂(γ ι) ≤ (Fintype.card ι).choose d * ∑ R ∈ dr S d, sz G ρ S R K * b := by
  calc _ ≤ ∫ y, ((dr S d).card : ℝ) * ∑ R ∈ dr S d, Pi (rot U (chaos (lns S ∪ R) K (cR G ρ S R))) y ^ 2 ∂(γ ι) :=
        integral_mono (mem_GP G ρ S hU K _).integrable_sq
          ((integrable_finsetSum _ fun R _ => Zero.int_sq hU _ K _).const_mul _) fun y => sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by
        rw [integral_const_mul, integral_finsetSum _ fun R _ => Zero.int_sq hU _ K _]
        refine mul_le_mul (card_dr S d) (sum_le_sum fun R hR => h _ _ (hS.mono subset_union_left) ?_)
          (sum_nonneg fun R _ => integral_nonneg fun _ => sq_nonneg _) (Nat.cast_nonneg _)
        exact (card_union_le _ _).trans_eq (by rw [(mem_filter.1 hR).2])

lemma GS_split (hU : Uᵀ * U = 1) (K D : ℕ) {μ : ℕ → ℝ} (hμ : ∀ d, 0 < μ d) (h1 : ∑ d ∈ range (D + 1), μ d ≤ 1) :
    ∫ y, GS G U ρ S K y ^ 2 ∂(γ ι) ≤ ∑ d ∈ range D, (∫ y, GP G U ρ S K (dr S d) y ^ 2 ∂(γ ι)) / μ d +
      (∫ y, GP G U ρ S K ((univ \ lns S).powerset.filter fun R => D ≤ R.card) y ^ 2 ∂(γ ι)) / μ D := by
  have i1 := fun F => (mem_GP G ρ S hU K F).integrable_sq
  simp only [← integral_div]
  rw [← integral_finsetSum _ fun d _ => (i1 _).div_const _,
    ← integral_add (integrable_finsetSum _ fun d _ => (i1 _).div_const _) ((i1 _).div_const _), GS_eq]
  refine integral_mono (i1 _) ((integrable_finsetSum _ fun d _ => (i1 _).div_const _).add ((i1 _).div_const _)) fun y => ?_
  have cs := cs_mu (range (D + 1)) (fun d => if d < D then GP G U ρ S K (dr S d) y else
    GP G U ρ S K ((univ \ lns S).powerset.filter fun R => D ≤ R.card) y) μ hμ h1
  rw [sum_range_succ, sum_range_succ, if_neg (lt_irrefl D), sum_congr rfl fun d hd => if_pos (mem_range.1 hd)] at cs
  refine le_trans (le_of_eq ?_) (cs.trans_eq (congrArg (· + _) (sum_congr rfl fun d hd => by rw [if_pos (mem_range.1 hd)])))
  congr 1
  simp only [GP]
  rw [← sum_filter_add_sum_filter_not _ (fun R : Finset ι => R.card < D),
    ← sum_fiberwise_of_maps_to (t := range D) (g := card) fun R hR => mem_range.2 (mem_filter.1 hR).2]
  congr 1
  · refine sum_congr rfl fun d hd => sum_congr (Finset.ext fun R => ?_) fun _ _ => rfl
    have := mem_range.1 hd
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩
  · exact sum_congr (filter_congr fun R _ => not_lt) fun _ _ => rfl

end MoulinTracked.Proof.Lines35.High
