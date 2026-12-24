import MoulinTracked.Proof.Lines35.LibNamesL2C
import MoulinTracked.Proof.Lines35.LibNamesYC

open MeasureTheory Matrix Finset
open scoped BigOperators Classical Nat NNReal

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs35.Names

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] {XS : ℕ}

lemma l1_cR (G : PLines ι Pt XS) (ρ : ℝ) {K : ℕ} {e : ℕ → ℝ} (e0 : e 0 = 0)
    (he : ∀ a k, 1 ≤ k → k ≤ K → |lc G ρ a ∅ k| / √(k ! : ℝ) ≤ e k ^ 2) (R : Finset ι) :
    l1 (lns (fun _ => ∅ : Sub ι XS) ∪ R) K (cR G ρ (fun _ => ∅) R) ≤ aRK e R.card K := by
  rw [lns_empty, empty_union, aRK_eq, ← prod_const, ← sum_pi_eq R (fun _ k => e k ^ 2) K]
  refine sum_le_sum fun m hm => ?_
  obtain ⟨m1, m2⟩ := mem_piAntidiag.1 hm
  rw [cR]
  split_ifs with h
  · rw [Real.sqrt_prod _ fun i _ => Nat.cast_nonneg _, abs_prod, ← prod_div_distrib,
      ← prod_subset (subset_univ R) fun a _ ha => ?_]
    · refine prod_le_prod₀ (fun a _ => by positivity) fun a ha => ?_
      have h0 : m a ≠ 0 := by rw [← h] at ha; exact (mem_filter.1 ha).2
      exact he a _ (Nat.one_le_iff_ne_zero.2 h0) (m1 ▸ single_le_sum (f := m) (fun _ _ => Nat.zero_le _) ha)
    · have h0 : m a = 0 := by_contra fun h0 => ha (m2 a h0)
      rw [h0, lc_zero]; simp
  · simpa using prod_nonneg fun a _ => sq_nonneg (e (m a))

theorem zero_l1 (G : PLines ι Pt XS) {U : Matrix ι ι ℝ} (hU : Flat U) (ρ : ℝ) {J p r0 : ℕ} (hp : Even p) (hp0 : p ≠ 0)
    {Lam : ℝ} (hL : LamOK (Fintype.card ι) J p Lam) {e : ℕ → ℝ} (e0 : e 0 = 0)
    (he : ∀ a k, 1 ≤ k → k ≤ 2 * J → |lc G ρ a ∅ k| / √(k ! : ℝ) ≤ e k ^ 2) :
    nrm (γ ι) p (GP G U ρ (fun _ => ∅) (2 * J)
      ((univ \ lns (fun _ => ∅ : Sub ι XS)).powerset.filter fun R => r0 ≤ R.card)) ≤
      Lam * ∑ r ∈ Icc r0 (Fintype.card ι), ((Fintype.card ι).choose r : ℝ) * aRK e r (2 * J) := by
  refine (L4P.nrm_sum_le _ p (by omega) _ _ fun R _ => mem_chaos hU.orth _ _ _ _).trans ?_
  refine (sum_le_sum fun R _ => (one_l1 hU hp hp0 hL _ _).trans
    (mul_le_mul_of_nonneg_left (l1_cR G ρ e0 he R) hL.1)).trans (le_of_eq ?_)
  rw [← mul_sum]
  congr 1
  rw [← sum_fiberwise_of_maps_to (t := Icc r0 (Fintype.card ι)) (g := card) fun R hR =>
    mem_Icc.2 ⟨(mem_filter.1 hR).2, card_le_univ R⟩]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_congr rfl (g := fun _ => aRK e r (2 * J)) fun R hR => by rw [(mem_filter.1 hR).2], sum_const, nsmul_eq_mul]
  congr 2
  rw [← card_univ, ← card_powersetCard]
  congr 1
  ext R
  simp only [lns_empty, sdiff_empty, mem_filter, mem_powerset, subset_univ, true_and, mem_powersetCard]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ (mem_Icc.1 hr).1, h⟩⟩

theorem row_l1 {U : Matrix ι ι ℝ} (hU : Flat U) {J p : ℕ} (hJ : 1 ≤ J) (hp : Even p) (hp0 : p ≠ 0) {Lam : ℝ}
    (hL : LamOK (Fintype.card ι) J p Lam) (d : ℕ → ℝ) :
    nrm (γ ι) p (FrK d U 1 (2 * J)) ≤ Lam * (Fintype.card ι * (|d (2 * J)| / √((2 * J)! : ℝ))) := by
  rw [L4P.FrK_split]
  refine (L4P.nrm_sum_le _ p (by omega) _ _ fun R _ => mem_chaos hU.orth _ _ _ _).trans ?_
  have h1 : ∀ S ∈ powersetCard 1 (univ : Finset ι), l1 S (2 * J) (dS d S) = |d (2 * J)| / √((2 * J)! : ℝ) := by
    intro S hS
    obtain ⟨a, rfl⟩ := card_eq_one.1 (mem_powersetCard.1 hS).2
    have e : piAntidiag ({a} : Finset ι) (2 * J) = {Pi.single a (2 * J)} := by
      ext m
      simp only [mem_piAntidiag, sum_singleton, mem_singleton]
      refine ⟨fun ⟨h1, h2⟩ => funext fun b => ?_, fun h => ⟨by simp [h], fun b hb => ?_⟩⟩
      · by_cases hb : b = a
        · subst hb; simp [h1]
        · rw [Pi.single_eq_of_ne hb]; exact by_contra fun h => hb (h2 b h)
      · by_contra hne; exact hb (by rw [h, Pi.single_eq_of_ne hne])
    rw [l1, e, sum_singleton, dS, prod_singleton, prod_eq_single a (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp),
      Pi.single_eq_same]
  refine (sum_le_sum fun S hS => (one_l1 hU hp hp0 hL _ _).trans (le_of_eq (by rw [h1 S hS]))).trans (le_of_eq ?_)
  rw [sum_const, card_powersetCard, card_univ, Nat.choose_one_right, nsmul_eq_mul]; ring

lemma lamOK_of {H J p : ℕ} {Lam τ x E : ℝ} (hL : 0 ≤ Lam) (hτ : 0 < τ)
    (hx : ∑ n ∈ range (p * J + 1), (if n < 2 then 0 else (((evn n : ℝ) - 1) * (70711 / 100000) * τ) ^ n / n !) ≤ x)
    (hE : Real.exp (H * x) ≤ E)
    (h : ((2 * J)! / (H : ℝ) ^ J) ^ p * (((p * J)! / (J ! : ℝ) ^ p) * (E / τ ^ (p * J))) ≤ Lam ^ p) : LamOK H J p Lam := by
  refine ⟨hL, τ, hτ, le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h⟩
  have hm : (Nat.multinomial univ (fun _ : Fin p => J) : ℝ) = (p * J)! / (J ! : ℝ) ^ p := by
    have := Nat.multinomial_spec (univ : Finset (Fin p)) fun _ => J
    simp only [prod_const, card_univ, Fintype.card_fin, sum_const, smul_eq_mul] at this
    rw [eq_div_iff (by positivity), mul_comm]; exact_mod_cast this
  have s2 : (√2 : ℝ)⁻¹ ≤ 70711 / 100000 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; exact Real.le_sqrt_of_sq_le (by norm_num)
  have h1 : ∑ n ∈ range (p * J + 1), Gn n * τ ^ n ≤ 1 + x := by
    have : ∀ n ∈ range (p * J + 1), Gn n * τ ^ n ≤ (if n = 0 then 1 else 0) +
        (if n < 2 then 0 else (((evn n : ℝ) - 1) * (70711 / 100000) * τ) ^ n / n !) := by
      intro n _
      rcases n with _ | _ | n
      · simp [Gn]
      · simp [Gn]
      · have : (1 : ℝ) ≤ evn (n + 1 + 1) := by exact_mod_cast (by unfold evn; omega : 1 ≤ evn (n + 1 + 1))
        have : (0 : ℝ) ≤ evn (n + 1 + 1) - 1 := by linarith
        rw [Gn, if_neg (by omega), if_neg (by omega), if_neg (by omega), zero_add, mul_pow, div_mul_eq_mul_div, div_eq_mul_inv _ √2]
        gcongr
    refine (sum_le_sum this).trans ?_
    rw [sum_add_distrib, sum_ite_eq']
    simp only [mem_range, Nat.zero_lt_succ, if_true]
    linarith
  have h0 : 0 ≤ ∑ n ∈ range (p * J + 1), Gn n * τ ^ n := sum_nonneg fun n _ => mul_nonneg (Gn_nonneg n) (pow_nonneg hτ.le n)
  rw [hm]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity)) (by positivity)
  refine (pow_le_pow_left₀ h0 (h1.trans (show 1 + x ≤ Real.exp x by linarith [Real.add_one_le_exp x])) H).trans ?_
  rwa [← Real.exp_nat_mul]

end MoulinTracked.Proof.Signs35.Names
