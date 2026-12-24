import MoulinTracked.Proof.Lines35.SharpFour
import MoulinTracked.Proof.Lines35.SharpSum
import MoulinTracked.Proof.Lines35.SharpZd
open MoulinTracked.Proof.Signs35.Names

open MeasureTheory Matrix Finset MvPolynomial
open scoped BigOperators Classical Nat

set_option maxRecDepth 4000
set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Lines35.Sharp

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names MoulinTracked.Proof.Signs35.Names.Tab

section generic
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma ev_smul (U : Matrix ι ι ℝ) (c : ℝ) (p : MP ι) : ev (lin Uᵀ (c • p)) = c ^ 2 * ev (lin Uᵀ p) := by
  have : piP (c • lin Uᵀ p) = c • piP (lin Uᵀ p) := by
    ext m; simp only [alg.coeff_piP, coeff_smul]; split_ifs <;> simp
  rw [map_smul, ev, ev, this, alg.smul_left, alg.symm, alg.smul_left]; ring

lemma chaos_min {U : Matrix ι ι ℝ} (hU : Flat U) {e : Fin 4 → ι} (he : Function.Injective e) (J : ℕ) (a : Fin 4 → ℕ)
    (ha : ∑ j, a j = 2 * J) (c : (ι → ℕ) → ℝ) (hc : ∀ m j, m (e j) < a j → c m = 0) :
    nrm (γ ι) (2 : ℕ) (Pi (rot U (chaos (univ.image e) (2 * J) c))) ^ 2 ≤
      T J a a * (1 / Fintype.card ι) ^ J / (J ! * 2 ^ J) / (∏ j, (a j)! : ℕ) * nsq (univ.image e) (2 * J) c := by
  have hm : ⇑(emb e a) ∈ piAntidiag (univ.image e) (2 * J) := mem_piAntidiag.2 ⟨by
    rw [sum_image fun _ _ _ _ h => he h]; simp only [emb_at he, ha],
    fun i hi => by_contra fun h => hi (emb_off a fun j e' => h (mem_image.2 ⟨j, mem_univ _, e'⟩))⟩
  have hz : ∀ m ∈ piAntidiag (univ.image e) (2 * J), m ≠ ⇑(emb e a) → c m = 0 := fun m h1 h2 => by
    by_contra h0
    have hle : ∀ j, a j ≤ m (e j) := fun j => not_lt.1 fun h => h0 (hc m j h)
    obtain ⟨s1, s2⟩ := mem_piAntidiag.1 h1
    rw [sum_image fun _ _ _ _ h => he h] at s1
    have heq := (sum_eq_sum_iff_of_le fun j (_ : j ∈ univ) => hle j).1 (ha.trans s1.symm)
    refine h2 (funext fun i => ?_)
    by_cases hi : i ∈ univ.image e
    · obtain ⟨j, -, rfl⟩ := mem_image.1 hi
      rw [emb_at he, heq j (mem_univ j)]
    · rw [emb_off a fun j e' => hi (mem_image.2 ⟨j, mem_univ _, e'⟩), by_contra fun h => hi (s2 i h)]
  have hf : ∏ i, ((emb e a i)! : ℝ) = (∏ j, (a j)! : ℕ) := by
    rw [← prod_subset (subset_univ (univ.image e)) fun i _ hi => by
      rw [emb_off a fun j e' => hi (mem_image.2 ⟨j, mem_univ _, e'⟩)]; simp, prod_image fun _ _ _ _ h => he h]
    simp only [emb_at he, Nat.cast_prod]
  have hp : (0 : ℝ) < (∏ j, (a j)! : ℕ) := by exact_mod_cast prod_pos fun j _ => Nat.factorial_pos _
  rw [nrm_chaos hU.orth, cp, sum_eq_single_of_mem _ hm fun m h1 h2 => by rw [hz m h1 h2]; simp, nsq,
    sum_eq_single_of_mem _ hm fun m h1 h2 => by rw [hz m h1 h2]; simp, Finsupp.equivFunOnFinite_symm_coe, hf,
    show ∀ x : ℝ, monomial (emb e a) x = x • mon e a from fun x => by rw [mon, smul_monomial, smul_eq_mul, mul_one],
    ev_smul, div_pow, Real.sq_sqrt hp.le]
  refine (mul_le_mul_of_nonneg_left (ev_mon hU he J a ha) (by positivity)).trans (le_of_eq ?_)
  ring

end generic

def bs (s t : Bool) : ℕ := if s = t then 2 else 1
def al (s0 s1 s2 s3 : Bool) : Fin 4 → ℕ := ![bs s0 s1, bs s1 s2, bs s2 s3, bs s3 s0]

lemma m2_low : ∀ s t : Bool, ∀ k < 2, k < bs s t → m2 s t k = 0 := by decide +kernel

lemma lc_pair_low {ρ : ℝ} (hρ : ρ ^ 2 = 24 / 25) (a : Fin PRO.H) {x y : Fin 93} (h : x ≠ y) {k : ℕ}
    (hk : k < bs (cs x) (cs y)) : lc PRO.lines ρ a {x, y} k = 0 := by
  have h2 : k < 2 := by unfold bs at hk; split_ifs at hk <;> omega
  have := lc_pair hρ a h (k := k) (by omega)
  rw [m2_low _ _ k h2 hk, Rat.cast_zero, mul_zero] at this
  exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))

variable {U : Matrix (Fin PRO.H) (Fin PRO.H) ℝ} {ρ : ℝ} {t : Cyc (Fin PRO.H) 93} {S : Names.Sub (Fin PRO.H) 93}

lemma nsq_G0 (hρ : ρ ^ 2 = 24 / 25) {K : ℕ} (hK : K ≤ 52) (S : Names.Sub (Fin PRO.H) 93) :
    nsq (lns S ∪ ∅) K (cR PRO.lines ρ S ∅) ≤ wS PRO.lines ρ S K := by
  have h2 := nsq_cR PRO.lines ρ S (lineLe hρ hK) (R := ∅) (empty_mem_powerset _)
  rw [card_empty, cv, sum_eq_single_of_mem K (self_mem_range_succ _) fun K1 hK hne => by
    have := mem_range.1 hK
    simp [aRK, piAntidiag_empty_of_ne_zero (show K - K1 ≠ 0 by omega)]] at h2
  simpa only [Nat.sub_self, aRK, univ_eq_empty, piAntidiag_empty_zero, sum_singleton, prod_empty, mul_one] using h2

lemma G0_min (hU : Flat U) (hρ : ρ ^ 2 = 24 / 25) (r : Reads PRO.lines t S) {J : ℕ} (hJ : J ≤ 26) {a : Fin 4 → ℕ}
    (ha : al (cs t.2.1) (cs t.2.2.1) (cs t.2.2.2.1) (cs t.2.2.2.2) = a) (hs : ∑ j, a j = 2 * J) :
    nrm (γ (Fin PRO.H)) (2 : ℕ) (G0 PRO.lines U ρ S (2 * J)) ^ 2 ≤
      T J a a * (1 / 675840) ^ J / (J ! * 2 ^ J) / (∏ j, (a j)! : ℕ) * wS PRO.lines ρ S (2 * J) := by
  have hc := r.closed
  have n1 := hc.1; have n2 := hc.2.1; have n3 := hc.2.2.1; have n4 := hc.2.2.2.1; have n5 := r.ac; have n6 := r.bd
  let e : Fin 4 → Fin PRO.H := ![t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2]
  have he : Function.Injective e := fun i j h => by
    fin_cases i <;> fin_cases j
    exacts [rfl, absurd h n2, absurd h n5, absurd h n1.symm, absurd h n2.symm, rfl, absurd h n3, absurd h n6,
      absurd h n5.symm, absurd h n3.symm, rfl, absurd h n4, absurd h n1, absurd h n6.symm, absurd h n4.symm, rfl]
  have hl : lns S ∪ ∅ = univ.image e := by
    rw [union_empty, r.lns, show (univ : Finset (Fin 4)) = {0, 1, 2, 3} from rfl, image_insert, image_insert,
      image_insert, image_singleton]
    rfl
  have h := chaos_min hU he J a hs (cR PRO.lines ρ S ∅) fun m j hj => by
    unfold cR
    split_ifs
    · refine prod_eq_zero (mem_univ (e j)) ?_
      rw [← ha] at hj
      fin_cases j
      · exact (congrArg (fun T => lc PRO.lines ρ _ T _) r.sa).trans (lc_pair_low hρ _ r.wx hj)
      · exact (congrArg (fun T => lc PRO.lines ρ _ T _) r.sb).trans (lc_pair_low hρ _ r.xy hj)
      · exact (congrArg (fun T => lc PRO.lines ρ _ T _) r.sc).trans (lc_pair_low hρ _ r.yz hj)
      · exact (congrArg (fun T => lc PRO.lines ρ _ T _) r.sd).trans (lc_pair_low hρ _ r.zw hj)
    · rfl
  rw [← hl, card_H] at h
  exact h.trans (mul_le_mul_of_nonneg_left (nsq_G0 hρ (by omega) S) (by positivity))

def nlow (s0 s1 s2 s3 : Bool) : ℕ := s0.toNat + s1.toNat + s2.toNat + s3.toNat

def mx (J : ℕ) (s0 s1 s2 s3 : Bool) : ℚ :=
  if J = 2 ∧ s0 ≠ s1 ∧ s1 ≠ s2 ∧ s2 ≠ s3 then 24 / 675840 ^ 2
  else if J = 3 ∧ nlow s0 s1 s2 s3 = 1 then 212 / 675840 ^ 3
  else if J = 4 ∧ nlow s0 s1 s2 s3 = 0 then 5464 / 675840 ^ 4 else bo (2 * J) 4

lemma al_alt : ∀ s0 s1 s2 s3 : Bool, s0 ≠ s1 ∧ s1 ≠ s2 ∧ s2 ≠ s3 → al s0 s1 s2 s3 = ![1, 1, 1, 1] := by decide
lemma al_one : ∀ s0 s1 s2 s3 : Bool, nlow s0 s1 s2 s3 = 1 → al s0 s1 s2 s3 = ![1, 1, 2, 2] ∨
    al s0 s1 s2 s3 = ![2, 1, 1, 2] ∨ al s0 s1 s2 s3 = ![2, 2, 1, 1] ∨ al s0 s1 s2 s3 = ![1, 2, 2, 1] := by decide
lemma al_none : ∀ s0 s1 s2 s3 : Bool, nlow s0 s1 s2 s3 = 0 → al s0 s1 s2 s3 = ![2, 2, 2, 2] := by decide

lemma G0_mx (hU : Flat U) (hρ : ρ ^ 2 = 24 / 25) (r : Reads PRO.lines t S) {J : ℕ} (hJ : J ≤ 26) :
    nrm (γ (Fin PRO.H)) (2 : ℕ) (G0 PRO.lines U ρ S (2 * J)) ^ 2 ≤
      mx J (cs t.2.1) (cs t.2.2.1) (cs t.2.2.2.1) (cs t.2.2.2.2) * wS PRO.lines ρ S (2 * J) := by
  have key := fun a => G0_min hU hρ r hJ (a := a)
  generalize cs t.2.1 = s0, cs t.2.2.1 = s1, cs t.2.2.2.1 = s2, cs t.2.2.2.2 = s3 at key ⊢
  unfold mx
  split_ifs with h1 h2 h3
  · obtain ⟨rfl, h⟩ := h1
    refine (key _ (al_alt _ _ _ _ h) (by decide)).trans (le_of_eq ?_)
    rw [T_1111, show ∏ j, ((![1, 1, 1, 1] : Fin 4 → ℕ) j)! = 1 by decide]; norm_num [Nat.factorial]
  · obtain ⟨rfl, h⟩ := h2
    rcases al_one _ _ _ _ h with e | e | e | e <;> refine (key _ e (by decide)).trans (le_of_eq ?_)
    · rw [T_1122, show ∏ j, ((![1, 1, 2, 2] : Fin 4 → ℕ) j)! = 4 by decide]; norm_num [Nat.factorial]
    · rw [T_2112, show ∏ j, ((![2, 1, 1, 2] : Fin 4 → ℕ) j)! = 4 by decide]; norm_num [Nat.factorial]
    · rw [T_2211, show ∏ j, ((![2, 2, 1, 1] : Fin 4 → ℕ) j)! = 4 by decide]; norm_num [Nat.factorial]
    · rw [T_1221, show ∏ j, ((![1, 2, 2, 1] : Fin 4 → ℕ) j)! = 4 by decide]; norm_num [Nat.factorial]
  · obtain ⟨rfl, h⟩ := h3
    refine (key _ (al_none _ _ _ _ h) (by decide)).trans (le_of_eq ?_)
    rw [T_2222, show ∏ j, ((![2, 2, 2, 2] : Fin 4 → ℕ) j)! = 16 by decide]; norm_num [Nat.factorial]
  · refine G0_op hU hρ J hJ ?_
    have hc := r.closed
    rw [r.lns, card_insert_of_notMem (by simp [hc.2.1, r.ac, hc.1.symm]), card_insert_of_notMem (by simp [hc.2.2.1, r.bd]),
      card_pair hc.2.2.2.1]

lemma mx0 (J : ℕ) (s0 s1 s2 s3 : Bool) : 0 ≤ mx J s0 s1 s2 s3 := by
  unfold mx bo; split_ifs <;> positivity

lemma G0_odd (hU : Flat U) (hρ : ρ ^ 2 = 24 / 25) {J : ℕ} (hJ : J ≤ 26) (h : ∃ a, Odd (S a).card) :
    nrm (γ (Fin PRO.H)) (2 : ℕ) (G0 PRO.lines U ρ S (2 * J)) ^ 2 = 0 := by
  obtain ⟨a, ha⟩ := id h
  have h1 := oneLe_bo hU J (lns S ∪ ∅) (cR PRO.lines ρ S ∅)
    ⟨a, mem_union_left _ (mem_filter.2 ⟨mem_univ a, card_pos.1 ha.pos⟩)⟩
  have h2 := mul_le_mul_of_nonneg_right (nsq_G0 hρ (show 2 * J ≤ 52 by omega) S) (bo0 (2 * J) (lns S ∪ ∅).card)
  rw [wS_odd ρ _ h, zero_mul] at h2
  exact le_antisymm (h1.trans h2) (sq_nonneg _)

theorem G0_sum (hU : Flat U) (hρ : ρ ^ 2 = 24 / 25) {J : ℕ} (hJ : J ≤ 25) :
    ∑ S ∈ univ.filter (fun S : Names.Sub (Fin PRO.H) 93 => EvenS PRO.lines S ∧ (inc S).card = 8),
      nrm (γ (Fin PRO.H)) (2 : ℕ) (G0 PRO.lines U ρ S (2 * J)) ^ 2 ≤
      cyc fun s0 s1 s2 s3 => mx J s0 s1 s2 s3 * c4 (2 * J) s0 s1 s2 s3 := by
  refine cyc_sum (fun S => nrm (γ (Fin PRO.H)) (2 : ℕ) (G0 PRO.lines U ρ S (2 * J)) ^ 2)
    (fun S h => G0_odd hU hρ (by omega) h) _ (fun _ _ _ _ => mul_nonneg (mx0 _ _ _ _ _) (c40 _ _ _ _ _)) fun t S r => ?_
  refine (G0_mx hU hρ r (by omega)).trans ((mul_le_mul_of_nonneg_left (wS_reads hρ (by omega) r)
    (by exact_mod_cast mx0 _ _ _ _ _)).trans (le_of_eq ?_))
  push_cast; ring

end MoulinTracked.Proof.Lines35.Sharp
