import MoulinTracked.Proof.Lines35.SharpMin
import MoulinTracked.Proof.Lines35.TightT

open MeasureTheory Matrix Finset MvPolynomial
open scoped BigOperators Classical Nat

set_option maxRecDepth 4000
set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Lines35.Tight

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names MoulinTracked.Proof.Signs35.Names.Tab MoulinTracked.Proof.Lines35.Sharp

section generic
variable {ι : Type} [Fintype ι] [DecidableEq ι] {e : Fin 4 → ι}

structure Fo (U : Matrix ι ι ℝ) : Prop where
  card : (Fintype.card ι : ℝ) = 675840
  four : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → |∑ c, U c i * U c j * (U c k * U c l)| ≤ 1650 / 675840 ^ 2

lemma four_wt {U : Matrix ι ι ℝ} (hU : Flat U) (hF : Fo U) (he : Function.Injective e) (j k l m : Fin 4) :
    |∑ i, U i (e j) * U i (e k) * (U i (e l) * U i (e m))| ≤ (wt j k l m : ℝ) * (1 / 675840 ^ 2) := by
  have h := four_le hU he j k l m
  rw [hF.card] at h
  unfold wt
  split_ifs with h1 h2
  · simpa [h1] using h
  · exact (hF.four _ _ _ _ (he.ne h2.1) (he.ne h2.2.1) (he.ne h2.2.2.1) (he.ne h2.2.2.2.1) (he.ne h2.2.2.2.2.1)
      (he.ne h2.2.2.2.2.2)).trans_eq (by norm_num)
  · rw [if_neg h1] at h
    exact h.trans_eq (by norm_num)

theorem MJ_le {U : Matrix ι ι ℝ} (hU : Flat U) (hF : Fo U) (he : Function.Injective e) : ∀ (J : ℕ) (a b : Fin 4 → ℕ),
    |MJ U J (mon e a) (mon e b)| ≤ Th J a b * (1 / 675840 ^ 2) ^ J
  | 0, a, b => by
    simp only [MJ, LinearMap.compl₁₂_apply, lcoeff_apply, LinearMap.mul_apply', mon, coeff_monomial, Th]
    split_ifs <;> simp
  | J + 1, a, b => by
    have e1 : MJ U (J + 1) (mon e a) (mon e b) = ∑ j, ∑ k, ∑ l, ∑ m,
        (∑ i, U i (e j) * U i (e k) * (U i (e l) * U i (e m))) * ((a j * dec a j k * (b l * dec b l m) : ℕ) *
          MJ U J (mon e (dec (dec a j) k)) (mon e (dec (dec b l) m))) := by
      simp only [MJ, LinearMap.sum_apply, LinearMap.compl₁₂_apply, LinearMap.comp_apply, dd_mon he, bil, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun m _ => sum_congr rfl fun i _ => by push_cast; ring
    have e2 : (Th (J + 1) a b : ℝ) = ∑ j, ∑ k, ∑ l, ∑ m, (wt j k l m : ℝ) *
        (((a j * dec a j k * (b l * dec b l m) : ℕ) : ℝ) * Th J (dec (dec a j) k) (dec (dec b l) m)) := by
      have s : ∀ f, s4 f = ∑ j, f j := fun f => (Fin.sum_univ_four f).symm
      simp only [Th, s]
      push_cast
      refine sum_congr rfl fun j _ => ?_
      split_ifs with h1
      · simp [h1]
      refine sum_congr rfl fun k _ => ?_
      split_ifs with h2
      · simp [h2]
      refine sum_congr rfl fun l _ => ?_
      split_ifs with h3
      · simp [h3]
      refine sum_congr rfl fun m _ => ?_
      split_ifs with h4 h5
      · simp [wt, h4]
      · simp [h5]
      · rfl
    rw [e1, e2]
    simp only [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_))))
    rw [← sum_mul, abs_mul, abs_mul, Nat.abs_cast]
    refine (mul_le_mul (four_wt hU hF he j k l m) (mul_le_mul_of_nonneg_left (MJ_le hU hF he J _ _) (Nat.cast_nonneg _))
      (by positivity) (by positivity)).trans (le_of_eq ?_)
    ring

theorem ev_mon {U : Matrix ι ι ℝ} (hU : Flat U) (hF : Fo U) (he : Function.Injective e) (J : ℕ) (a : Fin 4 → ℕ)
    (ha : ∑ j, a j = 2 * J) :
    ev (lin Uᵀ (mon e a)) ≤ Th J a a * (1 / 675840 ^ 2) ^ J / (J ! * 2 ^ J) := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine (ev_le_MJ hU J _ (isHomogeneous_monomial _ ?_)).trans ((le_abs_self _).trans (MJ_le hU hF he J a a))
  simp [emb, map_sum, ha]

lemma chaos_min {U : Matrix ι ι ℝ} (hU : Flat U) (hF : Fo U) (he : Function.Injective e) (J : ℕ) (a : Fin 4 → ℕ)
    (ha : ∑ j, a j = 2 * J) (c : (ι → ℕ) → ℝ) (hc : ∀ m j, m (e j) < a j → c m = 0) :
    nrm (γ ι) (2 : ℕ) (Pi (rot U (chaos (univ.image e) (2 * J) c))) ^ 2 ≤
      Th J a a * (1 / 675840 ^ 2) ^ J / (J ! * 2 ^ J) / (∏ j, (a j)! : ℕ) * nsq (univ.image e) (2 * J) c := by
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
  refine (mul_le_mul_of_nonneg_left (ev_mon hU hF he J a ha) (by positivity)).trans (le_of_eq ?_)
  ring

end generic

variable {U : Matrix (Fin PRO.H) (Fin PRO.H) ℝ} {ρ : ℝ} {t : Cyc (Fin PRO.H) 93} {S : Names.Sub (Fin PRO.H) 93}

lemma G0_min (hU : Flat U) (hF : Fo U) (hρ : ρ ^ 2 = 24 / 25) (r : Reads PRO.lines t S) {J : ℕ} (hJ : J ≤ 26) {a : Fin 4 → ℕ}
    (ha : al (cs t.2.1) (cs t.2.2.1) (cs t.2.2.2.1) (cs t.2.2.2.2) = a) (hs : ∑ j, a j = 2 * J) :
    nrm (γ (Fin PRO.H)) (2 : ℕ) (G0 PRO.lines U ρ S (2 * J)) ^ 2 ≤
      Th J a a * (1 / 675840 ^ 2) ^ J / (J ! * 2 ^ J) / (∏ j, (a j)! : ℕ) * wS PRO.lines ρ S (2 * J) := by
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
  have h := chaos_min hU hF he J a hs (cR PRO.lines ρ S ∅) fun m j hj => by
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
  rw [← hl] at h
  exact h.trans (mul_le_mul_of_nonneg_left (nsq_G0 hρ (by omega) S) (by positivity))

def mx (J : ℕ) (s0 s1 s2 s3 : Bool) : ℚ :=
  if J = 2 ∧ s0 ≠ s1 ∧ s1 ≠ s2 ∧ s2 ≠ s3 then 12001 / 1000 / 675840 ^ 2
  else if J = 3 ∧ nlow s0 s1 s2 s3 = 1 then 10001 / 100 / 675840 ^ 3
  else if J = 4 ∧ nlow s0 s1 s2 s3 = 0 then 13361 / 10 / 675840 ^ 4 else bo (2 * J) 4

lemma G0_mx (hU : Flat U) (hF : Fo U) (hρ : ρ ^ 2 = 24 / 25) (r : Reads PRO.lines t S) {J : ℕ} (hJ : J ≤ 26) :
    nrm (γ (Fin PRO.H)) (2 : ℕ) (G0 PRO.lines U ρ S (2 * J)) ^ 2 ≤
      mx J (cs t.2.1) (cs t.2.2.1) (cs t.2.2.2.1) (cs t.2.2.2.2) * wS PRO.lines ρ S (2 * J) := by
  have key := fun a => G0_min hU hF hρ r hJ (a := a)
  have w0 := wS_nonneg PRO.lines ρ S (2 * J)
  generalize cs t.2.1 = s0, cs t.2.2.1 = s1, cs t.2.2.2.1 = s2, cs t.2.2.2.2 = s3 at key ⊢
  have c : ∀ {m n k : ℕ}, m * n ≤ k → (m : ℝ) * n ≤ k := fun h => by exact_mod_cast h
  unfold mx
  split_ifs with h1 h2 h3
  · obtain ⟨rfl, h⟩ := h1
    refine (key _ (al_alt _ _ _ _ h) (by decide)).trans (mul_le_mul_of_nonneg_right ?_ w0)
    have := c Th_1111
    generalize Th 2 ![1, 1, 1, 1] ![1, 1, 1, 1] = n at this ⊢
    rw [show ∏ j, ((![1, 1, 1, 1] : Fin 4 → ℕ) j)! = 1 by decide]
    norm_num [Nat.factorial] at this ⊢; linarith
  · obtain ⟨rfl, h⟩ := h2
    rcases al_one _ _ _ _ h with e | e | e | e <;>
      refine (key _ e (by decide)).trans (mul_le_mul_of_nonneg_right ?_ w0)
    · have := c Th_1122
      generalize Th 3 ![1, 1, 2, 2] ![1, 1, 2, 2] = n at this ⊢
      rw [show ∏ j, ((![1, 1, 2, 2] : Fin 4 → ℕ) j)! = 4 by decide]
      norm_num [Nat.factorial] at this ⊢; linarith
    · have := c Th_2112
      generalize Th 3 ![2, 1, 1, 2] ![2, 1, 1, 2] = n at this ⊢
      rw [show ∏ j, ((![2, 1, 1, 2] : Fin 4 → ℕ) j)! = 4 by decide]
      norm_num [Nat.factorial] at this ⊢; linarith
    · have := c Th_2211
      generalize Th 3 ![2, 2, 1, 1] ![2, 2, 1, 1] = n at this ⊢
      rw [show ∏ j, ((![2, 2, 1, 1] : Fin 4 → ℕ) j)! = 4 by decide]
      norm_num [Nat.factorial] at this ⊢; linarith
    · have := c Th_1221
      generalize Th 3 ![1, 2, 2, 1] ![1, 2, 2, 1] = n at this ⊢
      rw [show ∏ j, ((![1, 2, 2, 1] : Fin 4 → ℕ) j)! = 4 by decide]
      norm_num [Nat.factorial] at this ⊢; linarith
  · obtain ⟨rfl, h⟩ := h3
    refine (key _ (al_none _ _ _ _ h) (by decide)).trans (mul_le_mul_of_nonneg_right ?_ w0)
    have := c Th_2222
    generalize Th 4 ![2, 2, 2, 2] ![2, 2, 2, 2] = n at this ⊢
    rw [show ∏ j, ((![2, 2, 2, 2] : Fin 4 → ℕ) j)! = 16 by decide]
    norm_num [Nat.factorial] at this ⊢; linarith
  · refine G0_op hU hρ J hJ ?_
    have hc := r.closed
    rw [r.lns, card_insert_of_notMem (by simp [hc.2.1, r.ac, hc.1.symm]), card_insert_of_notMem (by simp [hc.2.2.1, r.bd]),
      card_pair hc.2.2.2.1]

lemma mx0 (J : ℕ) (s0 s1 s2 s3 : Bool) : 0 ≤ mx J s0 s1 s2 s3 := by
  unfold mx bo; split_ifs <;> positivity

end MoulinTracked.Proof.Lines35.Tight
