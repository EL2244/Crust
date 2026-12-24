import MoulinTracked.Proof.Lines35.ExpandGen
import Moulin.Proof.Renyi.Khin

open MeasureTheory Matrix Finset
open scoped Classical Nat

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Lines35.Zero

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names

lemma prod_partial {κ : Type} (f : κ → ℕ → ℝ) (h0 : ∀ a k, 0 ≤ f a k) {X : ℝ} (hX : ∀ a n, ∑ k ∈ range n, f a k ≤ X)
    (hX0 : 0 ≤ X) (R : Finset κ) : (∀ K, 0 ≤ PowerSeries.coeff K (∏ a ∈ R, PowerSeries.mk (f a))) ∧
      ∀ n, ∑ K ∈ range n, PowerSeries.coeff K (∏ a ∈ R, PowerSeries.mk (f a)) ≤ X ^ R.card := by
  induction R using Finset.induction_on with
  | empty =>
    simp only [prod_empty, PowerSeries.coeff_one, card_empty, pow_zero]
    exact ⟨fun K => by split_ifs <;> norm_num, fun n => by rw [sum_ite_eq']; split_ifs <;> norm_num⟩
  | insert a R ha ih =>
    obtain ⟨i0, i1⟩ := ih
    simp only [prod_insert ha, PowerSeries.coeff_mul, PowerSeries.coeff_mk, card_insert_of_notMem ha]
    refine ⟨fun K => sum_nonneg fun p _ => mul_nonneg (h0 _ _) (i0 _), fun n => ?_⟩
    simp only [Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => f a i * PowerSeries.coeff j (∏ a ∈ R, PowerSeries.mk (f a)))]
    rw [sum_range_diag_flip n fun i j => f a i * PowerSeries.coeff j (∏ a ∈ R, PowerSeries.mk (f a)), pow_succ']
    calc _ ≤ ∑ i ∈ range n, f a i * X ^ R.card := sum_le_sum fun i _ => by
          rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (i1 _) (h0 _ _)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hX a n) (by positivity)

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] {XS : ℕ}
variable (G : PLines ι Pt XS) (ρ : ℝ)

noncomputable abbrev co (R : Finset ι) : (ι → ℕ) → ℝ := fun m => ∏ l ∈ R, Gen.dl G ρ l (m l)

lemma nsq_nn (R : Finset ι) (K : ℕ) : 0 ≤ nsq R K (co G ρ R) := sum_nonneg fun _ _ => sq_nonneg _

lemma nsq_sum {X : ℝ} (hX : ∀ a n, ∑ k ∈ range n, Gen.dl G ρ a k ^ 2 ≤ X) (hX0 : 0 ≤ X) (R : Finset ι) (Ks : Finset ℕ) :
    ∑ K ∈ Ks, nsq R K (co G ρ R) ≤ X ^ R.card := by
  refine (sum_le_sum_of_subset_of_nonneg (t := range (Ks.sup id + 1)) (fun K hK => mem_range.2 (Nat.lt_succ_of_le
    (le_sup (f := id) hK))) fun K _ _ => nsq_nn G ρ R K).trans (le_trans (le_of_eq ?_)
    ((prod_partial (fun a k => Gen.dl G ρ a k ^ 2) (fun _ _ => sq_nonneg _) hX hX0 R).2 (Ks.sup id + 1)))
  refine sum_congr rfl fun K _ => ?_
  rw [← sum_pi_eq R (fun a k => Gen.dl G ρ a k ^ 2) K]
  exact sum_congr rfl fun m _ => (prod_pow _ _ _).symm

variable {U : Matrix ι ι ℝ}

lemma int_sq (hU : Uᵀ * U = 1) (R : Finset ι) (K : ℕ) (a : (ι → ℕ) → ℝ) :
    Integrable (fun y => Pi (rot U (chaos R K a)) y ^ 2) (γ ι) := by
  simpa using (mem_chaos hU R K a 2).integrable_sq

noncomputable def fam (U : Matrix ι ι ℝ) (K : ℕ) (F : Finset (Finset ι)) (y : ι → ℝ) : ℝ :=
  ∑ R ∈ F, Pi (rot U (chaos R K (co G ρ R))) y

lemma mem_fam (hU : Uᵀ * U = 1) (K : ℕ) (F : Finset (Finset ι)) : MemLp (fam G ρ U K F) 2 (γ ι) :=
  memLp_finsetSum _ fun R _ => by simpa using mem_chaos hU R K _ 2

lemma fam_small (hU : Flat U) {r K : ℕ} (hK : 54 ≤ K) :
    ∫ y, fam G ρ U K (powersetCard r univ) y ^ 2 ∂(γ ι) ≤
      ((Fintype.card ι).choose r * (r * (53‼ : ℕ) * ((r : ℝ) / Fintype.card ι) ^ 27)) *
        ∑ R ∈ powersetCard r univ, nsq R K (co G ρ R) := by
  calc _ ≤ ∫ y, ((powersetCard r (univ : Finset ι)).card : ℝ) *
        ∑ R ∈ powersetCard r univ, Pi (rot U (chaos R K (co G ρ R))) y ^ 2 ∂(γ ι) :=
        integral_mono (mem_fam G ρ hU.orth K _).integrable_sq
          ((integrable_finsetSum _ fun R _ => int_sq hU.orth R K _).const_mul _) fun y => sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by
        rw [integral_const_mul, integral_finsetSum _ fun R _ => int_sq hU.orth R K _, card_powersetCard, card_univ,
          mul_assoc ((Fintype.card ι).choose r : ℝ)]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [mul_sum]
        refine sum_le_sum fun R hR => ?_
        have hb := Khin.beta_le_of_le hU R (K := K) (p := 27) (show 1 ≤ 27 by norm_num) (by omega)
        rw [(mem_powersetCard.1 hR).2] at hb
        exact ((l2S0 ι).one U R K _ hU.orth).trans ((mul_le_mul_of_nonneg_left hb (nsq_nn G ρ R K)).trans_eq (mul_comm _ _))

lemma fam_big (hU : Uᵀ * U = 1) (K : ℕ) (F : Finset (Finset ι)) :
    ∫ y, fam G ρ U K F y ^ 2 ∂(γ ι) ≤ ∑ R ∈ F, nsq R K (co G ρ R) := by
  have e1 : (fun x => ∑ R ∈ F, 1 * chaos R K (co G ρ R) x) = wick (∑ R ∈ F, cp R K (co G ρ R)) := by
    funext x; rw [(wickS0 ι).sum]; simp only [one_mul, (wickS0 ι).cp]
  have e2 : fam G ρ U K F = Pi (rot U (wick (∑ R ∈ F, cp R K (co G ρ R)))) := by
    funext y; rw [← e1, pi_rot_sum]; simp only [one_mul, fam]
  rw [e2]
  refine ((wickS0 ι).contract U _ hU (by simpa using (wickS0 ι).memLp _ 2)).2.trans (le_of_eq ?_)
  simp only [pow_two]
  rw [(wickS0 ι).inner, alg.sum_left]
  refine sum_congr rfl fun R hR => ?_
  rw [alg.symm, alg.sum_left, sum_eq_single R, alg.fis_cp, inter_self]
  · exact sum_congr rfl fun m _ => (pow_two _).symm
  · intro R' _ hne
    rw [alg.fis_cp]
    refine sum_eq_zero fun m hm => by_contra fun h0 => hne ?_
    obtain ⟨m1, m2⟩ := mem_inter.1 hm
    obtain ⟨z1, z2⟩ := mul_ne_zero_iff.1 h0
    have key : ∀ {A B : Finset ι}, co G ρ A m ≠ 0 → m ∈ piAntidiag B K → A ⊆ B := fun hA hB a ha =>
      (mem_piAntidiag.1 hB).2 a fun e => hA (prod_eq_zero ha (by rw [e]; simp [Gen.dl]))
    exact Subset.antisymm (key z1 m2) (key z2 m1)
  · exact fun h => absurd hR h

lemma deg_split (hU : Uᵀ * U = 1) (hρ : ρ ≠ 0) {K : ℕ} (hK : 1 ≤ K) (R0 : ℕ) (y : ι → ℝ) :
    wick (projK (G.srcInd U ρ) ρ K) y = ∑ r ∈ Icc 1 R0, fam G ρ U K (powersetCard r univ) y +
      fam G ρ U K (univ.filter fun R => R0 < R.card) y := by
  rw [zero_term G hU hρ, (zero_split G U ρ hK y).1, GP]
  simp only [Gen.chaos_cR, fam]
  rw [← sum_filter_add_sum_filter_not _ (fun R : Finset ι => R.card ≤ R0), filter_filter, filter_filter]
  congr 1
  · rw [← sum_fiberwise_of_maps_to (t := Icc 1 R0) (g := card) fun R hR => mem_Icc.2 (mem_filter.1 hR).2]
    refine sum_congr rfl fun r hr => sum_congr ?_ fun _ _ => rfl
    ext R
    have := mem_Icc.1 hr
    simp only [lns_empty, sdiff_empty, mem_filter, mem_powerset, subset_univ, true_and, mem_powersetCard]
    omega
  · refine sum_congr ?_ fun _ _ => rfl
    ext R
    simp only [lns_empty, sdiff_empty, mem_filter, mem_powerset, subset_univ, true_and, mem_univ]
    omega

lemma big_sum {X : ℝ} (hX0 : 0 ≤ X) (hHX : Fintype.card ι * X ≤ 1 / 2) (R0 : ℕ) :
    ∑ R ∈ (univ : Finset (Finset ι)).filter (fun R => R0 < R.card), X ^ R.card ≤
      2 * (Fintype.card ι * X) ^ (R0 + 1) / (R0 + 1)! := by
  set x := Fintype.card ι * X
  have x0 : 0 ≤ x := by positivity
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun R : Finset ι => R0 < R.card)
    (t := Ico (R0 + 1) (R0 + 1 + Fintype.card ι)) (g := card) fun R hR =>
    mem_Ico.2 ⟨(mem_filter.1 hR).2, by have := card_le_univ R; omega⟩, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  calc _ ≤ ∑ k ∈ range (Fintype.card ι), x ^ (R0 + 1) / (R0 + 1)! * (1 / 2) ^ k := sum_le_sum fun k _ => by
        rw [sum_congr rfl (g := fun _ => X ^ (R0 + 1 + k)) fun R hR => by rw [(mem_filter.1 hR).2], sum_const, nsmul_eq_mul]
        have c1 : ((filter (fun R : Finset ι => R.card = R0 + 1 + k) (filter (fun R => R0 < R.card) univ)).card : ℝ) ≤
            (Fintype.card ι).choose (R0 + 1 + k) := by
          rw [← card_univ, ← card_powersetCard]
          exact_mod_cast card_le_card fun R hR => mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hR).2⟩
        have c2 : ((Fintype.card ι).choose (R0 + 1 + k) : ℝ) ≤ Fintype.card ι ^ (R0 + 1 + k) / (R0 + 1 + k)! :=
          Nat.choose_le_pow_div _ _
        have c3 : ((R0 + 1)! : ℝ) ≤ (R0 + 1 + k)! := by exact_mod_cast Nat.factorial_le (by omega)
        calc _ ≤ Fintype.card ι ^ (R0 + 1 + k) / (R0 + 1)! * X ^ (R0 + 1 + k) := by
              gcongr; exact c1.trans (c2.trans (by gcongr))
          _ = x ^ (R0 + 1) / (R0 + 1)! * x ^ k := by rw [div_mul_eq_mul_div, ← mul_pow, pow_add]; ring
          _ ≤ _ := by gcongr
    _ ≤ _ := by
        rw [← mul_sum]
        have := sum_geometric_two_le (Fintype.card ι)
        calc _ ≤ x ^ (R0 + 1) / (R0 + 1)! * 2 := by gcongr
          _ = _ := by ring

noncomputable def tailB (H R0 : ℕ) (X : ℝ) : ℝ := (R0 + 1) * (∑ r ∈ Icc 1 R0,
  (H.choose r * (r * (53‼ : ℕ) * ((r : ℝ) / H) ^ 27)) * (H.choose r * X ^ r) + 2 * (H * X) ^ (R0 + 1) / (R0 + 1)!)

theorem degs_le (hU : Flat U) (hρ : ρ ≠ 0) {X : ℝ} (hX : ∀ a n, ∑ k ∈ range n, Gen.dl G ρ a k ^ 2 ≤ X) (hX0 : 0 ≤ X)
    (hHX : Fintype.card ι * X ≤ 1 / 2) (R0 : ℕ) (Ks : Finset ℕ) (hKs : ∀ K ∈ Ks, 54 ≤ K) :
    ∑ K ∈ Ks, ∫ y, wick (projK (G.srcInd U ρ) ρ K) y ^ 2 ∂(γ ι) ≤ tailB (Fintype.card ι) R0 X := by
  set B := (univ : Finset (Finset ι)).filter fun R => R0 < R.card
  have h1 : ∀ K ∈ Ks, ∫ y, wick (projK (G.srcInd U ρ) ρ K) y ^ 2 ∂(γ ι) ≤ (R0 + 1) *
      (∑ r ∈ Icc 1 R0, ∫ y, fam G ρ U K (powersetCard r univ) y ^ 2 ∂(γ ι) + ∫ y, fam G ρ U K B y ^ 2 ∂(γ ι)) := by
    intro K hK
    have i1 := fun F => (mem_fam G ρ hU.orth K F).integrable_sq
    rw [← integral_finsetSum _ fun r _ => i1 _, ← integral_add (integrable_finsetSum _ fun r _ => i1 _) (i1 _),
      ← integral_const_mul]
    refine integral_mono (by simpa using ((wickS0 ι).memLp _ 2).integrable_sq)
      (((integrable_finsetSum _ fun r _ => i1 _).add (i1 _)).const_mul _) fun y => ?_
    have cs := sq_sum_le_card_mul_sum_sq (s := insert 0 (Icc 1 R0))
      (f := fun r => if r = 0 then fam G ρ U K B y else fam G ρ U K (powersetCard r univ) y)
    have e : ∀ g : ℝ → ℝ, ∑ r ∈ Icc 1 R0, g (if r = 0 then fam G ρ U K B y else fam G ρ U K (powersetCard r univ) y) =
        ∑ r ∈ Icc 1 R0, g (fam G ρ U K (powersetCard r univ) y) := fun g =>
      sum_congr rfl fun r hr => by rw [if_neg (by have := mem_Icc.1 hr; omega)]
    rw [sum_insert (by simp), sum_insert (by simp), card_insert_of_notMem (by simp), Nat.card_Icc, if_pos rfl,
      e (· ^ 2), show ∑ r ∈ Icc 1 R0, (if r = 0 then fam G ρ U K B y else fam G ρ U K (powersetCard r univ) y) = _
        from e id] at cs
    dsimp only
    rw [deg_split G ρ hU.orth hρ (by have := hKs K hK; omega) R0 y, add_comm, add_comm (∑ r ∈ Icc 1 R0, _)]
    simpa using cs
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_comm]
  refine mul_le_mul_of_nonneg_left (add_le_add (sum_le_sum fun r _ => ?_) ?_) (by positivity)
  · refine (sum_le_sum fun K hK => fam_small G ρ hU (hKs K hK)).trans ?_
    rw [← mul_sum, sum_comm]
    refine mul_le_mul_of_nonneg_left ((sum_le_sum fun R hR => (nsq_sum G ρ hX hX0 R Ks).trans_eq
      (by rw [(mem_powersetCard.1 hR).2])).trans_eq ?_) (by positivity)
    rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
  · refine (sum_le_sum fun K _ => fam_big G ρ hU.orth K B).trans ?_
    rw [sum_comm]
    exact (sum_le_sum fun R _ => nsq_sum G ρ hX hX0 R Ks).trans (big_sum hX0 hHX R0)

end MoulinTracked.Proof.Lines35.Zero
