import MoulinTracked.Proof.Lines35.ExpandGen
import MoulinTracked.Proof.Lines35.SignZ
open MoulinTracked.Proof.Signs35.Names

open MeasureTheory Finset Filter Topology
open scoped Classical Nat symmDiff

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Lines35.Sign

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] {XS : ℕ}

lemma prod_sd {α M : Type} [DecidableEq α] [CommMonoid M] (s t : Finset α) (f : α → M) :
    (∏ e ∈ s, f e) * ∏ e ∈ t, f e = (∏ e ∈ s ∆ t, f e) * ∏ e ∈ s ∩ t, f e ^ 2 := by
  rw [← prod_union_inter, show s ∪ t = s ∆ t ∪ s ∩ t from (symmDiff_sup_inf s t).symm,
    prod_union (show Disjoint (s ∆ t) (s ∩ t) from disjoint_symmDiff_inf s t), prod_pow, mul_assoc, pow_two]

lemma card_sd {α : Type} [DecidableEq α] (s t : Finset α) : s.card + t.card = (s ∆ t).card + 2 * (s ∩ t).card := by
  rw [← card_union_add_card_inter, show s ∪ t = s ∆ t ∪ s ∩ t from (symmDiff_sup_inf s t).symm,
    card_union_of_disjoint (show Disjoint (s ∆ t) (s ∩ t) from disjoint_symmDiff_inf s t)]
  ring

def sd (O S : Names.Sub ι XS) : Names.Sub ι XS := fun a => O a ∆ S a

lemma inc_sd (O S : Names.Sub ι XS) : inc (sd O S) = inc O ∆ inc S := by
  ext ⟨a, x⟩; simp only [mem_inc, sd, mem_symmDiff]

lemma chiS_inc (A : ι → Fin XS → Bool) (S : Names.Sub ι XS) : chiS A S = ∏ e ∈ inc S, sgn (A e.1) e.2 :=
  prod_inc S fun a x => sgn (A a) x

lemma chiS_mul (A : ι → Fin XS → Bool) (O S : Names.Sub ι XS) : chiS A O * chiS A S = chiS A (sd O S) := by
  rw [chiS_inc, chiS_inc, chiS_inc, prod_sd, inc_sd,
    prod_eq_one (s := inc O ∩ inc S) fun e _ => by unfold sgn; split <;> norm_num, mul_one]

lemma chiS_empty (A : ι → Fin XS → Bool) : chiS A (fun _ => ∅ : Names.Sub ι XS) = 1 := by simp [chiS, chiT]

noncomputable def av (f : (ι → Fin XS → Bool) → ℝ) : ℝ := ∑ A, 1 / (Fintype.card (ι → Fin XS → Bool) : ℝ) * f A

lemma av_chi (S : Names.Sub ι XS) : av (fun A => chiS A S) = if S = fun _ => ∅ then 1 else 0 := by
  simpa only [av, chiS_empty, mul_one] using chiS_orth S fun _ => ∅

lemma av_prod_nn {κ : Type} (s : Finset κ) (σ : κ → Names.Sub ι XS) : 0 ≤ av fun A => ∏ j ∈ s, chiS A (σ j) := by
  obtain ⟨S, hS⟩ : ∃ S : Names.Sub ι XS, ∀ A, ∏ j ∈ s, chiS A (σ j) = chiS A S := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => ∅, fun A => by rw [prod_empty, chiS_empty]⟩
    | insert a s ha ih => obtain ⟨S, hS⟩ := ih; exact ⟨sd (σ a) S, fun A => by rw [prod_insert ha, hS, chiS_mul]⟩
  simp only [hS, av_chi]
  split_ifs <;> norm_num

theorem tel {G : PLines ι Pt XS} {w : ι × Fin XS → ℝ} (hw : ∀ e, 0 ≤ w e) {L p : ℕ} {U : ℕ → ℕ → ℝ}
    (hU : ∀ r i, 0 ≤ U r i) (h0 : 1 ≤ U 0 0)
    (hs : ∀ r i (O : Finset (ι × Fin XS)), r < p → O.card = 2 * i → i ≤ L * (p - 1 - r) →
      ZH G (mk O) (Fw O fun e => w e ^ 2) L (fun t => U r (i + L - t)) ≤ U (r + 1) i) :
    ∀ r, r ≤ p → ∀ (O : Names.Sub ι XS) (i : ℕ), (inc O).card = 2 * i → i ≤ L * (p - r) →
      av (fun A => chiS A O * (∑ S ∈ Gen.evenG G L, chiS A S * ((∏ e ∈ inc S, w e) * ∏ l, (((S l).card - 1)‼ : ℕ))) ^ r) ≤
        (∏ e ∈ inc O, w e) * U r i := by
  intro r
  induction r with
  | zero =>
    intro _ O i hO _
    simp only [pow_zero, mul_one, av_chi]
    split_ifs with h
    · subst h
      obtain rfl : i = 0 := by simp [inc] at hO; omega
      simpa [inc] using h0
    · exact mul_nonneg (prod_nonneg fun e _ => hw e) (hU _ _)
  | succ r ih =>
    intro hr O i hO hi
    have hF := Fw_nn (O := inc O) (W := fun e => w e ^ 2) fun e => sq_nonneg _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs r i (inc O) hr hO (by rwa [Nat.sub_right_comm, Nat.sub_sub]))
      (prod_nonneg fun e _ => hw e))
    set X := fun A => ∑ S ∈ Gen.evenG G L, chiS A S * ((∏ e ∈ inc S, w e) * ∏ l, (((S l).card - 1)‼ : ℕ)) with hX
    have e : av (fun A => chiS A O * X A ^ (r + 1)) = ∑ S ∈ Gen.evenG G L,
        ((∏ e ∈ inc S, w e) * ∏ l, (((S l).card - 1)‼ : ℕ)) * av fun A => chiS A (sd O S) * X A ^ r := by
      simp only [av, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun A _ => ?_
      rw [pow_succ, hX]
      simp only [mul_sum, ← chiS_mul]
      exact sum_congr rfl fun S _ => by ring
    rw [e, ZH, mul_sum]
    refine le_trans (sum_le_sum fun S hS => ?_) (sum_le_sum_of_subset_of_nonneg (s := Gen.evenG G L) (fun S hS =>
      mem_filter.2 ⟨mem_univ _, (mem_filter.1 hS).2.1, (mem_filter.1 hS).2.2.2⟩) fun S _ _ =>
        mul_nonneg (prod_nonneg fun e _ => hw e) (mul_nonneg (pw_nn hF S) (hU _ _)))
    obtain ⟨-, ev, hc⟩ := (mem_filter.1 hS).2
    have c1 := card_sd (inc O) (inc S)
    have c2 : cnt (mk (inc O)) S = (inc O ∩ inc S).card := by rw [cnt_mk, filter_mem_eq_inter]
    have c3 : L * (p - r) = L * (p - (r + 1)) + L := by rw [← Nat.mul_succ]; congr 1; omega
    have h1 := ih (by omega) (sd O S) (i + L - cnt (mk (inc O)) S) (by rw [inc_sd]; omega) (by omega)
    have h2 : (∏ e ∈ inc S, w e) * ∏ e ∈ inc (sd O S), w e = (∏ e ∈ inc O, w e) * ∏ e ∈ inc S, Fw (inc O) (fun e => w e ^ 2) e := by
      rw [prod_sd, inc_sd, symmDiff_comm (inc O), symmDiff_symmDiff_cancel_left]
      congr 1
      rw [← prod_subset (s₁ := inc S ∩ inc S ∆ inc O) inter_subset_left fun e he he' => ?_]
      · refine prod_congr rfl fun e he => ?_
        have : e ∉ inc O := by simp only [mem_inter, mem_symmDiff] at he; tauto
        simp [Fw, Nw, Cw, this]
      · have : e ∈ inc O := by simp only [mem_inter, mem_symmDiff] at he'; tauto
        simp [Fw, Nw, Cw, this]
    have h3 : pw (lw (Fw (inc O) fun e => w e ^ 2)) S =
        (∏ l, (((S l).card - 1)‼ : ℕ) : ℕ) * ∏ e ∈ inc S, Fw (inc O) (fun e => w e ^ 2) e := by
      simp only [pw, lw, prod_mul_distrib, haf, ev, if_true, Nat.cast_prod]
      rw [prod_inc S fun a x => Fw (inc O) (fun e => w e ^ 2) (a, x)]
    refine (mul_le_mul_of_nonneg_left h1 (mul_nonneg (prod_nonneg fun e _ => hw e) (Nat.cast_nonneg _))).trans (le_of_eq ?_)
    rw [h3, mul_mul_mul_comm, h2]
    ring

lemma holder {p : ℕ} (hp : p ≠ 0) {G : Fin p → (ι → ℝ) → ℝ} (hG : ∀ j, Tame (G j)) {c : Fin p → ℝ}
    (hc : ∀ j, nrm (γ ι) p (G j) ≤ c j) : ∫ y, ∏ j, G j y ∂(γ ι) ≤ ∏ j, c j := by
  have hp' : (0 : ℝ) < p := by positivity
  have key : ∀ ε : ℝ, 0 < ε → ∫ y, ∏ j, G j y ∂(γ ι) ≤ ∏ j, (c j + ε) := fun ε hε => by
    have c0 : ∀ j, 0 < c j + ε := fun j => add_pos_of_nonneg_of_pos ((L4P.nrm_nonneg _ _ _).trans (hc j)) hε
    have i1 : ∀ j, Integrable (fun y => |G j y| ^ p) (γ ι) := fun j =>
      ((hG j).pow p).integrable.abs.congr (Eventually.of_forall fun y => abs_pow _ _)
    have i2 : ∀ j, ∫ y, |G j y| ^ p ∂(γ ι) ≤ (c j + ε) ^ p := fun j => by
      have h := pow_le_pow_left₀ (L4P.nrm_nonneg _ _ _) ((hc j).trans (le_add_of_nonneg_right hε.le)) p
      rwa [nrm, one_div, Real.rpow_inv_natCast_pow (integral_nonneg fun y => by positivity) hp,
        show (fun y => |G j y| ^ (p : ℝ)) = fun y => |G j y| ^ p from funext fun y => Real.rpow_natCast _ _] at h
    calc _ ≤ ∫ y, (∏ j, (c j + ε)) * ∑ j, (p : ℝ)⁻¹ / (c j + ε) ^ p * |G j y| ^ p ∂(γ ι) := by
          refine integral_mono (Tame.prod _ fun j _ => hG j).integrable
            ((integrable_finsetSum _ fun j _ => (i1 j).const_mul _).const_mul _) fun y => ?_
          have h := Real.geom_mean_le_arith_mean_weighted univ (fun _ : Fin p => (p : ℝ)⁻¹)
            (fun j => (|G j y| / (c j + ε)) ^ p) (fun _ _ => by positivity) (by simp [hp'.ne'])
            fun j _ => by have := c0 j; positivity
          rw [prod_congr rfl fun j _ => Real.pow_rpow_inv_natCast (div_nonneg (abs_nonneg _) (c0 j).le) hp, prod_div_distrib,
            div_le_iff₀' (prod_pos fun j _ => c0 j), ← abs_prod] at h
          refine (le_abs_self _).trans (h.trans (le_of_eq ?_))
          exact congrArg _ (sum_congr rfl fun j _ => by rw [div_pow]; ring)
      _ ≤ (∏ j, (c j + ε)) * ∑ _j : Fin p, (p : ℝ)⁻¹ := by
          rw [integral_const_mul, integral_finsetSum _ fun j _ => (i1 j).const_mul _]
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (prod_pos fun j _ => c0 j).le
          rw [integral_const_mul, div_mul_eq_mul_div, div_le_iff₀ (pow_pos (c0 j) p)]
          exact mul_le_mul_of_nonneg_left (i2 j) (by positivity)
      _ = _ := by simp [hp'.ne']
  have t : Tendsto (fun ε : ℝ => ∏ j, (c j + ε)) (𝓝[>] 0) (𝓝 (∏ j, (c j + 0))) :=
    ((continuous_finsetProd _ fun j _ => continuous_const.add continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
  simpa using ge_of_tendsto t (eventually_nhdsWithin_of_forall key)

theorem join {p : ℕ} (hp : p ≠ 0) (E : Finset (Names.Sub ι XS)) {G : Names.Sub ι XS → (ι → ℝ) → ℝ} (hG : ∀ S, Tame (G S))
    {c : Names.Sub ι XS → ℝ} (hc : ∀ S ∈ E, nrm (γ ι) p (G S) ≤ c S) :
    av (fun A => ∫ y, (∑ S ∈ E, chiS A S * G S y) ^ p ∂(γ ι)) ≤ av fun A => (∑ S ∈ E, chiS A S * c S) ^ p := by
  have e : ∀ (f : Names.Sub ι XS → ℝ) A, (∑ S ∈ E, chiS A S * f S) ^ p =
      ∑ σ ∈ Fintype.piFinset fun _ : Fin p => E, (∏ j, chiS A (σ j)) * ∏ j, f (σ j) := fun f A => by
    rw [← Fin.prod_const, prod_univ_sum]
    exact sum_congr rfl fun σ _ => prod_mul_distrib
  have i : ∀ σ : Fin p → Names.Sub ι XS, Integrable (fun y => ∏ j, G (σ j) y) (γ ι) := fun σ =>
    (Tame.prod _ fun j _ => hG _).integrable
  have e2 : ∀ A, ∫ y, (∑ S ∈ E, chiS A S * G S y) ^ p ∂(γ ι) =
      ∑ σ ∈ Fintype.piFinset fun _ : Fin p => E, (∏ j, chiS A (σ j)) * ∫ y, ∏ j, G (σ j) y ∂(γ ι) := fun A => by
    simp only [e (fun S => G S _)]
    rw [integral_finsetSum _ fun σ _ => (i σ).const_mul _]
    exact sum_congr rfl fun σ _ => integral_const_mul _ _
  simp only [av, e2, e c, mul_sum, ← mul_assoc]
  rw [sum_comm, sum_comm (t := Fintype.piFinset _)]
  refine sum_le_sum fun σ hσ => ?_
  rw [← sum_mul, ← sum_mul]
  exact mul_le_mul_of_nonneg_left (holder hp (fun j => hG _) fun j => hc _ (Fintype.mem_piFinset.1 hσ j)) (av_prod_nn _ σ)

end MoulinTracked.Proof.Lines35.Sign
