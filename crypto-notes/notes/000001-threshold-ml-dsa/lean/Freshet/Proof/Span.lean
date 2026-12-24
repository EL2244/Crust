import Freshet.Proof.Basic
/-! # Lemma 3: the key of a digest stays undetermined

The rows for other digests are removed first: each shows, beside the key's functional, a multiple of a row of the
multiplied polynomials at a point of its own, and at most `D` distinct points leave these independent. What is left is
fewer than `D` rows of one digest, which cannot give its value at 0. -/
open Finset Polynomial
open scoped BigOperators
set_option linter.unusedSectionVars false
namespace Freshet.Locks

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- At most `D` distinct points: the powers below `D` are independent. -/
theorem vander_indep {ι : Type} [DecidableEq ι] (s : Finset ι) (p : ι → F) (hp : Set.InjOn p s) (D : ℕ)
    (hD : s.card ≤ D) (d : ι → F) (h : ∀ j < D, ∑ a ∈ s, d a * p a ^ j = 0) : ∀ a ∈ s, d a = 0 := by
  intro a ha
  let P : F[X] := ∏ b ∈ s.erase a, (X - C (p b))
  have hdeg : P.natDegree < D := by
    have e : P.natDegree = (s.erase a).card := by
      simp only [P]
      rw [natDegree_prod_of_monic _ _ (fun b _ => monic_X_sub_C _)]; simp
    rw [e, card_erase_of_mem ha]
    have : 0 < s.card := card_pos.2 ⟨a, ha⟩
    omega
  have hsum : ∑ b ∈ s, d b * P.eval (p b) = 0 := by
    have e : ∀ b, P.eval (p b) = ∑ j ∈ range (P.natDegree + 1), P.coeff j * p b ^ j := fun b => eval_eq_sum_range _
    simp_rw [e, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : j < D := by have := mem_range.1 hj; omega
    have : ∑ b ∈ s, d b * (P.coeff j * p b ^ j) = P.coeff j * ∑ b ∈ s, d b * p b ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    rw [this, h j hj', mul_zero]
  rw [Finset.sum_eq_single a] at hsum
  · have hPa : P.eval (p a) ≠ 0 := by
      simp only [P, eval_prod, eval_sub, eval_X, eval_C]
      refine prod_ne_zero_iff.2 fun b hb => sub_ne_zero.2 fun hab => ?_
      obtain ⟨hba, hbs⟩ := mem_erase.1 hb
      exact hba (hp hbs ha hab.symm)
    exact (mul_eq_zero.1 hsum).resolve_right hPa
  · intro b hb hba
    have : P.eval (p b) = 0 := by
      simp only [P, eval_prod, eval_sub, eval_X, eval_C]
      exact prod_eq_zero (mem_erase.2 ⟨hba, hb⟩) (sub_self _)
    rw [this, mul_zero]
  · intro h; exact absurd ha h

/-- Fewer than `D` nonzero points: no combination of their powers below `D` gives the powers of 0. -/
theorem vander_point {ι : Type} (s : Finset ι) (p : ι → F) (hne : ∀ a ∈ s, p a ≠ 0) (D : ℕ) (hs : s.card < D)
    (c : ι → F) (h : ∀ j < D, ∑ a ∈ s, c a * p a ^ j = (0 : F) ^ j) : False := by
  classical
  let P : F[X] := ∏ a ∈ s, (X - C (p a))
  have hdeg : P.natDegree < D := by
    have e : P.natDegree = s.card := by
      simp only [P]
      rw [natDegree_prod_of_monic _ _ (fun b _ => monic_X_sub_C _)]; simp
    omega
  have h0 : ∑ a ∈ s, c a * P.eval (p a) = 0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    have : P.eval (p a) = 0 := by
      simp only [P, eval_prod, eval_sub, eval_X, eval_C]
      exact prod_eq_zero ha (sub_self _)
    rw [this, mul_zero]
  have h1 : ∑ a ∈ s, c a * P.eval (p a) = P.eval 0 := by
    have e : ∀ y, P.eval y = ∑ j ∈ range (P.natDegree + 1), P.coeff j * y ^ j := fun y => eval_eq_sum_range _
    simp_rw [e, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < D := by have := mem_range.1 hj; omega
    have : ∑ a ∈ s, c a * (P.coeff j * p a ^ j) = P.coeff j * ∑ a ∈ s, c a * p a ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [this, h j hj']
  have hP0 : P.eval 0 ≠ 0 := by
    simp only [P, eval_prod, eval_sub, eval_X, eval_C]
    exact prod_ne_zero_iff.2 fun a ha => by simpa [sub_eq_zero, eq_comm] using hne a ha
  exact hP0 (h1 ▸ h0)

open QuorumLock in
theorem keyHidden_core : KeyHidden (F := F) := by
  intro ι G _ _ _ K D x H vote t inj ne ht hothers hdiff hspan
  classical
  let u : ι → Fin (K + 1) → Fin D → F := fun i k j => match vote i with
    | some g => mult (H g) k * x i ^ (j : ℕ)
    | none => 0
  have hsub : {v | ∃ i g, vote i = some g ∧ v = tensor (D := D) (mult (H g)) (x i)} ⊆ Set.range u := by
    rintro v ⟨i, g, hi, rfl⟩
    exact ⟨i, by funext k j; simp [u, hi, tensor]⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (Submodule.span_mono hsub hspan)
  have coord : ∀ k (j : Fin D), ∑ i, c i * u i k j = mult (H t) k * (0 : F) ^ (j : ℕ) := by
    intro k j
    have := congrFun (congrFun hc k) j
    simpa [Finset.sum_apply, tensor, smul_eq_mul] using this
  -- The others: their coefficients vanish.
  let so := univ.filter fun i => vote i ≠ none ∧ vote i ≠ some t
  have hzero : ∀ i ∈ so, c i = 0 := by
    intro i hi
    obtain ⟨hn, hnt⟩ := (mem_filter.1 hi).2
    obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 hn
    have hgt : g ≠ t := fun h => hnt (by rw [hg, h])
    obtain ⟨k', hk'⟩ : ∃ k', H g k' ≠ H t k' := by
      by_contra hall; push Not at hall; exact hdiff i g hg hgt (funext hall)
    let w : ι → F := fun i => match vote i with
      | some g => c i * (H g k' - H t k')
      | none => 0
    have hw : ∀ j < D, ∑ a ∈ so, w a * x a ^ j = 0 := by
      intro j hj
      have e1 := coord k'.succ ⟨j, hj⟩
      have e0 := coord 0 ⟨j, hj⟩
      have hall : ∑ a : ι, w a * x a ^ j = 0 := by
        have hpt : ∀ a : ι, w a * x a ^ j = c a * u a k'.succ ⟨j, hj⟩ - H t k' * (c a * u a 0 ⟨j, hj⟩) := by
          intro a; simp only [w, u]; cases vote a <;> simp [mult] <;> ring
        rw [Finset.sum_congr rfl (fun a _ => hpt a), Finset.sum_sub_distrib, ← Finset.mul_sum, e1, e0]
        simp [mult]
      have hsub : ∑ a ∈ so, w a * x a ^ j = ∑ a : ι, w a * x a ^ j := by
        refine Finset.sum_subset (subset_univ so) fun a _ ha => ?_
        simp only [so, mem_filter, mem_univ, true_and, not_and_or, not_not] at ha
        rcases ha with ha | ha <;> simp [w, ha]
      rw [hsub, hall]
    have := vander_indep so x (inj.injOn) D hothers w hw i hi
    simp only [w, hg] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hk')
  -- What is left: fewer than D rows of t give the key.
  let st := univ.filter fun i => vote i = some t
  refine vander_point st x (fun a _ => ne a) D ht c fun j hj => ?_
  have e0 := coord 0 ⟨j, hj⟩
  have hm0 : ∀ g, mult (H g) 0 = 1 := fun g => by simp [mult]
  rw [hm0, one_mul] at e0
  rw [← e0]
  calc ∑ a ∈ st, c a * x a ^ j = ∑ a ∈ st, c a * u a 0 ⟨j, hj⟩ := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have hv : vote a = some t := (mem_filter.1 ha).2
        simp [u, hv, hm0]
    _ = ∑ a, c a * u a 0 ⟨j, hj⟩ := by
        refine Finset.sum_subset (subset_univ st) fun a _ ha => ?_
        have ha' : vote a ≠ some t := fun h => ha (mem_filter.2 ⟨mem_univ _, h⟩)
        rcases hv : vote a with _ | g
        · simp [u, hv]
        · have hg : g ≠ t := fun h => ha' (by rw [hv, h])
          have : a ∈ so := mem_filter.2 ⟨mem_univ _, by simp [hv], by simp [hv, hg]⟩
          simp [hzero a this]

end Freshet.Locks
