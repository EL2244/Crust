import LowerBounds.Joint.Statement.Shares

/-! # One share for each party

Among vectors that span at most `k + 1` dimensions, one can pick `k` of them, one at a time, so that the squared distances
of all vectors from the span of the picked ones sum to at most a `(k + 1)`-th of the total squared length. -/

open Finset Module Submodule

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint

open scoped InnerProductSpace ComplexConjugate
variable {𝕜 E ι : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι] [DecidableEq ι]

/-- Welch's inequality: vectors in a space of dimension at most `n`. -/
theorem welch (p : ι → E) (n : ℕ) (hn : finrank 𝕜 (span 𝕜 (Set.range p)) ≤ n) :
    (∑ i, ‖p i‖ ^ 2) ^ 2 ≤ n * ∑ j, ∑ i, ‖⟪p j, p i⟫_𝕜‖ ^ 2 := by
  set V := span 𝕜 (Set.range p)
  haveI : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range p)
  let b := stdOrthonormalBasis 𝕜 V
  let u : ι → V := fun i => ⟨p i, subset_span ⟨i, rfl⟩⟩
  set a : ι → Fin (finrank 𝕜 V) → 𝕜 := fun i k => ⟪b k, u i⟫_𝕜 with ha
  have ip : ∀ i j, ⟪p i, p j⟫_𝕜 = ∑ k, conj (a i k) * a j k := fun i j => by
    rw [show ⟪p i, p j⟫_𝕜 = ⟪u i, u j⟫_𝕜 from rfl, ← b.sum_inner_mul_inner]
    exact sum_congr rfl fun k _ => by rw [ha, inner_conj_symm]
  have sq' : ∀ x : 𝕜, ((‖x‖ ^ 2 : ℝ) : 𝕜) = conj x * x := fun x => by rw [RCLike.conj_mul]; push_cast; rfl
  have e1 : ∑ i, ‖p i‖ ^ 2 = ∑ k, ∑ i, ‖a i k‖ ^ 2 := by
    rw [sum_comm]; exact sum_congr rfl fun i _ => (b.sum_sq_norm_inner_right (u i)).symm
  have e2 : ∑ j, ∑ i, ‖⟪p j, p i⟫_𝕜‖ ^ 2 = ∑ k, ∑ l, ‖∑ i, conj (a i k) * a i l‖ ^ 2 := by
    apply RCLike.ofReal_injective (K := 𝕜)
    simp only [RCLike.ofReal_sum, sq', ip, map_sum, map_mul, RCLike.conj_conj, sum_mul_sum]
    rw [sum_congr rfl fun j _ => sum_comm, sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_congr rfl fun j _ => sum_comm, sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  have e3 : ∑ k, (∑ i, ‖a i k‖ ^ 2) ^ 2 ≤ ∑ k, ∑ l, ‖∑ i, conj (a i k) * a i l‖ ^ 2 := sum_le_sum fun k _ => by
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun l => ‖∑ i, conj (a i k) * a i l‖ ^ 2)
      (fun l _ => sq_nonneg _) (mem_univ k))
    simp only [← sq', ← RCLike.ofReal_sum, RCLike.norm_ofReal, sq_abs]
  rw [e1, e2]
  refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul (by simpa using hn) e3 (sum_nonneg fun _ _ => sq_nonneg _)
    (Nat.cast_nonneg _))

theorem greedy : ∀ (k : ℕ) (p : ι → E), finrank 𝕜 (span 𝕜 (Set.range p)) ≤ k + 1 →
    ∃ (J : Finset ι) (r : ι → E), #J ≤ k ∧ (∀ i, p i - r i ∈ span 𝕜 (p '' J)) ∧
      (k + 1) * ∑ i, ‖r i‖ ^ 2 ≤ ∑ i, ‖p i‖ ^ 2
  | 0, p, _ => ⟨∅, p, le_rfl, by simp, by simp⟩
  | k + 1, p, hp => by
    set L := ∑ i, ‖p i‖ ^ 2 with hL
    by_cases z : ∀ i, p i = 0
    · exact ⟨∅, p, by simp, by simp, by simp [z, hL]⟩
    have pick : ∃ j, p j ≠ 0 ∧ L * ‖p j‖ ^ 2 ≤ (k + 2) * ∑ i, ‖⟪p j, p i⟫_𝕜‖ ^ 2 := by
      by_contra c
      push Not at c z
      obtain ⟨j₀, hj₀⟩ := z
      have := sum_lt_sum (s := univ) (f := fun j => ((k : ℝ) + 2) * ∑ i, ‖⟪p j, p i⟫_𝕜‖ ^ 2) (g := fun j => L * ‖p j‖ ^ 2)
        (fun j _ => by
          by_cases e : p j = 0
          · simp [e]
          · exact (c j e).le) ⟨j₀, mem_univ _, c j₀ hj₀⟩
      have w := welch p (k + 2) hp
      rw [← mul_sum, ← mul_sum, ← hL] at this
      push_cast at w; nlinarith
    obtain ⟨j, hj, hb⟩ := pick
    have n0 : 0 < ‖p j‖ ^ 2 := by positivity
    have n1 : ((‖p j‖ : 𝕜) ^ 2) ≠ 0 := by exact_mod_cast n0.ne'
    set p' : ι → E := fun i => p i - (⟪p j, p i⟫_𝕜 / (‖p j‖ : 𝕜) ^ 2) • p j with hp'
    have orth : ∀ i, ⟪p j, p' i⟫_𝕜 = 0 := fun i => by
      simp only [hp', inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
      rw [div_mul_cancel₀ _ n1, sub_self]
    have nrm : ∀ i, ‖p' i‖ ^ 2 = ‖p i‖ ^ 2 - ‖⟪p j, p i⟫_𝕜‖ ^ 2 / ‖p j‖ ^ 2 := fun i => by
      have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) ((⟪p j, p i⟫_𝕜 / (‖p j‖ : 𝕜) ^ 2) • p j)
        (p' i) (by rw [inner_smul_left, orth, mul_zero])
      rw [show (⟪p j, p i⟫_𝕜 / (‖p j‖ : 𝕜) ^ 2) • p j + p' i = p i by simp [hp'], norm_smul, norm_div, norm_pow,
        RCLike.norm_ofReal, abs_norm] at this
      have e : ‖⟪p j, p i⟫_𝕜‖ / ‖p j‖ ^ 2 * ‖p j‖ * (‖⟪p j, p i⟫_𝕜‖ / ‖p j‖ ^ 2 * ‖p j‖) =
          ‖⟪p j, p i⟫_𝕜‖ ^ 2 / ‖p j‖ ^ 2 := by field_simp
      rw [e] at this; nlinarith
    haveI : FiniteDimensional 𝕜 (span 𝕜 (Set.range p)) := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range p)
    have lt : span 𝕜 (Set.range p') < span 𝕜 (Set.range p) := by
      refine lt_of_le_of_ne (span_le.2 ?_) fun e => ?_
      · rintro _ ⟨i, rfl⟩
        exact sub_mem (subset_span ⟨i, rfl⟩) (smul_mem _ _ (subset_span ⟨j, rfl⟩))
      · have m : p j ∈ span 𝕜 (Set.range p') := e ▸ subset_span ⟨j, rfl⟩
        have : ∀ v ∈ span 𝕜 (Set.range p'), ⟪p j, v⟫_𝕜 = 0 := fun v hv => by
          induction hv using span_induction with
          | mem x hx => obtain ⟨i, rfl⟩ := hx; exact orth i
          | zero => simp
          | add x y _ _ a b => rw [inner_add_right, a, b, add_zero]
          | smul t x _ a => rw [inner_smul_right, a, mul_zero]
        exact hj (inner_self_eq_zero.1 (this _ m))
    obtain ⟨J, r, c, m, b⟩ := greedy k p' (by have := finrank_lt_finrank_of_lt lt; omega)
    have pj : p j ∈ span 𝕜 (p '' (insert j J : Finset ι)) := subset_span ⟨j, by simp, rfl⟩
    refine ⟨insert j J, r, (card_insert_le _ _).trans (by omega), fun i => ?_, ?_⟩
    · have : span 𝕜 (p' '' J) ≤ span 𝕜 (p '' (insert j J : Finset ι)) := span_le.2 (by
        rintro _ ⟨l, hl, rfl⟩
        exact sub_mem (subset_span ⟨l, by simp [mem_coe.1 hl], rfl⟩) (smul_mem _ _ pj))
      rw [show p i - r i = p' i - r i + (⟪p j, p i⟫_𝕜 / (‖p j‖ : 𝕜) ^ 2) • p j by simp only [hp']; abel]
      exact add_mem (this (m i)) (smul_mem _ _ pj)
    · simp only [nrm, sum_sub_distrib, ← sum_div, ← hL] at b
      have d : L ≤ (k + 2) * ((∑ i, ‖⟪p j, p i⟫_𝕜‖ ^ 2) / ‖p j‖ ^ 2) := by
        rw [← mul_div_assoc, le_div_iff₀ n0]; exact hb
      have k0 : (0 : ℝ) < k + 1 := by positivity
      push_cast
      refine le_of_mul_le_mul_left ?_ k0
      nlinarith

theorem claimOneShare : ClaimOneShare := by
  intro 𝕜 E ι _ _ _ _ _ T s m lam h1 hN hrec
  have outside : ∀ J : Finset ι, #J = T - 1 → #Jᶜ = Fintype.card ι - (T - 1) := fun J c => by rw [card_compl, c]
  have split : ∀ (J : Finset ι) (h : ι), #J = T - 1 → h ∉ J →
      s - lam (insert h J) h • m h ∈ span 𝕜 (m '' J) := fun J h c hh => by
    rw [← hrec (insert h J) (by rw [card_insert_of_notMem hh]; omega), sum_insert hh, add_sub_cancel_left]
    exact sum_mem fun i hi => smul_mem _ _ (subset_span ⟨i, hi, rfl⟩)
  by_cases easy : ∃ (J : Finset ι) (h : ι), #J = T - 1 ∧ h ∉ J ∧ lam (insert h J) h • m h = 0
  · obtain ⟨J, h, c, hh, e⟩ := easy
    have := split J h c hh
    rw [e, sub_zero] at this
    exact ⟨J, h, c, hh, s, this, by simp [e]⟩
  push Not at easy
  obtain ⟨J₀, -, c₀⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := T - 1) (by simp; omega)
  have m0 : ∀ h, m h ≠ 0 := fun h e => by
    obtain ⟨J, hJ, c⟩ := exists_subset_card_eq (s := univ.erase h) (n := T - 1) (by simp; omega)
    exact easy J h c (fun n => notMem_erase h univ (hJ n)) (by rw [e, smul_zero])
  set u : ι → E := fun i => (‖m i‖ : 𝕜)⁻¹ • m i with hu
  have mu : ∀ i, m i = (‖m i‖ : 𝕜) • u i := fun i => by
    rw [hu, smul_smul, mul_inv_cancel₀ (by exact_mod_cast norm_ne_zero_iff.2 (m0 i)), one_smul]
  have dim : finrank 𝕜 (span 𝕜 (Set.range u)) ≤ T - 1 + 1 := by
    classical
    have : span 𝕜 (Set.range u) ≤ span 𝕜 ((insert s (J₀.image m) : Finset E) : Set E) := span_le.2 (by
      rintro _ ⟨i, rfl⟩
      refine smul_mem _ _ ?_
      have sub : span 𝕜 (m '' J₀) ≤ span 𝕜 ((insert s (J₀.image m) : Finset E) : Set E) := span_mono (by simp)
      by_cases hi : i ∈ J₀
      · exact sub (subset_span ⟨i, hi, rfl⟩)
      · have l0 : lam (insert i J₀) i ≠ 0 := fun e => easy J₀ i c₀ hi (by rw [e, zero_smul])
        rw [← smul_mem_iff _ l0, ← sub_sub_cancel s (lam (insert i J₀) i • m i)]
        exact sub_mem (subset_span (by simp)) (sub (split J₀ i c₀ hi)))
    exact (finrank_mono this).trans ((finrank_span_finset_le_card _).trans
      ((card_insert_le _ _).trans (by have := card_image_le (s := J₀) (f := m); omega)))
  obtain ⟨J', r, c', mem, b⟩ := greedy (𝕜 := 𝕜) (T - 1) u dim
  obtain ⟨J, hJ, -, c⟩ := exists_subsuperset_card_eq (subset_univ J') c' (by simp; omega)
  have u1 : ∀ i, ‖u i‖ ^ 2 = 1 := fun i => by
    rw [hu, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (m0 i)), one_pow]
  simp only [u1, sum_const, card_univ, nsmul_eq_mul, mul_one] at b
  rw [show ((T - 1 : ℕ) : ℝ) + 1 = T by rw [Nat.cast_sub h1]; simp] at b
  have cJ : (#Jᶜ : ℝ) = Fintype.card ι - T + 1 := by
    rw [outside J c, Nat.cast_sub (by omega), Nat.cast_sub h1]; push_cast; ring
  obtain ⟨h, hh, hr⟩ := exists_le_of_sum_le (s := Jᶜ) (f := fun i => T * (#Jᶜ : ℝ) * ‖r i‖ ^ 2)
    (g := fun _ => (Fintype.card ι : ℝ)) (card_pos.1 (by rw [outside J c]; omega)) (by
      have := sum_le_sum_of_subset_of_nonneg (subset_univ Jᶜ) fun i _ _ => sq_nonneg ‖r i‖
      rw [← mul_sum, sum_const, nsmul_eq_mul]
      have t : (T : ℝ) * ∑ i ∈ Jᶜ, ‖r i‖ ^ 2 ≤ Fintype.card ι :=
        (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)).trans b
      nlinarith [Nat.cast_nonneg (α := ℝ) #Jᶜ])
  have hh' := mem_compl.1 hh
  set l := lam (insert h J) h
  have sub : span 𝕜 (u '' J') ≤ span 𝕜 (m '' J) := span_le.2 (by
    rintro _ ⟨i, hi, rfl⟩
    exact smul_mem _ _ (subset_span ⟨i, hJ hi, rfl⟩))
  refine ⟨J, h, c, hh', s - (l * (‖m h‖ : 𝕜)) • r h, ?_, ?_⟩
  · rw [show s - (l * (‖m h‖ : 𝕜)) • r h = s - l • m h + (l * (‖m h‖ : 𝕜)) • (u h - r h) by
      nth_rewrite 2 [mu h]; rw [smul_sub, smul_smul]; abel]
    exact add_mem (split J h c hh') (smul_mem _ _ (sub (mem h)))
  · rw [sub_sub_cancel, ← cJ, norm_smul, norm_smul, norm_mul, RCLike.norm_ofReal, abs_norm, mul_pow]
    nlinarith [sq_nonneg (‖l‖ * ‖m h‖)]

end LowerBounds.Joint
