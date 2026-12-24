import LowerBounds.Copies.Statement.Sizes
/-! # Proofs: the mean over uniform sets

A uniform permutation carries one fixed disjoint pair of sets to each disjoint pair of the same sizes equally often, so the
mean over permutations of a fixed layout is the mean over uniform pairs. -/
noncomputable section
namespace LowerBounds.Copies
open Finset

/-- A permutation takes any disjoint pair of sets to any other disjoint pair of the same sizes. -/
theorem exists_perm_pair {N : ℕ} (A B C G : Finset (Fin N)) (hAB : Disjoint A B) (hCG : Disjoint C G)
    (hA : #A = #C) (hB : #B = #G) :
    ∃ σ : Equiv.Perm (Fin N), A.map σ.toEmbedding = C ∧ B.map σ.toEmbedding = G := by
  classical
  let eA := A.equivOfCardEq hA
  let eB := B.equivOfCardEq hB
  let f : A ⊕ B → Fin N := Sum.elim (fun x => (x : Fin N)) (fun x => (x : Fin N))
  let g : A ⊕ B → Fin N := Sum.elim (fun x => ((eA x : C) : Fin N)) (fun x => ((eB x : G) : Fin N))
  have hf : Function.Injective f := by
    rintro (⟨x, hx⟩ | ⟨x, hx⟩) (⟨y, hy⟩ | ⟨y, hy⟩) hxy <;> simp only [f, Sum.elim_inl, Sum.elim_inr] at hxy
    · subst hxy; rfl
    · subst hxy; exact absurd hy (disjoint_left.1 hAB hx)
    · subst hxy; exact absurd hx (disjoint_left.1 hAB hy)
    · subst hxy; rfl
  have hg : Function.Injective g := by
    rintro (x | x) (y | y) hxy <;> simp only [g, Sum.elim_inl, Sum.elim_inr] at hxy
    · exact congrArg Sum.inl (eA.injective (Subtype.ext hxy))
    · exact absurd (eB y).2 (by rw [← hxy]; exact disjoint_left.1 hCG (eA x).2)
    · exact absurd (eB x).2 (by rw [hxy]; exact disjoint_left.1 hCG (eA y).2)
    · exact congrArg Sum.inr (eB.injective (Subtype.ext hxy))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  refine ⟨σ, eq_of_subset_of_card_le (fun b hb => ?_) (by simp [hA]),
    eq_of_subset_of_card_le (fun b hb => ?_) (by simp [hB])⟩
  · obtain ⟨a, ha, rfl⟩ := mem_map.1 hb
    have e := hσ (Sum.inl ⟨a, ha⟩)
    simp only [f, g, Sum.elim_inl] at e
    simp only [Equiv.toEmbedding_apply]; rw [e]; exact (eA ⟨a, ha⟩).2
  · obtain ⟨a, ha, rfl⟩ := mem_map.1 hb
    have e := hσ (Sum.inr ⟨a, ha⟩)
    simp only [f, g, Sum.elim_inr] at e
    simp only [Equiv.toEmbedding_apply]; rw [e]; exact (eB ⟨a, ha⟩).2

/-- The pairs of a set of `a` parties and a set of `b` parties apart from it. -/
def pairsOf (N a b : ℕ) : Finset (Finset (Fin N) × Finset (Fin N)) :=
  univ.filter fun p => p.1 ∈ powersetCard a univ ∧ p.2 ∈ powersetCard b (univ \ p.1)

theorem sum_pairsOf (N a b : ℕ) (F : Finset (Fin N) → Finset (Fin N) → ℝ) :
    ∑ p ∈ pairsOf N a b, F p.1 p.2 = ∑ C ∈ powersetCard a univ, ∑ G ∈ powersetCard b (univ \ C), F C G :=
  Finset.sum_finset_product _ _ _ (fun p => by simp [pairsOf])

theorem card_pairsOf (N a b : ℕ) : (#(pairsOf N a b) : ℝ) = N.choose a * (N - a).choose b := by
  have e := sum_pairsOf N a b (fun _ _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at e
  rw [e, sum_congr rfl (g := fun _ => ((N - a).choose b : ℝ)) (fun C hC => by
    rw [card_powersetCard, card_univ_sdiff, Fintype.card_fin, (mem_powersetCard.1 hC).2])]
  simp [card_powersetCard]

theorem map_perm_inv {N : ℕ} (τ : Equiv.Perm (Fin N)) (S : Finset (Fin N)) :
    (S.map τ.toEmbedding).map τ⁻¹.toEmbedding = S := by
  rw [map_map]; convert map_refl using 2; ext x; simp

theorem map_perm_mul {N : ℕ} (τ σ : Equiv.Perm (Fin N)) (S : Finset (Fin N)) :
    S.map (τ * σ).toEmbedding = (S.map σ.toEmbedding).map τ.toEmbedding := by
  rw [map_map]; rfl

/-- Summing over all permutations the images of one disjoint pair counts every pair of those sizes equally. -/
theorem sum_perm_pair {N : ℕ} (A B : Finset (Fin N)) (hAB : Disjoint A B) (F : Finset (Fin N) → Finset (Fin N) → ℝ) :
    (∑ σ : Equiv.Perm (Fin N), F (A.map σ.toEmbedding) (B.map σ.toEmbedding)) * #(pairsOf N #A #B) =
      (N.factorial : ℝ) * ∑ p ∈ pairsOf N #A #B, F p.1 p.2 := by
  classical
  set P := pairsOf N #A #B
  let φ : Equiv.Perm (Fin N) → Finset (Fin N) × Finset (Fin N) := fun σ => (A.map σ.toEmbedding, B.map σ.toEmbedding)
  have hmaps : ∀ σ ∈ (univ : Finset (Equiv.Perm (Fin N))), φ σ ∈ P := by
    intro σ _
    simp only [P, pairsOf, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ, card_map, φ, subset_sdiff]
    exact ⟨(disjoint_map _).2 hAB.symm, trivial⟩
  let fib : Finset (Fin N) × Finset (Fin N) → Finset (Equiv.Perm (Fin N)) := fun p => univ.filter fun σ => φ σ = p
  have hfib : ∀ p ∈ P, #(fib p) = #(fib (A, B)) := by
    intro p hp
    simp only [P, pairsOf, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ, subset_sdiff] at hp
    obtain ⟨τ, h1, h2⟩ := exists_perm_pair A B p.1 p.2 hAB hp.2.1.symm hp.1.symm hp.2.2.symm
    refine card_nbij' (fun σ => τ⁻¹ * σ) (fun σ => τ * σ) (fun σ hσ => ?_) (fun σ hσ => ?_)
      (fun σ _ => mul_inv_cancel_left τ σ) (fun σ _ => inv_mul_cancel_left τ σ)
    · simp only [fib, coe_filter, Set.mem_ofPred_eq, mem_univ, true_and, φ, Prod.ext_iff] at hσ ⊢
      rw [map_perm_mul, map_perm_mul, hσ.1, hσ.2, ← h1, ← h2, map_perm_inv, map_perm_inv]; exact ⟨rfl, rfl⟩
    · simp only [fib, coe_filter, Set.mem_ofPred_eq, mem_univ, true_and, φ, Prod.ext_iff] at hσ ⊢
      rw [map_perm_mul, map_perm_mul, hσ.1, hσ.2, h1, h2]; exact ⟨rfl, rfl⟩
  have hsum : ∀ G : Finset (Fin N) → Finset (Fin N) → ℝ,
      ∑ σ : Equiv.Perm (Fin N), G (A.map σ.toEmbedding) (B.map σ.toEmbedding) =
        #(fib (A, B)) * ∑ p ∈ P, G p.1 p.2 := by
    intro G
    rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
    refine sum_congr rfl (fun p hp => ?_)
    rw [← hfib p hp, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl (fun σ hσ => ?_)
    have : φ σ = p := (mem_filter.1 hσ).2
    rw [← this]
  have hone := hsum (fun _ _ => 1)
  simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one] at hone
  rw [hsum F, hone]; ring

/-- Disjoint sets of any sizes whose sum fits. -/
theorem exists_disjoint_family {α : Type} [DecidableEq α] : ∀ (k : ℕ) (U : Finset α) (h : Fin k → ℕ), ∑ j, h j ≤ #U →
    ∃ B : Fin k → Finset α, (∀ j, B j ⊆ U ∧ #(B j) = h j) ∧ Pairwise (fun i j => Disjoint (B i) (B j))
  | 0, _, _, _ => ⟨fun j => j.elim0, fun j => j.elim0, fun i => i.elim0⟩
  | k + 1, U, h, hs => by
    rw [Fin.sum_univ_succ] at hs
    obtain ⟨B0, hB0, hc0⟩ := exists_subset_card_eq (s := U) (n := h 0) (by omega)
    have hcard := card_sdiff_add_card_eq_card hB0
    obtain ⟨B', hB', hpw⟩ := exists_disjoint_family k (U \ B0) (fun j => h j.succ) (by omega)
    refine ⟨Fin.cons B0 B', fun j => Fin.cases ⟨hB0, hc0⟩ (fun j => ⟨(hB' j).1.trans sdiff_subset, (hB' j).2⟩) j, ?_⟩
    have h0 : ∀ j, Disjoint B0 (B' j) := fun j => disjoint_of_subset_right (hB' j).1 disjoint_sdiff
    intro i j hij
    induction i using Fin.cases with
    | zero => induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => simpa using h0 j
    | succ i => induction j using Fin.cases with
      | zero => simpa using (h0 i).symm
      | succ j => simpa using hpw (fun e => hij (by rw [e]))

theorem sum_meanShare_lt {N c : ℕ} {F : Finset (Fin N) → Finset (Fin N) → ℝ} (hcN : c ≤ N) (H : SharedBudget N c F)
    (k : ℕ) (h : Fin k → ℕ) (hpos : ∀ j, 0 < h j) (hsum : ∑ j, h j ≤ N - c) : ∑ j, meanShare N c F (h j) < 1 := by
  obtain ⟨A0, -, hA0⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := c) (by simpa using hcN)
  obtain ⟨B, hB, hpw⟩ := exists_disjoint_family k (univ \ A0) h
    (by rw [card_univ_sdiff, Fintype.card_fin, hA0]; omega)
  have hdis : ∀ j, Disjoint A0 (B j) := fun j => disjoint_of_subset_right (hB j).1 disjoint_sdiff
  have hσ : ∀ σ : Equiv.Perm (Fin N), ∑ j, F (A0.map σ.toEmbedding) ((B j).map σ.toEmbedding) < 1 := fun σ =>
    H k _ _ (by simp [hA0])
      (fun j => ⟨card_pos.1 (by simpa [(hB j).2] using hpos j), (disjoint_map _).2 (hdis j)⟩)
      (fun i j hij => (disjoint_map _).2 (hpw hij))
  have htot : ∑ σ : Equiv.Perm (Fin N), ∑ j, F (A0.map σ.toEmbedding) ((B j).map σ.toEmbedding) <
      ∑ σ : Equiv.Perm (Fin N), (1 : ℝ) := sum_lt_sum_of_nonempty univ_nonempty (fun σ _ => hσ σ)
  rw [sum_comm] at htot
  simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one] at htot
  have hterm : ∀ j, ∑ σ : Equiv.Perm (Fin N), F (A0.map σ.toEmbedding) ((B j).map σ.toEmbedding) =
      N.factorial * meanShare N c F (h j) := by
    intro j
    have e := sum_perm_pair A0 (B j) (hdis j) F
    rw [hA0, (hB j).2, card_pairsOf, sum_pairsOf] at e
    have hj : h j ≤ N - c := (single_le_sum (f := h) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans hsum
    have hp : (0 : ℝ) < N.choose c * (N - c).choose (h j) := by
      have := Nat.choose_pos hcN; have := Nat.choose_pos hj; positivity
    unfold meanShare
    rw [mul_div_assoc', eq_div_iff hp.ne']
    exact e
  simp_rw [hterm, ← mul_sum] at htot
  exact (mul_lt_iff_lt_one_right (by positivity)).1 htot

theorem uniformSets : UniformSets := by
  intro N c F hcN H
  refine ⟨sum_meanShare_lt hcN H, fun h hh hle => ⟨?_, ?_⟩⟩
  · simpa using sum_meanShare_lt hcN H ((N - c) / h) (fun _ => h) (fun _ => hh) (by simpa using Nat.div_mul_le_self _ _)
  · simpa [Fin.sum_univ_succ] using sum_meanShare_lt hcN H (N - c - h + 1) (Fin.cons h fun _ => 1)
      (fun j => Fin.cases hh (fun _ => Nat.one_pos) j) (by simp [Fin.sum_univ_succ]; omega)

/-- The coalitions that leave out a given live party. -/
theorem card_leave_out {N : ℕ} (L : Finset (Fin N)) (c : ℕ) {x : Fin N} (hx : x ∈ L) :
    #{C ∈ powersetCard c L | x ∉ C} = (#L - 1).choose c := by
  rw [← card_erase_of_mem hx, ← card_powersetCard]
  congr 1; ext C
  simp only [mem_filter, mem_powersetCard, subset_erase]; tauto

theorem partWeight : PartWeight := by
  intro N T h L P hT hL hP hTP
  have hh : 0 < h := by have := card_le_card hP; omega
  have hcnt : ∑ C ∈ powersetCard (T - 1) L, #(P \ C) = #P * (#L - 1).choose (T - 1) := by
    simp_rw [sdiff_eq_filter, card_filter]
    rw [sum_comm, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun x hx => by rw [← card_filter, card_leave_out L _ (hP hx)]
  have hratio : (#L - 1).choose (T - 1) * #L = (#L).choose (T - 1) * h := by
    have := Nat.choose_mul_succ_eq (#L - 1) (T - 1)
    rwa [show #L - 1 + 1 = #L by omega, show #L - (T - 1) = h by omega] at this
  set M : ℝ := (((#L).choose (T - 1) : ℕ) : ℝ) with hM
  have hMpos : 0 < M := by rw [hM]; exact_mod_cast Nat.choose_pos (by omega)
  have hs : (0 : ℝ) < #L := by exact_mod_cast (show 0 < #L by omega)
  have hp : (0 : ℝ) < #P := by exact_mod_cast (show 0 < #P by omega)
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  -- The mean number of honest signers is `μ = #P h / #L`, and `1 / x ≥ 2 / μ - x / μ²`.
  set μ : ℝ := (#P : ℝ) * (h : ℝ) / (#L : ℝ) with hμ
  have hμpos : 0 < μ := by positivity
  have hmean : ∑ C ∈ powersetCard (T - 1) L, (#(P \ C) : ℝ) = M * μ := by
    have e : ((#L - 1).choose (T - 1) : ℝ) * #L = M * h := by rw [hM]; exact_mod_cast hratio
    rw [← Nat.cast_sum, hcnt, hμ, Nat.cast_mul]
    field_simp
    linear_combination e
  have htan : ∀ C ∈ powersetCard (T - 1) L,
      (#P : ℝ) / T * (2 / μ - #(P \ C) / μ ^ 2) ≤ (#P : ℝ) / (T * #(P \ C)) := fun C hC => by
    have h1 := le_card_sdiff C P
    rw [(mem_powersetCard.1 hC).2] at h1
    have hx : (0 : ℝ) < #(P \ C) := by exact_mod_cast (show 0 < #(P \ C) by omega)
    rw [← div_div, div_eq_mul_one_div (#P / T : ℝ) (#(P \ C))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_sub_div _ _ hμpos.ne' (by positivity), div_le_div_iff₀ (by positivity) hx]
    nlinarith [mul_nonneg hμpos.le (sq_nonneg (μ - #(P \ C)))]
  rw [le_div_iff₀ hMpos]
  refine le_trans (le_of_eq ?_) (sum_le_sum htan)
  rw [← mul_sum, sum_sub_distrib, sum_const, card_powersetCard, ← sum_div, hmean, ← hL, nsmul_eq_mul, ← hM, hμ]
  field_simp
  ring
end LowerBounds.Copies
