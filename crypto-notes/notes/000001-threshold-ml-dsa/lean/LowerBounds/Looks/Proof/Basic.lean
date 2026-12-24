import LowerBounds.Looks.Statement
import LowerBounds.Reject.Masked.Counts.Proof.BestCount
/-! # Permutations of the parties, means over orbits, and the last inequality -/
noncomputable section
namespace LowerBounds.Looks
open Finset
open LowerBounds.Reject.Masked.Counts.BestPart (exists_perm)
open scoped BigOperators

variable {N T k k' : ℕ}

/-- A permutation of the parties moves sets of parties. -/
instance action (N k : ℕ) : MulAction (Equiv.Perm (Fin N)) (Sets N k) where
  smul σ J := ⟨J.1.map σ.toEmbedding, by rw [card_map, J.2]⟩
  one_smul J := Subtype.ext (map_refl (s := J.1))
  mul_smul σ τ J := Subtype.ext (map_map τ.toEmbedding σ.toEmbedding J.1).symm

theorem smul_val (σ : Equiv.Perm (Fin N)) (J : Sets N k) : (σ • J).1 = J.1.map σ.toEmbedding := rfl

theorem mem_smul (σ : Equiv.Perm (Fin N)) (J : Sets N k) (i : Fin N) : σ i ∈ (σ • J).1 ↔ i ∈ J.1 := by
  rw [smul_val]; exact mem_map' σ.toEmbedding

theorem card_sdiff_smul (σ : Equiv.Perm (Fin N)) (J : Sets N k) (J' : Sets N k') :
    #((σ • J).1 \ (σ • J').1) = #(J.1 \ J'.1) := by
  rw [smul_val, smul_val, ← Finset.map_sdiff, card_map]

theorem sum_smul_val (σ : Equiv.Perm (Fin N)) (J : Sets N k) (f : Fin N → ℝ) : ∑ i ∈ (σ • J).1, f i = ∑ i ∈ J.1, f (σ i) := by
  rw [smul_val, sum_map]; rfl

/-- Pairs of sets with the same difference lie in one orbit. -/
theorem exists_smul {J K : Sets N k} {J' K' : Sets N k'} (h : #(J.1 \ J'.1) = #(K.1 \ K'.1)) :
    ∃ σ : Equiv.Perm (Fin N), σ • J = K ∧ σ • J' = K' := by
  have a := card_sdiff_add_card_inter J.1 J'.1
  have b := card_sdiff_add_card_inter K.1 K'.1
  obtain ⟨σ, h1, h2⟩ := exists_perm (J := J.1) (J' := J'.1) (K := K.1) (K' := K'.1) (J.2.trans K.2.symm) (J'.2.trans K'.2.symm)
    (by rw [J.2] at a; rw [K.2] at b; omega)
  exact ⟨σ, Subtype.ext h1, Subtype.ext h2⟩

/-- Pairs of a set and a member lie in one orbit. -/
theorem exists_smul_mem {S S' : Sets N k} {i i' : Fin N} (h : i ∈ S.1) (h' : i' ∈ S'.1) :
    ∃ σ : Equiv.Perm (Fin N), σ • S = S' ∧ σ i = i' := by
  obtain ⟨σ, h1, h2⟩ := exists_perm (J := S.1) (J' := {i}) (K := S'.1) (K' := {i'}) (S.2.trans S'.2.symm) (by simp)
    (by simp [inter_singleton_of_mem h, inter_singleton_of_mem h'])
  exact ⟨σ, Subtype.ext h1, by simpa using h2⟩

/-- The mean over a group of the values along one orbit is the mean over this orbit. -/
theorem expect_orbit {G Ω : Type} [Group G] [Fintype G] [MulAction G Ω] [DecidableEq Ω] (O : Finset Ω) {x : Ω} (hx : x ∈ O)
    (h1 : ∀ (g : G), ∀ y ∈ O, g • y ∈ O) (h2 : ∀ y ∈ O, ∃ g : G, g • x = y) (f : Ω → ℝ) :
    𝔼 g : G, f (g • x) = 𝔼 y ∈ O, f y := by
  have a : ∀ y ∈ O, 𝔼 g : G, f (g • x) = 𝔼 g : G, f (g • y) := fun y hy => by
    obtain ⟨τ, rfl⟩ := h2 y hy
    exact (expect_equiv (Equiv.mulRight τ) (by simp) fun g _ => by simp [mul_smul]).symm
  have b : ∀ g : G, 𝔼 y ∈ O, f (g • y) = 𝔼 y ∈ O, f y := fun g =>
    expect_nbij' (fun y => g • y) (fun y => g⁻¹ • y) (fun y hy => h1 g y hy) (fun y hy => h1 _ y hy)
      (fun _ _ => by simp) (fun _ _ => by simp) fun _ _ => rfl
  calc 𝔼 g : G, f (g • x) = 𝔼 y ∈ O, 𝔼 g : G, f (g • y) := by rw [← expect_congr rfl a, expect_const ⟨x, hx⟩]
    _ = 𝔼 g : G, 𝔼 y ∈ O, f (g • y) := expect_comm _ _ _
    _ = _ := by simp only [b]; exact expect_const univ_nonempty _

theorem card_sets (N k : ℕ) : Fintype.card (Sets N k) = N.choose k := by
  rw [Fintype.card_finset_len, Fintype.card_fin]

theorem one_le {S : Sets N T} {i : Fin N} (h : i ∈ S.1) : 1 ≤ T := S.2 ▸ card_pos.2 ⟨i, h⟩

theorem le_parties (S : Sets N T) : T ≤ N := S.2 ▸ (card_le_univ S.1).trans (Fintype.card_fin N).le

theorem card_compl_coalition (hT : 1 ≤ T) (hN : T ≤ N) (U : Sets N (T - 1)) : #U.1ᶜ = N - T + 1 := by
  rw [card_compl, U.2, Fintype.card_fin]; omega

theorem level_mem (hT : 1 ≤ T) (S : Sets N T) (U : Sets N (T - 1)) : #(S.1 \ U.1) ∈ levels N T := by
  have a := le_card_sdiff U.1 S.1
  have b : #(S.1 \ U.1) ≤ #S.1 := card_le_card sdiff_subset
  have c : #(S.1 \ U.1) ≤ #U.1ᶜ := card_le_card fun x hx => mem_compl.2 (mem_sdiff.1 hx).2
  rw [card_compl_coalition hT (le_parties S)] at c
  rw [S.2, U.2] at a
  rw [S.2] at b
  exact mem_Icc.2 ⟨by omega, le_min b c⟩

/-- The subsets with given numbers of members in two disjoint sets, and none elsewhere. -/
theorem card_two {α : Type} [DecidableEq α] [Fintype α] {A B : Finset α} (h : Disjoint A B) (a b : ℕ) :
    #{Z : Finset α | Z ⊆ A ∪ B ∧ #(Z ∩ A) = a ∧ #(Z ∩ B) = b} = (#A).choose a * (#B).choose b := by
  rw [← card_powersetCard, ← card_powersetCard, ← card_product]
  refine card_nbij' (fun Z => (Z ∩ A, Z ∩ B)) (fun p => p.1 ∪ p.2) (fun Z hZ => ?_) (fun p hp => ?_) (fun Z hZ => ?_) fun p hp => ?_
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hZ
    simp [mem_powersetCard, hZ.2]
  all_goals simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at *
  · have h1 : p.2 ∩ A = ∅ := disjoint_iff_inter_eq_empty.1 (h.symm.mono_left hp.2.1)
    have h2 : p.1 ∩ B = ∅ := disjoint_iff_inter_eq_empty.1 (h.mono_left hp.1.1)
    simp [union_subset_union hp.1.1 hp.2.1, union_inter_distrib_right, inter_eq_left.2 hp.1.1, inter_eq_left.2 hp.2.1, h1, h2,
      hp.1.2, hp.2.2]
  · rw [← inter_union_distrib_left, inter_eq_left.2 hZ.1]
  · have h1 : p.2 ∩ A = ∅ := disjoint_iff_inter_eq_empty.1 (h.symm.mono_left hp.2.1)
    have h2 : p.1 ∩ B = ∅ := disjoint_iff_inter_eq_empty.1 (h.mono_left hp.1.1)
    ext1 <;> simp [union_inter_distrib_right, inter_eq_left.2 hp.1.1, inter_eq_left.2 hp.2.1, h1, h2]

/-- A level holds `N_t` sets. -/
theorem card_level (hT : 1 ≤ T) (hN : T ≤ N) (U : Sets N (T - 1)) {t : ℕ} (ht : t ∈ levels N T) :
    #{S : Sets N T | #(S.1 \ U.1) = t} = sets N T t := by
  have le : t ≤ T := (mem_Icc.1 ht).2.trans (min_le_left _ _)
  have key := card_two (disjoint_compl_left (a := U.1)) t (T - t)
  rw [card_compl_coalition hT hN U, U.2] at key
  rw [sets, ← key, ← card_map (Function.Embedding.subtype _)]
  congr 1
  ext Z
  have e : Z ∩ U.1ᶜ = Z \ U.1 := (sdiff_eq_inter_compl _ _).symm
  have c := card_sdiff_add_card_inter Z U.1
  have u : U.1ᶜ ∪ U.1 = univ := by rw [union_comm, union_compl]
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype, Subtype.exists, exists_and_right,
    exists_eq_right, e, u, subset_univ]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, by omega⟩, fun ⟨h1, h2⟩ => ⟨by omega, h1⟩⟩

theorem sets_pos {t : ℕ} (ht : t ∈ levels N T) : 0 < sets N T t := by
  have := mem_Icc.1 ht
  exact Nat.mul_pos (Nat.choose_pos (this.2.trans (min_le_right _ _))) (Nat.choose_pos (by omega))

/-- The last step of both bounds. -/
theorem last {g e Λ : ℕ → ℝ} {V p : ℝ} (hΛ : ∀ t ∈ levels N T, 0 < Λ t) (hV : 0 ≤ V) (hp : 0 ≤ p)
    (h1 : p + ∑ t ∈ levels N T, Λ t * e t ^ 2 ≤ 1) (h2 : (∑ t ∈ levels N T, g t * (1 - e t)) ^ 2 ≤ V * p) :
    bound N T g Λ ≤ V := by
  have hG : 0 ≤ ∑ t ∈ levels N T, g t ^ 2 / Λ t := sum_nonneg fun t ht => div_nonneg (sq_nonneg _) (hΛ t ht).le
  have hq : 0 ≤ ∑ t ∈ levels N T, Λ t * e t ^ 2 := sum_nonneg fun t ht => mul_nonneg (hΛ t ht).le (sq_nonneg _)
  have h3 : (∑ t ∈ levels N T, g t * e t) ^ 2 ≤ (∑ t ∈ levels N T, g t ^ 2 / Λ t) * ∑ t ∈ levels N T, Λ t * e t ^ 2 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun t ht => div_nonneg (sq_nonneg _) (hΛ t ht).le)
      (fun t ht => mul_nonneg (hΛ t ht).le (sq_nonneg _)) fun t ht => by have := (hΛ t ht).ne'; apply le_of_eq; field_simp
  have e1 : ∑ t ∈ levels N T, g t = ∑ t ∈ levels N T, g t * (1 - e t) + ∑ t ∈ levels N T, g t * e t := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [bound, e1]
  generalize ∑ t ∈ levels N T, g t * (1 - e t) = a at *
  generalize ∑ t ∈ levels N T, g t * e t = b at *
  generalize ∑ t ∈ levels N T, g t ^ 2 / Λ t = G at *
  generalize ∑ t ∈ levels N T, Λ t * e t ^ 2 = q at *
  have h4 : 2 * (a * b) ≤ V * q + G * p := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    nlinarith [mul_le_mul h2 h3 (sq_nonneg _) (mul_nonneg hV hp), sq_nonneg (V * q - G * p)]
  nlinarith [mul_le_mul_of_nonneg_left h1 (add_nonneg hV hG)]

end LowerBounds.Looks
