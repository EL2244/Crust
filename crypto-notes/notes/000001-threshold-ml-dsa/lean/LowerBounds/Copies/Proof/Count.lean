import LowerBounds.Copies.Statement.Count
/-! # Proofs for the tie, the collapse, and the rules that bound the count from above -/
namespace LowerBounds.Copies
open Finset Function
variable {P : Type} [DecidableEq P]

theorem Tied.two {f : ℕ} {can : Set (Finset P)} (h : Tied f 1 can) {E E' C : Finset P} (hE : E ∈ can) (hE' : E' ∈ can)
    (hC : #C ≤ f) : ¬ E ∩ E' ⊆ C := fun hs =>
  h ![E, E'] (by simp [Fin.forall_fin_two, hE, hE']) C hC (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [inter_comm])

theorem tied_one {f : ℕ} {can : Set (Finset P)} (h : ∀ E ∈ can, ∀ E' ∈ can, f < #(E ∩ E')) : Tied f 1 can :=
  fun E hE C hC hp => by
    have := card_le_card (hp (show (0 : Fin 2) ≠ 1 by decide))
    have := h _ (hE 0) _ (hE 1)
    omega

theorem allQuorums : AllQuorums := fun N T f hT => by
  constructor
  · intro h
    by_contra hc
    obtain ⟨E, -, hE⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := T) (by simpa)
    have hc' : #Eᶜ = N - T := by simp [card_compl, hE]
    by_cases h2 : T ≤ N - T
    · obtain ⟨E', h3, hE'⟩ := exists_subset_card_eq (s := Eᶜ) (n := T) (by omega)
      refine h.two hE hE' (C := ∅) (by simp) fun x hx => ?_
      simp only [mem_inter] at hx
      simpa [hx.1] using h3 hx.2
    · obtain ⟨E', h3, -, hE'⟩ := exists_subsuperset_card_eq (subset_univ Eᶜ) (n := T) (by omega) (by simpa)
      refine h.two hE hE' (C := E ∩ E') ?_ subset_rfl
      have h4 : E ∪ E' = univ := univ_subset_iff.1 (union_compl E ▸ union_subset_union_right h3)
      have h5 := card_union_add_card_inter E E'
      rw [h4, card_univ, Fintype.card_fin] at h5
      omega
  · refine fun h => tied_one fun E (hE : #E = T) E' (hE' : #E' = T) => ?_
    have h5 := card_union_add_card_inter E E'
    have := card_le_univ (E ∪ E')
    rw [Fintype.card_fin] at this
    omega

/-- A set of at least `k m` points holds `k` disjoint parts of `m` points. -/
theorem exists_parts (L : Finset P) (k m : ℕ) (h : k * m ≤ #L) :
    ∃ part : Fin k → Finset P, (∀ b, part b ⊆ L ∧ #(part b) = m) ∧ Pairwise (Disjoint on part) := by
  obtain ⟨L', hL, hc⟩ := exists_subset_card_eq h
  let g : Fin k × Fin m → P := fun p => (L'.equivFinOfCardEq hc).symm (finProdFinEquiv p)
  have hg : Injective g := Subtype.val_injective.comp ((Equiv.injective _).comp (Equiv.injective _))
  refine ⟨fun b => univ.image fun j => g (b, j), fun b => ⟨fun x hx => ?_, ?_⟩, fun b b' hb => ?_⟩
  · obtain ⟨j, -, rfl⟩ := mem_image.1 hx
    exact hL (Subtype.property _)
  · rw [card_image_of_injective _ fun j j' e => (Prod.mk.inj (hg e)).2]; simp
  · refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨j, -, rfl⟩ := mem_image.1 hx
    obtain ⟨j', -, e⟩ := mem_image.1 hx'
    exact hb (Prod.mk.inj (hg e)).1.symm

theorem collapse : Collapse := fun P _ L f hf => by
  classical
  obtain ⟨part, h1, h2⟩ := exists_parts L (#L / (#L - f)) (#L - f) (Nat.div_mul_le_self _ _)
  have h0 : 0 < #L / (#L - f) := Nat.div_pos (by omega) (by omega)
  refine ⟨fun x => if h : ∃ b, x ∈ part b then h.choose else ⟨0, h0⟩, fun b => ?_⟩
  refine (card_le_card (t := L \ part b) fun x hx => ?_).trans (by rw [card_sdiff_of_subset (h1 b).1, (h1 b).2]; omega)
  simp only [mem_filter, mem_sdiff] at hx ⊢
  refine ⟨hx.1, fun hb => hx.2 ?_⟩
  have h : ∃ b, x ∈ part b := ⟨b, hb⟩
  rw [dif_pos h]
  by_contra hne
  exact disjoint_left.1 (h2 hne) h.choose_spec hb

variable [Fintype P]

omit [DecidableEq P] in
@[simp] theorem base_nil : base ([] : List (Finset P)) = univ := rfl
omit [DecidableEq P] in
theorem base_zero (R : ℕ → Finset P) : base ((List.range 0).map R) = univ := rfl
omit [DecidableEq P] in
theorem base_succ (R : ℕ → Finset P) (i : ℕ) : base ((List.range (i + 1)).map R) = R i := by
  simp [base, List.range_succ]

/-- The parties that batch `i` was offered to and that have not run since are distinct for distinct batches, and all
are silent at the end. -/
theorem sum_missing (R : ℕ → Finset P) (V : ℕ) :
    ∑ i ∈ range (V + 1), #(base ((List.range i).map R) \ (Ico i (V + 1)).biUnion R) ≤ Fintype.card P - #(R V) := by
  have key : ∀ i j, i < j → j < V + 1 → Disjoint (base ((List.range i).map R) \ (Ico i (V + 1)).biUnion R)
      (base ((List.range j).map R) \ (Ico j (V + 1)).biUnion R) := by
    intro i j hij hj
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    refine disjoint_left.2 fun x hx hx' => (mem_sdiff.1 hx).2 (mem_biUnion.2 ⟨j, mem_Ico.2 (by omega), ?_⟩)
    simpa only [base_succ] using (mem_sdiff.1 hx').1
  rw [← card_compl, ← card_biUnion]
  · refine card_le_card fun x hx => ?_
    obtain ⟨i, hi, hx⟩ := mem_biUnion.1 hx
    exact mem_compl.2 fun h => (mem_sdiff.1 hx).2 (mem_biUnion.2 ⟨V, by simp at hi ⊢; omega, h⟩)
  · intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h (by simpa using hj)
    · exact (key j i h (by simpa using hi)).symm

theorem unclockedUpper : UnclockedUpper := fun N T f hf => by
  refine ⟨fun h => tied_one fun E hE E' hE' => ?_, ?_⟩
  · have := card_union_add_card_inter E E'
    have := card_le_card (union_subset hE.1 hE'.1)
    have := hE.2; have := hE'.2; omega
  · intro R V hL hB
    have h1 : ∀ i < V + 1, (#(base ((List.range i).map R)) - f + 1) / 2 ≤
        #(base ((List.range i).map R) \ (Ico i (V + 1)).biUnion R) ∨ #(base ((List.range i).map R)) ≤ f := by
      intro i hi
      have h2 := mt (fun h => hB i hi _ ⟨inter_subset_left, h⟩ inter_subset_right) id
      have := card_sdiff_add_card_inter (base ((List.range i).map R)) ((Ico i (V + 1)).biUnion R)
      omega
    have h3 := sum_missing R V
    have hN : T ≤ N := (hL 0).trans (by simpa using card_le_univ (R 0))
    rw [sum_range_succ', Fintype.card_fin] at h3
    have h4 := h1 0 (by omega)
    have h5 : V * ((T - f + 1) / 2) ≤
        ∑ i ∈ range V, #(base ((List.range (i + 1)).map R) \ (Ico (i + 1) (V + 1)).biUnion R) := by
      refine le_trans (by simp) (card_nsmul_le_sum _ _ ((T - f + 1) / 2) fun i hi => ?_)
      have h6 := h1 (i + 1) (by simpa using hi)
      have := hL i
      rw [base_succ] at h6 ⊢
      omega
    have := hL V
    rw [base_zero, card_univ, Fintype.card_fin] at h4
    rw [base_zero] at h3
    omega

theorem named_upper (N T f : ℕ) (hf : f < T) (hT : T ≤ N) :
    (∀ h : List (Finset (Fin N)), Tied f 1 (roast f h) ∧ ∃ x, ∀ E ∈ roast f h, x ∈ E) ∧
      ∀ (R : ℕ → Finset (Fin N)) V, Live T R → Blocks (roast f) R V → V ≤ N - T := by
  refine ⟨fun h => ⟨tied_one fun E hE E' hE' => ?_, ?_⟩, ?_⟩
  · rw [hE'.1, ← hE.1, inter_self]; exact hE.2
  · rcases (base h).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
    · exact ⟨⟨0, by omega⟩, fun E hE => by have := hE.2; rw [hE.1, h0] at this; simp at this⟩
    · exact ⟨x, fun E hE => hE.1 ▸ hx⟩
  · rintro R (_ | V) hL hB
    · omega
    have h3 := sum_missing R V
    have h5 : (V + 1) * 1 ≤ ∑ i ∈ range (V + 1), #(base ((List.range i).map R) \ (Ico i (V + 1)).biUnion R) := by
      refine le_trans (by simp) (card_nsmul_le_sum _ _ 1 fun i hi => card_pos.2 (sdiff_nonempty.2 ?_))
      refine hB i (by simpa using hi) _ ⟨rfl, ?_⟩
      rcases i with _ | i
      · simp; omega
      · have := hL i; rw [base_succ]; omega
    have := hL V
    rw [Fintype.card_fin] at h3
    omega

theorem clocked_upper (N T f u : ℕ) (hT : T ≤ N) :
    (∀ h : List (Finset (Fin N)), Tied f u (quorums f u h)) ∧ ∀ (R : ℕ → Finset (Fin N)) V,
      Live T R → Antitone R → Blocks (quorums f u) R V → (u + 1) ^ V * (T - f) ≤ N - f := by
  refine ⟨fun h E hE C hC hp => ?_, ?_⟩
  · set L := base h
    have h1 : ∑ i, #(E i \ C) ≤ #(L \ C) := by
      rw [← card_biUnion]
      · exact card_le_card (biUnion_subset.2 fun i _ => sdiff_subset_sdiff (hE i).1 subset_rfl)
      · exact fun i _ j _ hij => disjoint_left.2 fun x hx hx' =>
          (mem_sdiff.1 hx).2 (hp hij (mem_inter.2 ⟨(mem_sdiff.1 hx).1, (mem_sdiff.1 hx').1⟩))
    have h2 := card_sdiff_add_card_inter L C
    have h3 : #(L ∩ C) ≤ f := (card_le_card inter_subset_right).trans hC
    have h4 : (u + 1) * (f - #(L ∩ C) + ((#L - f) / (u + 1) + 1)) ≤ ∑ i, #(E i \ C) := by
      refine le_trans (by simp) (card_nsmul_le_sum univ _ (f - #(L ∩ C) + ((#L - f) / (u + 1) + 1)) fun i _ => ?_)
      have := card_sdiff_add_card_inter (E i) C
      have : #(E i ∩ C) ≤ #(L ∩ C) := card_le_card (inter_subset_inter (hE i).1 (subset_refl C))
      have : f + (#L - f) / (u + 1) < #(E i) := (hE i).2
      omega
    have h5 := Nat.lt_mul_div_succ (#L - f) (show 0 < u + 1 by omega)
    have h6 : f - #(L ∩ C) ≤ (u + 1) * (f - #(L ∩ C)) := Nat.le_mul_of_pos_left _ (by omega)
    rw [mul_add] at h4
    omega
  · intro R V hL hA hB
    have h1 : ∀ i ≤ V, (u + 1) ^ i * (#(base ((List.range i).map R)) - f) ≤ N - f := by
      intro i hi
      induction i with
      | zero => simp
      | succ i ih =>
        have hs : R i ⊆ base ((List.range i).map R) := by
          rcases i with _ | i
          · simp
          · rw [base_succ]; exact hA (Nat.le_succ i)
        have h2 := mt (fun h => hB i hi _ ⟨hs, h⟩ (subset_biUnion_of_mem R (mem_Ico.2 ⟨le_rfl, hi⟩))) id
        refine le_trans ?_ (ih (by omega))
        rw [base_succ, pow_succ, mul_assoc]
        refine Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ ?_) (Nat.mul_div_le _ (u + 1)))
        exact Nat.sub_le_iff_le_add'.2 (not_lt.1 h2)
    refine le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right ?_ f)) (h1 V le_rfl)
    rcases V with _ | V
    · simpa
    · rw [base_succ]; exact hL V
end LowerBounds.Copies
