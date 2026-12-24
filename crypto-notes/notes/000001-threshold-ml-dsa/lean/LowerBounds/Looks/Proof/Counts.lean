import LowerBounds.Looks.Proof.Windows
/-! # Counts of copies -/
noncomputable section
namespace LowerBounds.Looks
open Finset

variable {N T h : ℕ} {K : Numbers}

theorem card_through {α : Type} [DecidableEq α] [Fintype α] {A B : Finset α} {i : α} (d : Disjoint A B) (hi : i ∈ A) {a : ℕ}
    (ha : 1 ≤ a) (b : ℕ) :
    #{Z : Finset α | i ∈ Z ∧ Z ⊆ A ∪ B ∧ #(Z ∩ A) = a ∧ #(Z ∩ B) = b} = (#A - 1).choose (a - 1) * (#B).choose b := by
  have hB : i ∉ B := disjoint_left.1 d hi
  rw [← card_erase_of_mem hi, ← card_two (d.mono_left (erase_subset i A))]
  refine card_nbij' (fun Z => Z.erase i) (insert i) (fun Z hZ => ?_) (fun Z hZ => ?_) (fun Z hZ => ?_) fun Z hZ => ?_
  all_goals simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at *
  · refine ⟨fun x hx => ?_, ?_, ?_⟩
    · have := hZ.2.1 (mem_of_mem_erase hx)
      have := ne_of_mem_erase hx
      simp only [mem_union, mem_erase] at *
      tauto
    · rw [← hZ.2.2.1, ← card_erase_of_mem (mem_inter.2 ⟨hZ.1, hi⟩)]; congr 1; ext; simp; tauto
    · rw [← hZ.2.2.2, erase_inter_comm, erase_eq_of_notMem hB]
  · have ni : i ∉ Z := fun c => by simpa [hB] using hZ.1 c
    refine ⟨mem_insert_self _ _, insert_subset (mem_union_left _ hi) (hZ.1.trans (union_subset_union_left (erase_subset _ _))), ?_, ?_⟩
    · rw [insert_inter_of_mem hi, card_insert_of_notMem fun c => ni (mem_inter.1 c).1]
      have := hZ.2.1
      rw [← erase_inter_comm, erase_eq_of_notMem ni] at this
      omega
    · rw [insert_inter_of_notMem hB, hZ.2.2]
  · exact insert_erase hZ.1
  · exact erase_insert fun c => by simpa [hB] using hZ.1 c

theorem mem_copies {c : Finset (Fin N) × Finset (Fin N)} : c ∈ K.copies N h ↔ #c.1 ∈ Icc 1 K.top ∧ c.2 ∈ windows h c.1 := by
  simp only [Numbers.copies, mem_filter, mem_univ, true_and]

/-- The copies at one place that hold `i` in their window and whose set lies in `R`. -/
theorem card_place (h1 : 1 ≤ h) {S R : Finset (Fin N)} {i : Fin N} (hS : i ∈ S) (hR : i ∈ R) {z j : ℕ} (hz : z ∈ Icc 1 K.top)
    (hj : j ∈ Icc 1 z) : #{c ∈ K.copies N h | i ∈ c.2 ∧ c.1 ⊆ R ∧ #c.1 = z ∧ #(c.1 ∩ S) = j} =
      κ h z * (#(S ∩ R) - 1).choose (j - 1) * (#(R \ S)).choose (z - j) := by
  have d : Disjoint (S ∩ R) (R \ S) := disjoint_left.2 fun a c c' => (mem_sdiff.1 c').2 (mem_inter.1 c).1
  have u : S ∩ R ∪ R \ S = R := by ext; simp; tauto
  have cells : ∀ Z ⊆ R, Z ∩ (S ∩ R) = Z ∩ S ∧ #(Z ∩ (R \ S)) + #(Z ∩ S) = #Z := fun Z hZ => by
    refine ⟨by rw [inter_comm S, ← inter_assoc, inter_eq_left.2 hZ], ?_⟩
    rw [← inter_sdiff_assoc, inter_eq_left.2 hZ, card_sdiff_add_card_inter]
  rw [card_eq_sum_ones, sum_finset_product _ {Z | i ∈ Z ∧ Z ⊆ S ∩ R ∪ R \ S ∧ #(Z ∩ (S ∩ R)) = j ∧ #(Z ∩ (R \ S)) = z - j}
    (fun Z => {H ∈ windows h Z | i ∈ H}) fun c => ?_, mul_assoc,
    ← card_through d (mem_inter.2 ⟨hS, hR⟩) (mem_Icc.1 hj).1, mul_comm, ← smul_eq_mul, ← sum_const]
  · refine sum_congr rfl fun Z hZ => ?_
    simp only [mem_filter, mem_univ, true_and, u] at hZ
    obtain ⟨e1, e2⟩ := cells Z hZ.2.1
    have := (mem_Icc.1 hj).2
    rw [e1] at hZ
    rw [← card_eq_sum_ones, card_holding h1 hZ.1, show #Z = z by omega]
  · simp only [mem_filter, mem_univ, true_and, u, mem_copies]
    have := (mem_Icc.1 hj).2
    constructor
    · rintro ⟨⟨-, a⟩, b, c', d', e⟩
      obtain ⟨e1, e2⟩ := cells _ c'
      exact ⟨⟨(mem_windows a).1 b, c', e1 ▸ e, by omega⟩, a, b⟩
    · rintro ⟨⟨-, c', d', e⟩, a, b⟩
      obtain ⟨e1, e2⟩ := cells _ c'
      rw [e1] at d'
      have : #c.1 = z := by omega
      exact ⟨⟨this ▸ hz, a⟩, b, c', this, d'⟩

/-- A sum over the copies that a rest reads, by places. -/
theorem sum_places (h1 : 1 ≤ h) {pl : ℕ → Finset ℕ} (hpl : ∀ z ∈ Icc 1 K.top, pl z ⊆ Icc 1 z) {S R : Finset (Fin N)} {i : Fin N}
    (hS : i ∈ S) (hR : i ∈ R) (F : ℕ → ℕ → ℝ) :
    ∑ c ∈ K.copies N h with (i ∈ c.2 ∧ #(c.1 ∩ S) ∈ pl #c.1) ∧ c.1 ⊆ R, F #c.1 #(c.1 ∩ S) =
      ∑ z ∈ Icc 1 K.top, ∑ j ∈ pl z, (κ h z * (#(S ∩ R) - 1).choose (j - 1) * (#(R \ S)).choose (z - j) : ℕ) * F z j := by
  rw [← sum_fiberwise_of_maps_to (t := Icc 1 K.top) (g := fun c => #c.1) fun c hc => (mem_copies.1 (mem_filter.1 hc).1).1]
  refine sum_congr rfl fun z hz => ?_
  rw [← sum_fiberwise_of_maps_to (t := pl z) (g := fun c => #(c.1 ∩ S)) fun c hc => by
    simp only [mem_filter] at hc; exact hc.2 ▸ hc.1.2.1.2]
  refine sum_congr rfl fun j hj => ?_
  rw [← card_place h1 hS hR hz (hpl z hz hj), ← nsmul_eq_mul, ← sum_const]
  refine sum_congr ?_ fun c hc => ?_
  · ext c
    simp only [mem_filter]
    constructor
    · tauto
    · rintro ⟨a, b, c', rfl, rfl⟩
      exact ⟨⟨⟨a, ⟨b, hj⟩, c'⟩, rfl⟩, rfl⟩
  · simp only [mem_filter] at hc
    rw [hc.2.2.2.1, hc.2.2.2.2]

theorem places_subset {z : ℕ} (hz : z ∈ Icc 1 K.top) : places h z ⊆ Icc 1 z := by
  unfold places
  split_ifs
  exacts [Subset.rfl, singleton_subset_iff.2 (mem_Icc.2 ⟨le_rfl, (mem_Icc.1 hz).1⟩)]

theorem cells_all (S : Sets N T) : #(S.1 ∩ univ) = T ∧ #(univ \ S.1) = N - T := by
  rw [inter_univ, S.2, card_univ_sdiff, S.2, Fintype.card_fin]; exact ⟨rfl, rfl⟩

theorem cells_inner (hT : 1 ≤ T) (S : Sets N T) (U : Sets N (T - 1)) :
    #(S.1 ∩ U.1ᶜ) = #(S.1 \ U.1) ∧ #(U.1ᶜ \ S.1) = N - T + 1 - #(S.1 \ U.1) := by
  have a := card_sdiff_add_card_inter U.1ᶜ S.1
  rw [card_compl_coalition hT (le_parties S), inter_comm, ← sdiff_eq_inter_compl] at a
  exact ⟨by rw [sdiff_eq_inter_compl], by omega⟩

/-- All copies that a rest reads. -/
theorem sum_all (h1 : 1 ≤ h) {pl : ℕ → Finset ℕ} (hpl : ∀ z ∈ Icc 1 K.top, pl z ⊆ Icc 1 z) {S : Sets N T} {i : Fin N}
    (hS : i ∈ S.1) (F : ℕ → ℕ → ℝ) :
    ∑ c ∈ K.copies N h with i ∈ c.2 ∧ #(c.1 ∩ S.1) ∈ pl #c.1, F #c.1 #(c.1 ∩ S.1) =
      ∑ z ∈ Icc 1 K.top, ∑ j ∈ pl z, many N T h z j * F z j := by
  have := sum_places h1 hpl hS (mem_univ i) F
  rw [(cells_all S).1, (cells_all S).2] at this
  simpa only [subset_univ, and_true, many] using this

/-- Those whose set misses a coalition. -/
theorem sum_missing (h1 : 1 ≤ h) {pl : ℕ → Finset ℕ} (hpl : ∀ z ∈ Icc 1 K.top, pl z ⊆ Icc 1 z) {S : Sets N T} {i : Fin N}
    (hS : i ∈ S.1) {U : Sets N (T - 1)} (hU : i ∉ U.1) (F : ℕ → ℕ → ℝ) :
    ∑ c ∈ {c ∈ K.copies N h | i ∈ c.2 ∧ #(c.1 ∩ S.1) ∈ pl #c.1} with Disjoint c.1 U.1, F #c.1 #(c.1 ∩ S.1) =
      ∑ z ∈ Icc 1 K.top, ∑ j ∈ pl z, inner N T h z j #(S.1 \ U.1) * F z j := by
  have := sum_places h1 hpl hS (mem_compl.2 hU) F
  rw [(cells_inner (one_le hS) S U).1, (cells_inner (one_le hS) S U).2] at this
  simpa only [filter_filter, subset_compl_iff_disjoint_right, inner] using this

/-- All copies whose set misses a coalition. -/
theorem sum_hidden (h1 : 1 ≤ h) (hT : 1 ≤ T) (hN : T ≤ N) (U : Sets N (T - 1)) (f : ℕ → ℝ) :
    ∑ c ∈ K.copies N h with Disjoint c.1 U.1, f #c.1 = ∑ z ∈ Icc 1 K.top, (N - T + 1).choose z * ω h z * f z := by
  rw [sum_finset_product _ {Z ∈ U.1ᶜ.powerset | #Z ∈ Icc 1 K.top} (windows h) fun c => by
    simp only [mem_filter, mem_copies, mem_powerset, subset_compl_iff_disjoint_right]; tauto,
    ← sum_fiberwise_of_maps_to (t := Icc 1 K.top) (g := card) fun Z hZ => (mem_filter.1 hZ).2]
  refine sum_congr rfl fun z hz => ?_
  rw [← card_compl_coalition hT hN U, ← card_powersetCard, mul_assoc, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr ?_ fun Z hZ => ?_
  · ext Z
    simp only [mem_filter, mem_powerset, mem_powersetCard]
    exact ⟨fun c => ⟨c.1.1, c.2⟩, fun c => ⟨⟨c.1, c.2 ▸ hz⟩, c.2⟩⟩
  · simp only [sum_const, card_windows h1, (mem_powersetCard.1 hZ).2, nsmul_eq_mul]

theorem gap_eq (h1 : 1 ≤ h) {S : Sets N T} {i : Fin N} (hS : i ∈ S.1) {U : Sets N (T - 1)} (hU : i ∉ U.1) :
    1 - #(S.1 \ U.1) * ∑ c ∈ K.read h S i with Disjoint c.1 U.1, K.γ #c.1 #(c.1 ∩ S.1) = K.gap N T h #(S.1 \ U.1) := by
  rw [Numbers.read, sum_missing h1 (fun _ => places_subset) hS hU, Numbers.gap]
  simp only [mul_comm]

theorem counts_holds : ClaimCounts := fun N T h K U S i h1 hi => by
  refine ⟨fun Z => ⟨card_windows h1 Z, fun _ => mem_windows, fun _ => card_holding h1⟩,
    ⟨level_mem (one_le hi) S U, fun _ => card_level (one_le hi) (le_parties S) U⟩, fun z hz j hj => ?_, gap_eq h1 hi, ?_⟩
  · have := card_place h1 hi (mem_univ i) hz (places_subset hz hj)
    rw [(cells_all S).1, (cells_all S).2] at this
    rw [many, ← this, Numbers.read, filter_filter]
    refine congrArg card (filter_congr fun c _ => ⟨fun c' => ⟨c'.1.1, subset_univ _, c'.2⟩, ?_⟩)
    rintro ⟨a, -, rfl, rfl⟩
    exact ⟨⟨a, hj⟩, rfl, rfl⟩
  · rw [sum_hidden h1 (one_le hi) (le_parties S) U fun z => 1 / K.α z]
    simp only [mul_one_div]

end LowerBounds.Looks
