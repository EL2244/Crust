import LowerBounds.Copies.Proof.RobustWalk
/-! # Long sessions and sessions of one round -/
noncomputable section
namespace LowerBounds.Copies
open Classical Finset

/-- The first session holds the top pool, so it ends at most one round in each block after the first. -/
theorem first_slow {P : Type} [DecidableEq P] {R M : ℕ} {L : Finset P} {H : ℕ → Finset P} {p : ℕ → P}
    (hL : ∀ k, p k ∈ L) (hH : ∀ j, p (j / M) ∈ H j) : ∀ n, (session R L H 0 (n + 1)).1 ≤ n / M ∧
      ((session R L H 0 (n + 1)).1 = n / M → p (n / M) ∈ (session R L H 0 (n + 1)).2)
  | 0 => by
    rcases stage_of_mem (R := R) (s := (0, L)) (hL (0 / M)) (hH 0) with ⟨h1, h2⟩ | ⟨_, _, h3⟩
    · exact ⟨by simp only [session, add_zero, h1]; exact Nat.zero_le _, fun _ => h2 (hL _)⟩
    · exact absurd (hL _) h3
  | n + 1 => by
    obtain ⟨i1, i2⟩ := first_slow hL hH n
    have hm : n / M ≤ (n + 1) / M := Nat.div_le_div_right (by omega)
    have st := stage_of_mem (R := R) (s := session R L H 0 (n + 1)) (hL ((n + 1) / M)) (hH (n + 1))
    rw [session, zero_add]
    rcases hm.eq_or_lt with he | hlt
    · rw [← he] at st ⊢
      rcases st with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · exact ⟨by omega, fun a => h2 (i2 (by omega))⟩
      · have := mt i2 h3
        exact ⟨by omega, fun _ => h2⟩
    · rcases st with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · exact ⟨by omega, fun a => by omega⟩
      · exact ⟨by omega, fun _ => h2⟩

theorem forces_radices (N f R r : ℕ) (rs : List ℕ) (rule) (h : Opens N f R rule) (h2 : ∀ x ∈ r :: rs, 2 ≤ x)
    (hj : rs.length < f) (hr : r + 2 * f ≤ N + 1) (hs : ((r :: rs).map (· - 1)).sum ≤ min R (N - f)) :
    Forces N f R (r :: rs).prod rule := by
  simp only [List.map_cons, List.sum_cons, List.forall_mem_cons, le_min_iff] at h2 hs
  have hL : N - f ≤ #(rule []) := (h (fun _ => ∅) (by simp) 0).1
  obtain ⟨A, hA, cA⟩ := exists_subset_card_eq (s := rule []) (n := f) (by omega)
  obtain ⟨T, hT, cT⟩ := exists_subset_card_eq (s := rule [] \ A) (n := r - 1) (by rw [card_sdiff_of_subset hA]; omega)
  obtain ⟨x, hx⟩ : A.Nonempty := card_pos.1 (by omega)
  have hT' : T ⊆ Aᶜ := fun y hy => mem_compl.2 (mem_sdiff.1 (hT hy)).2
  have hM : 0 < rs.prod := List.prod_pos fun y hy => by have := h2.2 y hy; omega
  obtain ⟨H0, w0⟩ := exists_walk R rs (A.erase x) (Aᶜ \ T) h2.2 (disjoint_compl_right.mono (erase_subset _ _) sdiff_subset)
    (by rw [card_erase_of_mem hx]; omega) (by rw [card_sdiff_of_subset hT', card_compl, Fintype.card_fin]; omega)
  obtain ⟨p, H, hp, hH, w⟩ := w0.level hx hT' (r := r) (by omega) disjoint_compl_right hM
  have hc : ∀ j, #(H j) = f := fun j => (w.card j).trans cA
  suffices live : ∀ i < (r :: rs).prod, (∀ k, k + 1 < i → (H k)ᶜ ⊆ listOf rule H (k + 1)) →
      ∀ k < i, (session R (listOf rule H k) H k (i - k)).1 < R from
    ⟨H, fun j => (hc j).le, fun i hi => live i hi fun k hk =>
      (list_forced h hc (w.start ▸ hA) live k (by omega)).2 k le_rfl⟩
  intro i hi prev k hk
  rw [List.prod_cons] at hi
  rcases k with _ | k
  · obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    have h3 := (first_slow (R := R) (L := listOf rule H 0) (fun k => by
      rcases mem_insert.1 (hp k) with h | h
      · exact h ▸ hA hx
      · exact (mem_sdiff.1 (hT h)).1) hH n).1
    refine h3.trans_lt ?_
    rcases rs with _ | ⟨r', rs⟩
    · simp at hi hs ⊢; omega
    · have : n / (r' :: rs).prod < r := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
      have := h2.2 r' (by simp)
      simp only [List.map_cons, List.sum_cons] at hs
      omega
  · have := w.slow (listOf rule H (k + 1)) H k (i - (k + 1)) (fun y hy => prev k hk
      (mem_compl.2 (mem_sdiff.1 hy).2)) (fun _ _ => subset_rfl) (by omega) (by omega)
    omega

theorem forces_pow (f R a m : ℕ) (rule) (h : Opens (3 * f + 1) f R rule) (ha : a = 1 ∨ a = 2) (hm : m ≤ f)
    (hR : m * a ≤ R) : Forces (3 * f + 1) f R ((a + 1) ^ m) rule := by
  rcases m with _ | m
  · exact ⟨fun _ => ∅, by simp, fun i hi k hk => by rw [pow_zero] at hi; omega⟩
  · have := forces_radices _ f R (a + 1) (List.replicate m (a + 1)) rule h
      (fun x hx => by rw [← List.replicate_succ, List.mem_replicate] at hx; omega) (by simpa using hm) (by omega)
      (by simp; rcases ha with rfl | rfl <;> omega)
    simpa [pow_succ'] using this

theorem longSessions : LongSessions :=
  ⟨forces_radices, fun f R rule h => ⟨forces_pow f R 1 _ rule h (by simp) (by omega) (by omega),
      forces_pow f R 2 _ rule h (by simp) (by omega) (by omega)⟩,
    fun rule h => forces_radices 25 8 12 2 [2, 2, 2, 3, 3, 3, 3] rule h (by simp) (by simp) (by simp) (by simp),
    fun rule h => forces_radices 25 8 19 3 [3, 3, 3, 3, 3, 3, 4] rule h (by simp) (by simp) (by simp) (by simp)⟩

/-- While no round has ended in a session of one round, the parties that owe an answer only become fewer. -/
theorem one_round {P : Type} [DecidableEq P] {L : Finset P} {H : ℕ → Finset P} {i : ℕ} : ∀ n,
    (session 1 L H i (n + 1)).1 < 1 → (session 1 L H i (n + 1)).2.Nonempty ∧
      ∀ m ≤ n + 1, (session 1 L H i (n + 1)).2 ⊆ (session 1 L H i m).2 := by
  have st : ∀ n, (session 1 L H i (n + 1)).1 < 1 → (session 1 L H i n).1 < 1 ∧ (session 1 L H i (n + 1)).2.Nonempty ∧
      (session 1 L H i (n + 1)).2 ⊆ (session 1 L H i n).2 := fun n h => by
    rw [session, stage] at h ⊢
    split_ifs at h ⊢ with h1 h2
    · exact ⟨h, h1, inter_subset_left⟩
    · simp at h
    · simp at h
  intro n
  induction n with
  | zero => exact fun h => ⟨(st 0 h).2.1, fun m hm => by
      rcases hm.eq_or_lt with rfl | hm
      · exact subset_rfl
      · obtain rfl : m = 0 := by omega
        exact (st 0 h).2.2⟩
  | succ n ih => exact fun h => ⟨(st _ h).2.1, fun m hm => by
      rcases hm.eq_or_lt with rfl | hm
      · exact subset_rfl
      · exact (st _ h).2.2.trans ((ih (st _ h).1).2 m (by omega))⟩

theorem oneRoundSessions : OneRoundSessions := by
  rintro N f (_ | _ | i) rule h ⟨H, hH, hF⟩
  · omega
  · omega
  let W : ℕ → Finset (Fin N) := fun k => (session 1 (listOf rule H k) H k (i + 1 - k)).2
  have hW : ∀ k < i + 1, (W k).Nonempty ∧ W k ⊆ H i ∧
      ∀ m ≤ i + 1 - k, W k ⊆ (session 1 (listOf rule H k) H k m).2 := fun k hk => by
    have h1 := hF (i + 1) (by omega) k hk
    have e : i + 1 - k = i - k + 1 := by omega
    simp only [W, e] at h1 ⊢
    have := owes_sub (R := 1) (L := listOf rule H k) H k (i - k)
    rw [show k + (i - k) = i by omega] at this
    exact ⟨(one_round _ h1).1, this, (one_round _ h1).2⟩
  have key : ∀ k k', k < k' → k' < i + 1 → Disjoint (W k) (W k') := fun k k' h1 h2 =>
    ((h H hH k').2 k h1 (hF k' (by omega) k h1)).symm.mono ((hW k (by omega)).2.2 _ (by omega)) ((hW k' h2).2.2 0 (by omega))
  have h1 : ∑ k ∈ range (i + 1), #(W k) ≤ #(H i) := by
    rw [← card_biUnion]
    · exact card_le_card (biUnion_subset.2 fun k hk => (hW k (mem_range.1 hk)).2.1)
    · intro k hk k' hk' hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact key k k' h (by simpa using hk')
      · exact (key k' k h (by simpa using hk)).symm
  have h2 := card_nsmul_le_sum (range (i + 1)) (fun k => #(W k)) 1 fun k hk => card_pos.2 (hW k (mem_range.1 hk)).1
  have := hH i
  simp only [card_range, smul_eq_mul, mul_one] at h2
  omega
end LowerBounds.Copies
