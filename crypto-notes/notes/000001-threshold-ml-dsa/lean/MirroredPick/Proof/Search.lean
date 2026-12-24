import MirroredPick.Statement.Mirror
/-! # The search over levels, on fixed verdicts -/
noncomputable section
namespace MirroredPick
open Classical Finset

variable {above above' : ℕ → Bool} {lo part w k : ℕ} {next next' : ℕ → Run}

theorem level_cases (above : ℕ → Bool) (lo part w : ℕ) (next : ℕ → Run) :
    (level above lo part w next).1 = .refused ∨ ∃ j ≤ w, (∀ i ∈ Icc 1 w, above (lo + i * part) = decide (i ≤ j)) ∧
      (level above lo part w next).1 = (next j).1 := by
  unfold level
  simp only
  split_ifs with h
  · exact .inr ⟨_, (card_filter_le _ _).trans (by simp), h, rfl⟩
  · exact .inl rfl

theorem level_of_pattern {j : ℕ} (hj : j ≤ w) (h : ∀ i ∈ Icc 1 w, above (lo + i * part) = decide (i ≤ j)) :
    (level above lo part w next).1 = (next j).1 := by
  have e : #{i ∈ Icc 1 w | above (lo + i * part)} = j := by
    have : ({i ∈ Icc 1 w | above (lo + i * part)} : Finset ℕ) = Icc 1 j := by
      ext i
      rw [mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        rw [h i h1, decide_eq_true_eq] at h2
        exact mem_Icc.2 ⟨(mem_Icc.1 h1).1, h2⟩
      · intro h1
        have h2 : i ∈ Icc 1 w := mem_Icc.2 ⟨(mem_Icc.1 h1).1, (mem_Icc.1 h1).2.trans hj⟩
        exact ⟨h2, by rw [h i h2, decide_eq_true_eq]; exact (mem_Icc.1 h1).2⟩
    rw [this]; simp
  unfold level
  simp only [e]
  rw [if_pos h]

theorem level_congr (h : ∀ i ∈ Icc 1 w, above (lo + i * part) = above' (lo + i * part)) (hn : ∀ j ≤ w, next j = next' j) :
    level above lo part w next = level above' lo part w next' := by
  have e : ({i ∈ Icc 1 w | above (lo + i * part)} : Finset ℕ) = {i ∈ Icc 1 w | above' (lo + i * part)} :=
    filter_congr fun i hi => by rw [h i hi]
  have l : (List.range' 1 w).map (fun i => (lo + i * part, above (lo + i * part))) =
      (List.range' 1 w).map fun i => (lo + i * part, above' (lo + i * part)) :=
    List.map_congr_left fun i hi => by rw [h i (by rw [List.mem_range'_1] at hi; rw [mem_Icc]; omega)]
  have c : (∀ i ∈ Icc 1 w, above (lo + i * part) = decide (i ≤ #{i ∈ Icc 1 w | above' (lo + i * part)})) ↔
      ∀ i ∈ Icc 1 w, above' (lo + i * part) = decide (i ≤ #{i ∈ Icc 1 w | above' (lo + i * part)}) :=
    forall₂_congr fun i hi => by rw [h i hi]
  unfold level
  simp only [e, l, c]
  rw [hn _ ((card_filter_le _ _).trans (by simp))]
  congr

theorem prod_pos {bs : List ℕ} (hb : ∀ b ∈ bs, 2 ≤ b) : 0 < bs.prod :=
  List.prod_pos fun b h => by have := hb b h; omega

theorem later_pass : ∀ {bs : List ℕ} {lo : ℕ}, (∀ b ∈ bs, 2 ≤ b) → (later above bs lo).1 ≠ .high ∧
    ((later above bs lo).1 = .pass k → lo < k ∧ k ≤ lo + bs.prod ∧ (k = lo + 1 ∨ above (k - 1) = true) ∧
      (k = lo + bs.prod ∨ above k = false))
  | [], lo, _ => by
    refine ⟨by simp [later], fun h => ?_⟩
    obtain rfl : lo + 1 = k := by simpa [later] using h
    simp
  | b :: bs, lo, hb => by
    have b2 := hb b (by simp)
    have hbs : ∀ b ∈ bs, 2 ≤ b := fun x hx => hb x (by simp [hx])
    unfold later
    rcases level_cases above lo bs.prod (b - 1) (fun j => later above bs (lo + j * bs.prod)) with h | ⟨j, hj, pat, h⟩
    · rw [h]; simp
    rw [h]
    obtain ⟨i1, i2⟩ := later_pass (bs := bs) (lo := lo + j * bs.prod) hbs
    refine ⟨i1, fun e => ?_⟩
    obtain ⟨a1, a2, a3, a4⟩ := i2 e
    have m : j * bs.prod + bs.prod ≤ b * bs.prod := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    rw [List.prod_cons]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rcases a3 with a3 | a3
      · rcases Nat.eq_zero_or_pos j with rfl | j0
        · left; omega
        · right
          rw [a3, Nat.add_sub_cancel, pat j (mem_Icc.2 ⟨j0, hj⟩)]; simp
      · exact .inr a3
    · rcases a4 with a4 | a4
      · by_cases e : j + 1 = b
        · left; rw [a4, ← e]; ring
        · right
          rw [a4, add_assoc, ← Nat.succ_mul, pat (j + 1) (mem_Icc.2 ⟨by omega, by omega⟩)]; simp
      · exact .inr a4

theorem later_congr {K : ℕ} (h : ∀ i ∈ Icc 1 K, above i = above' i) : ∀ {bs : List ℕ} {lo : ℕ}, (∀ b ∈ bs, 2 ≤ b) →
    lo + bs.prod ≤ K → later above bs lo = later above' bs lo
  | [], _, _, _ => rfl
  | b :: bs, lo, hb, hK => by
    have b2 := hb b (by simp)
    have hbs : ∀ b ∈ bs, 2 ≤ b := fun x hx => hb x (by simp [hx])
    have p0 := prod_pos hbs
    rw [List.prod_cons] at hK
    have m (j : ℕ) (hj : j ≤ b - 1) : j * bs.prod + bs.prod ≤ b * bs.prod := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    unfold later
    refine level_congr (fun i hi => h _ ?_) fun j hj => later_congr h hbs (by have := m j hj; omega)
    have := m i (mem_Icc.1 hi).2
    have := Nat.mul_pos (mem_Icc.1 hi).1 p0
    rw [mem_Icc]; omega

theorem pattern (p0 : 0 < part) (h : lo < k) (i : ℕ) :
    decide (lo + i * part < k) = decide (i ≤ (k - 1 - lo) / part) := by
  rw [decide_eq_decide, Nat.le_div_iff_mul_le p0]; omega

theorem later_ordered : ∀ {bs : List ℕ} {lo : ℕ}, (∀ b ∈ bs, 2 ≤ b) → lo < k → k ≤ lo + bs.prod →
    (later (· < k) bs lo).1 = .pass k
  | [], lo, _, h1, h2 => by
    obtain rfl : k = lo + 1 := by simp at h2; omega
    rfl
  | b :: bs, lo, hb, h1, h2 => by
    have b2 := hb b (by simp)
    have hbs : ∀ b ∈ bs, 2 ≤ b := fun x hx => hb x (by simp [hx])
    have p0 := prod_pos hbs
    rw [List.prod_cons] at h2
    have hj : (k - 1 - lo) / bs.prod < b := by rw [Nat.div_lt_iff_lt_mul p0]; omega
    have d1 := Nat.div_mul_le_self (k - 1 - lo) bs.prod
    have d2 := Nat.lt_div_mul_add (a := k - 1 - lo) p0
    unfold later
    rw [level_of_pattern (j := (k - 1 - lo) / bs.prod) (by omega) fun i _ => pattern p0 h1 i]
    exact later_ordered hbs (by omega) (by omega)

variable {b₁ : ℕ} {bs : List ℕ}

theorem search_high (h1 : 1 ≤ b₁) (hb : ∀ b ∈ bs, 2 ≤ b) (h : (search b₁ bs above).1 = .high) :
    above (b₁ * bs.prod) = true := by
  unfold search at h
  rcases level_cases above 0 bs.prod b₁ _ with e | ⟨j, hj, pat, e⟩ <;> rw [e] at h
  · cases h
  split_ifs at h with c
  · have := pat b₁ (mem_Icc.2 ⟨h1, le_rfl⟩)
    rw [zero_add] at this
    rw [this, c]; simp
  · exact absurd h (later_pass (k := 0) hb).1

theorem search_pass (hb : ∀ b ∈ bs, 2 ≤ b) (h : (search b₁ bs above).1 = .pass k) :
    k ∈ Icc 1 (b₁ * bs.prod) ∧ (k = 1 ∨ above (k - 1) = true) ∧ above k = false := by
  unfold search at h
  rcases level_cases above 0 bs.prod b₁ _ with e | ⟨j, hj, pat, e⟩ <;> rw [e] at h
  · cases h
  split_ifs at h with c
  obtain ⟨a1, a2, a3, a4⟩ := (later_pass hb).2 h
  have m : j * bs.prod + bs.prod ≤ b₁ * bs.prod := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  simp only [zero_add] at pat
  refine ⟨mem_Icc.2 ⟨by omega, by omega⟩, ?_, ?_⟩
  · rcases a3 with a3 | a3
    · rcases Nat.eq_zero_or_pos j with rfl | j0
      · left; omega
      · right
        rw [a3, Nat.add_sub_cancel, pat j (mem_Icc.2 ⟨j0, hj⟩)]; simp
    · exact .inr a3
  · rcases a4 with a4 | a4
    · rw [a4, ← Nat.succ_mul, pat (j + 1) (mem_Icc.2 ⟨by omega, by omega⟩)]; simp
    · exact a4

theorem search_congr (hb : ∀ b ∈ bs, 2 ≤ b) (h : ∀ i ∈ Icc 1 (b₁ * bs.prod), above i = above' i) :
    search b₁ bs above = search b₁ bs above' := by
  have p0 := prod_pos hb
  unfold search
  refine level_congr (fun i hi => h _ ?_) fun j hj => ?_
  · have := Nat.mul_le_mul_right bs.prod (mem_Icc.1 hi).2
    have := Nat.mul_pos (mem_Icc.1 hi).1 p0
    rw [mem_Icc]; omega
  · split_ifs with c
    · rfl
    · refine later_congr h hb ?_
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)

theorem search_ordered (hb : ∀ b ∈ bs, 2 ≤ b) (hk : k ∈ Icc 1 (b₁ * bs.prod)) : (search b₁ bs (· < k)).1 = .pass k := by
  have p0 := prod_pos hb
  obtain ⟨k1, k2⟩ := mem_Icc.1 hk
  have hj : (k - 1 - 0) / bs.prod < b₁ := by rw [Nat.div_lt_iff_lt_mul p0]; omega
  have d1 := Nat.div_mul_le_self (k - 1 - 0) bs.prod
  have d2 := Nat.lt_div_mul_add (a := k - 1 - 0) p0
  unfold search
  rw [level_of_pattern (j := (k - 1 - 0) / bs.prod) hj.le fun i _ => pattern p0 k1 i, if_neg hj.ne]
  exact later_ordered hb (by omega) (by omega)

theorem search_all : (search b₁ bs (· < b₁ * bs.prod + 1)).1 = .high := by
  unfold search
  rw [level_of_pattern (j := b₁) le_rfl fun i hi => ?_, if_pos rfl]
  have := Nat.mul_le_mul_right bs.prod (mem_Icc.1 hi).2
  rw [decide_eq_decide]
  exact ⟨fun _ => (mem_Icc.1 hi).2, fun _ => by omega⟩

end MirroredPick
