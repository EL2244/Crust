import Faest.Proof.Params
/-! Ancestors, hidden and revealed nodes. -/
namespace Faest
namespace Ctx

theorem isAnc_iff (a b : Nat) :
    isAnc a b = true ↔ b = a ∨ (a < b ∧ isAnc a ((b - 1) / 2) = true) := by
  rw [isAnc]
  by_cases h1 : b = a
  · simp [h1]
  · by_cases h2 : b < a
    · simp [h1, h2]; omega
    · simp [h1, h2]; omega

theorem isAnc_refl (a : Nat) : isAnc a a = true := (isAnc_iff a a).2 (.inl rfl)

theorem isAnc_le {a b : Nat} (h : isAnc a b = true) : a ≤ b := by
  rcases (isAnc_iff a b).1 h with h | h <;> omega

theorem isAnc_zero (b : Nat) : isAnc 0 b = true := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    by_cases h : b = 0
    · subst h; exact isAnc_refl 0
    · exact (isAnc_iff 0 b).2 (.inr ⟨by omega, ih _ (by omega)⟩)

theorem isAnc_trans {a b c : Nat} (h1 : isAnc a b = true) (h2 : isAnc b c = true) :
    isAnc a c = true := by
  induction c using Nat.strongRecOn with
  | _ c ih =>
    rcases (isAnc_iff b c).1 h2 with h | h
    · exact h ▸ h1
    · have := isAnc_le h1
      exact (isAnc_iff a c).2 (.inr ⟨by omega, ih _ (by omega) h.2⟩)

theorem isAnc_parent_self (b : Nat) : isAnc ((b - 1) / 2) b = true := by
  by_cases h : b = 0
  · subst h; exact isAnc_refl 0
  · exact (isAnc_iff _ b).2 (.inr ⟨by omega, isAnc_refl _⟩)

theorem isAnc_child {a b : Nat} (h : isAnc a b = true) (hne : b ≠ a) :
    isAnc (2 * a + 1) b = true ∨ isAnc (2 * a + 2) b = true := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    rcases (isAnc_iff a b).1 h with h' | h'
    · exact absurd h' hne
    · by_cases hp : (b - 1) / 2 = a
      · have : b = 2 * a + 1 ∨ b = 2 * a + 2 := by omega
        rcases this with e | e
        · exact .inl (e ▸ isAnc_refl _)
        · exact .inr (e ▸ isAnc_refl _)
      · rcases ih _ (by omega) h'.2 hp with g | g
        · exact .inl (isAnc_trans g (isAnc_parent_self b))
        · exact .inr (isAnc_trans g (isAnc_parent_self b))

variable {C : Ctx}

theorem hidden_iff (δ : C.Chal) (α : Nat) : C.hidden δ α = true ↔
    ∃ i, i < C.P.tau ∧ isAnc α (C.P.pos i (C.idx δ i)) = true := by
  simp [hidden]

theorem hidden_of_isAnc {δ : C.Chal} {a b : Nat} (h : isAnc a b = true)
    (hb : C.hidden δ b = true) : C.hidden δ a = true := by
  obtain ⟨i, hi, h2⟩ := (hidden_iff δ b).1 hb
  exact (hidden_iff δ a).2 ⟨i, hi, isAnc_trans h h2⟩

theorem hidden_parent {δ : C.Chal} {b : Nat} (hb : C.hidden δ b = true) :
    C.hidden δ ((b - 1) / 2) = true := hidden_of_isAnc (isAnc_parent_self b) hb

theorem hidden_child {δ : C.Chal} {a : Nat} (ha : a < C.P.L - 1) (h : C.hidden δ a = true) :
    C.hidden δ (2 * a + 1) = true ∨ C.hidden δ (2 * a + 2) = true := by
  obtain ⟨i, hi, h2⟩ := (hidden_iff δ a).1 h
  have := C.P.pos_ge i (C.idx δ i)
  rcases isAnc_child h2 (by omega) with g | g
  · exact .inl ((hidden_iff δ _).2 ⟨i, hi, g⟩)
  · exact .inr ((hidden_iff δ _).2 ⟨i, hi, g⟩)

theorem hidden_internal (δ : C.Chal) {a : Nat} (ha : a < C.P.L - 1) :
    C.hidden δ a = (C.hidden δ (2 * a + 1) || C.hidden δ (2 * a + 2)) := by
  rw [Bool.eq_iff_iff, Bool.or_eq_true]
  refine ⟨hidden_child ha, fun h => ?_⟩
  rcases h with h | h
  · have := hidden_parent h; rwa [show (2 * a + 1 - 1) / 2 = a by omega] at this
  · have := hidden_parent h; rwa [show (2 * a + 2 - 1) / 2 = a by omega] at this

theorem mem_revealed (δ : C.Chal) (α : Nat) : α ∈ C.revealed δ ↔
    0 < α ∧ α < 2 * C.P.L - 1 ∧ C.hidden δ α = false ∧ C.hidden δ ((α - 1) / 2) = true := by
  simp only [revealed, List.mem_filterMap, List.mem_reverse, List.mem_range]
  constructor
  · rintro ⟨i, hi, h⟩
    have hint := hidden_internal δ hi
    cases h1 : C.hidden δ (2 * i + 1) <;> cases h2 : C.hidden δ (2 * i + 2) <;>
      simp [h1, h2] at h hint <;> subst h
    · refine ⟨by omega, by omega, h1, ?_⟩
      rwa [show (2 * i + 1 - 1) / 2 = i by omega]
    · refine ⟨by omega, by omega, h2, ?_⟩
      rwa [show (2 * i + 1 + 1 - 1) / 2 = i by omega]
  · rintro ⟨h0, h1, h2, h3⟩
    have hi : (α - 1) / 2 < C.P.L - 1 := by omega
    refine ⟨(α - 1) / 2, hi, ?_⟩
    have hint := hidden_internal δ hi
    rw [h3] at hint
    generalize hq : (α - 1) / 2 = i at *
    have : α = 2 * i + 1 ∨ α = 2 * i + 2 := by omega
    rcases this with e | e <;> subst e
    · rw [h2] at hint ⊢; simp at hint; simp [hint]
    · rw [h2] at hint ⊢; simp at hint; simp [hint]

theorem revealed_nodup (δ : C.Chal) : (C.revealed δ).Nodup := by
  unfold revealed
  refine List.Pairwise.filterMap _ (R := (· ≠ ·)) ?_ ?_
  · intro a a' hne b hb b' hb' e
    subst e
    split at hb <;> split at hb' <;> simp at hb hb'
    have := Bool.toNat_le (C.hidden δ (2 * a + 1))
    have := Bool.toNat_le (C.hidden δ (2 * a' + 1))
    omega
  · exact List.pairwise_reverse.2 (List.nodup_range.imp Ne.symm)

variable (hP : ParamsOK C.P)
include hP

theorem hidden_zero (δ : C.Chal) : C.hidden δ 0 = true :=
  (hidden_iff δ 0).2 ⟨0, Params.tau_pos hP, isAnc_zero _⟩

theorem hidden_lt {δ : C.Chal} {α : Nat} (h : C.hidden δ α = true) : α < 2 * C.P.L - 1 := by
  obtain ⟨i, hi, h2⟩ := (hidden_iff δ α).1 h
  have := isAnc_le h2
  have := Params.pos_lt hP hi (idx_lt δ i)
  omega

theorem hidden_leaf_iff (δ : C.Chal) {α : Nat} (hα : C.P.L - 1 ≤ α) :
    C.hidden δ α = true ↔ ∃ i, i < C.P.tau ∧ α = C.P.pos i (C.idx δ i) := by
  rw [hidden_iff]
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨i, hi, Classical.byContradiction fun hne => ?_⟩
    have := Params.pos_lt hP hi (idx_lt δ i)
    rcases isAnc_child h (Ne.symm hne) with g | g <;> have := isAnc_le g <;> omega
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, isAnc_refl _⟩

theorem hidden_pos_iff (δ : C.Chal) {i j : Nat} (hi : i < C.P.tau) (hj : j < C.P.N i) :
    C.hidden δ (C.P.pos i j) = true ↔ j = C.idx δ i := by
  rw [hidden_leaf_iff hP δ (C.P.pos_ge i j)]
  constructor
  · rintro ⟨i', hi', h⟩
    obtain ⟨rfl, e⟩ := Params.pos_inj hP hi hj hi' (idx_lt δ i') h
    exact e
  · rintro rfl; exact ⟨i, hi, rfl⟩

theorem exists_revealed_anc (δ : C.Chal) {α : Nat} (hα : α < 2 * C.P.L - 1)
    (h : C.hidden δ α = false) : ∃ β ∈ C.revealed δ, isAnc β α = true := by
  induction α using Nat.strongRecOn with
  | _ α ih =>
    have h0 : α ≠ 0 := by rintro rfl; rw [hidden_zero hP] at h; cases h
    cases hp : C.hidden δ ((α - 1) / 2)
    · obtain ⟨β, hb, ha⟩ := ih _ (by omega) (by omega) hp
      exact ⟨β, hb, isAnc_trans ha (isAnc_parent_self α)⟩
    · exact ⟨α, (mem_revealed δ α).2 ⟨by omega, hα, h, hp⟩, isAnc_refl _⟩

/-! ## Counting -/

omit hP in
private theorem count_children (p : Nat → Bool) (n : Nat) :
    (List.range (2 * n + 1)).countP p = (p 0).toNat +
      ((List.range n).map fun i => (p (2 * i + 1)).toNat + (p (2 * i + 2)).toNat).sum := by
  induction n with
  | zero => cases h : p 0 <;> simp [h]
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega, List.range_succ, List.range_succ,
      List.countP_append, List.countP_append, ih, List.range_succ (n := n), List.map_append,
      List.sum_append]
    cases h1 : p (2 * n + 1) <;> cases h2 : p (2 * n + 2) <;> simp [h1, h2] <;> omega

omit hP in
private theorem count_internal (δ : C.Chal) (n : Nat) (hn : n ≤ C.P.L - 1) :
    ((List.range n).map fun i =>
        (C.hidden δ (2 * i + 1)).toNat + (C.hidden δ (2 * i + 2)).toNat).sum +
      ((List.range n).reverse.filterMap fun i =>
        if C.hidden δ (2 * i + 1) != C.hidden δ (2 * i + 2) then
          some (2 * i + 1 + (C.hidden δ (2 * i + 1)).toNat) else none).length =
      2 * (List.range n).countP (C.hidden δ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := ih (by omega)
    have hi := hidden_internal δ (show n < C.P.L - 1 by omega)
    rw [List.range_succ, List.map_append, List.sum_append, List.reverse_append, List.countP_append,
      List.filterMap_append, List.length_append]
    generalize (List.filterMap _ (List.range n).reverse).length = r at *
    cases h1 : C.hidden δ (2 * n + 1) <;> cases h2 : C.hidden δ (2 * n + 2) <;>
      simp [h1, h2] at hi <;> simp [h1, h2, hi] <;> omega

private theorem count_leaves (δ : C.Chal) :
    (List.range' (C.P.L - 1) C.P.L).countP (C.hidden δ) = C.P.tau := by
  have hL := Params.L_ge hP
  have ht := hP.tau_ge
  rw [List.countP_eq_length_filter]
  have : ((List.range' (C.P.L - 1) C.P.L).filter (C.hidden δ)).Perm
      ((List.range C.P.tau).map fun i => C.P.pos i (C.idx δ i)) := by
    rw [List.perm_ext_iff_of_nodup (List.Pairwise.filter _ List.nodup_range')]
    · intro a
      simp only [List.mem_filter, List.mem_range'_1, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨i, hi, e⟩ := (hidden_leaf_iff hP δ h1.1).1 h2
        exact ⟨i, hi, e.symm⟩
      · rintro ⟨i, hi, rfl⟩
        have := Params.pos_lt hP hi (idx_lt δ i)
        have := C.P.pos_ge i (C.idx δ i)
        exact ⟨by omega, (hidden_pos_iff hP δ hi (idx_lt δ i)).2 rfl⟩
    · rw [List.Nodup, List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro a b ha hb hne e
      exact hne (Params.pos_inj hP (List.mem_range.1 ha) (idx_lt δ a) (List.mem_range.1 hb)
        (idx_lt δ b) e).1
  simpa using this.length_eq

/-- `n_h + 1 = |revealed| + 2τ` -/
theorem count_hidden (δ : C.Chal) :
    (List.range (2 * C.P.L - 1)).countP (C.hidden δ) + 1 = (C.revealed δ).length + 2 * C.P.tau := by
  have hL := Params.L_ge hP
  have ht := hP.tau_ge
  have h1 := count_children (C.hidden δ) (C.P.L - 1)
  have h2 := count_internal δ (C.P.L - 1) (Nat.le_refl _)
  have h3 := count_leaves hP δ
  have h4 : List.range (2 * C.P.L - 1) = List.range (C.P.L - 1) ++ List.range' (C.P.L - 1) C.P.L := by
    rw [show 2 * C.P.L - 1 = (C.P.L - 1) + C.P.L by omega, List.range_eq_range', List.range_eq_range',
      ← List.range'_append_1]; simp
  rw [show 2 * (C.P.L - 1) + 1 = 2 * C.P.L - 1 by omega, hidden_zero hP] at h1
  have h5 := congrArg (List.countP (C.hidden δ)) h4
  rw [List.countP_append, h3] at h5
  unfold revealed
  simp only [Bool.toNat_true] at h1
  omega

theorem admissible_iff (ch3 : C.Key) : C.admissible ch3 = true ↔
    C.grindOk ch3 = true ∧ (C.revealed (ch3.setWidth C.P.nD)).length ≤ C.P.Topen := by
  unfold admissible
  rw [Bool.and_eq_true, decide_eq_true_eq, count_hidden hP]
  exact and_congr_right fun _ => by omega

end Ctx
end Faest
