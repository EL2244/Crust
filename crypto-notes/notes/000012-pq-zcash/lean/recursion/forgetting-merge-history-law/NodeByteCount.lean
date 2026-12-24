import Mathlib
/-! Nodes per leaf (Lemma 12), and the folding policy of the reference merge. -/
namespace NodeByteCount
/-- Hist ρ ρ' n N a l: a tree script with n leaves (repeated and cut leaves counted) and N nodes made,
ending with a node items and l raw leaves. A fold takes inputs of weight at least ρ + ρ'. -/
inductive Hist (ρ ρ' : ℝ) : ℕ → ℕ → ℕ → ℕ → Prop
  | leaf : Hist ρ ρ' 1 0 0 1
  | union {n N a l n' N' a' l'} : Hist ρ ρ' n N a l → Hist ρ ρ' n' N' a' l' →
      Hist ρ ρ' (n + n') (N + N') (a + a') (l + l')
  | fold {n N a l} (fa fl : ℕ) : Hist ρ ρ' n N (a + fa) (l + fl) → ρ + ρ' ≤ ρ' * fa + fl →
      Hist ρ ρ' n (N + 1) (a + 1) l
  | cut {n N a l} (ca cl : ℕ) : Hist ρ ρ' n N (a + ca) (l + cl) → Hist ρ ρ' n N a l
theorem potential {ρ ρ' : ℝ} (h0 : 0 ≤ ρ') {n N a l} (h : Hist ρ ρ' n N a l) :
    ρ * N + ρ' * a + l ≤ n := by
  induction h with
  | leaf => simp
  | union _ _ i1 i2 => push_cast; linarith
  | fold fa fl _ h ih => push_cast at ih ⊢; linarith
  | cut ca cl _ ih =>
    push_cast at ih
    have := mul_nonneg h0 (Nat.cast_nonneg (α := ℝ) ca)
    have := Nat.cast_nonneg (α := ℝ) cl
    linarith
/-- Lemma 12 -/
theorem nodes_le {ρ ρ' : ℝ} (h1 : 0 < ρ) (h0 : 0 ≤ ρ') {n N a l} (h : Hist ρ ρ' n N a l) : (N : ℝ) ≤ n / ρ := by
  have := potential h0 h
  have := mul_nonneg h0 (Nat.cast_nonneg (α := ℝ) a)
  have := Nat.cast_nonneg (α := ℝ) l
  rw [le_div_iff₀ h1]; linarith

/-- an object holds one node and up to three raw leaves, or up to seven raw leaves -/
def Valid (a l : ℕ) : Prop := (a ≤ 1 ∧ l ≤ 3) ∨ (a = 0 ∧ l ≤ 7)
instance (a l : ℕ) : Decidable (Valid a l) := by unfold Valid; infer_instance
/-- The policy: merge two valid objects, and fold only if the union is not valid. A fold has weight at least 8,
counting 4 for a node, and fits in 22 columns, of which a node fills 6.5 and a leaf 2. -/
inductive Pol : ℕ → ℕ → ℕ → ℕ → Prop
  | leaf : Pol 1 0 0 1
  | lazy {n N a l n' N' a' l'} : Pol n N a l → Pol n' N' a' l' → Valid (a + a') (l + l') →
      Pol (n + n') (N + N') (a + a') (l + l')
  | fold {n N a l n' N' a' l'} (fa fl ra rl) : Pol n N a l → Pol n' N' a' l' →
      ¬ Valid (a + a') (l + l') → a + a' = ra + fa → l + l' = rl + fl → 8 ≤ 4 * fa + fl →
      13 * fa + 4 * fl ≤ 44 → Valid (ra + 1) rl → Pol (n + n') (N + N' + 1) (ra + 1) rl
/-- the policy falls under Lemma 12 with both weights 4 -/
theorem Pol.hist {n N a l} (h : Pol n N a l) : Hist 4 4 n N a l ∧ Valid a l := by
  induction h with
  | leaf => exact ⟨.leaf, by decide⟩
  | lazy _ _ hv i1 i2 => exact ⟨i1.1.union i2.1, hv⟩
  | fold fa fl ra rl _ _ _ h1 h2 h3 _ hv i1 i2 =>
    refine ⟨Hist.fold fa fl (h1 ▸ h2 ▸ i1.1.union i2.1) ?_, hv⟩
    have : (8 : ℝ) ≤ 4 * fa + fl := by exact_mod_cast h3
    linarith
/-- the policy can merge any two of its objects -/
theorem Pol.merge {n N a l n' N' a' l'} (h : Pol n N a l) (h' : Pol n' N' a' l') :
    ∃ N'' a'' l'', Pol (n + n') N'' a'' l'' := by
  by_cases hv : Valid (a + a') (l + l')
  · exact ⟨_, _, _, h.lazy h' hv⟩
  have h1 := h.hist.2
  have h2 := h'.hist.2
  refine ⟨_, _, _, .fold (a + a') (min (l + l') ((44 - 13 * (a + a')) / 4)) 0
    (l + l' - min (l + l') ((44 - 13 * (a + a')) / 4)) h h' hv ?_ ?_ ?_ ?_ ?_⟩ <;>
    unfold Valid at * <;> omega
/-- on a chain, N + 1 nodes from 4(N + 1) + 4 leaves -/
theorem tight (N : ℕ) : Pol (4 * (N + 1) + 4) (N + 1) 1 0 := by
  have l1 := Pol.leaf
  induction N with
  | zero =>
    have l2 := l1.lazy l1 (by decide)
    have l3 := l2.lazy l1 (by decide)
    have l4 := l3.lazy l1 (by decide)
    have l5 := l4.lazy l1 (by decide)
    have l6 := l5.lazy l1 (by decide)
    have l7 := l6.lazy l1 (by decide)
    exact Pol.fold 0 8 0 0 l7 l1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  | succ N ih =>
    have m1 := ih.lazy l1 (by decide)
    have m2 := m1.lazy l1 (by decide)
    have m3 := m2.lazy l1 (by decide)
    have := Pol.fold 1 4 0 0 m3 l1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact this
end NodeByteCount
#print axioms NodeByteCount.nodes_le
#print axioms NodeByteCount.Pol.hist
#print axioms NodeByteCount.Pol.merge
#print axioms NodeByteCount.tight
