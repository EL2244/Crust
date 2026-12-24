import Quantum.Proof.WalkCollide
/-! # Sums over the first classical calls of a run -/
noncomputable section
open Classical Finset
namespace Common.Walk
open Compressed
variable {C V B : Type} [Fintype C] [Fintype V] [Nonempty V] [Fintype B] {op : C → Prop}
variable {φ φ' : DB C V → C → St B C V → ℝ}

omit [Nonempty V] [Fintype C] [Fintype B] in
theorem total_le (h : ∀ Rc j Ψ, φ Rc j Ψ ≤ φ' Rc j Ψ) (t : Run B C V) : ∀ Ψ Rc, t.total φ Ψ Rc ≤ t.total φ' Ψ Rc := by
  induction t with
  | stop => intro Ψ Rc; exact le_rfl
  | call j next ih =>
    intro Ψ Rc
    refine add_le_add ?_ (sum_le_sum fun v _ => ih v _ _)
    split_ifs
    · exact h _ _ _
    · exact le_rfl
  | step r k m f next ih => intro Ψ Rc; exact sum_le_sum fun o _ => ih o _ _
omit [Nonempty V] [Fintype C] [Fintype B] in
theorem total_lin (a : ℝ) (t : Run B C V) : ∀ Ψ Rc,
    t.total (fun Rc j Ψ => φ Rc j Ψ + a * φ' Rc j Ψ) Ψ Rc = t.total φ Ψ Rc + a * t.total φ' Ψ Rc := by
  induction t with
  | stop => intro Ψ Rc; simp [Run.total]
  | call j next ih =>
    intro Ψ Rc
    simp only [Run.total, ih, sum_add_distrib, ← mul_sum]
    split_ifs <;> ring
  | step r k m f next ih => intro Ψ Rc; simp only [Run.total, ih, sum_add_distrib, ← mul_sum]
omit [Nonempty V] [Fintype C] [Fintype B] in
theorem total_cs (h0 : ∀ Rc j Ψ, 0 ≤ φ Rc j Ψ) (h1 : ∀ Rc j Ψ, 0 ≤ φ' Rc j Ψ) (t : Run B C V) : ∀ Ψ Rc,
    t.total (fun Rc j Ψ => √(φ Rc j Ψ * φ' Rc j Ψ)) Ψ Rc ≤ √(t.total φ Ψ Rc * t.total φ' Ψ Rc) := by
  induction t with
  | stop => intro Ψ Rc; exact Real.sqrt_nonneg _
  | call j next ih =>
    intro Ψ Rc
    have h2 := (sum_le_sum fun v (_ : v ∈ univ) => ih v (cut j v Ψ) (Rc.put j v)).trans
      (sum_roots univ _ _ (fun v => total_nonneg h0 _ _ _) fun v => total_nonneg h1 _ _ _)
    simp only [Run.total]
    refine le_trans (add_le_add ?_ h2) (two_roots ?_ ?_ (sum_nonneg fun v _ => total_nonneg h0 _ _ _)
      (sum_nonneg fun v _ => total_nonneg h1 _ _ _))
    · split_ifs <;> simp
    · split_ifs
      · exact h0 _ _ _
      · exact le_rfl
    · split_ifs
      · exact h1 _ _ _
      · exact le_rfl
  | step r k m f next ih =>
    intro Ψ Rc
    exact (sum_le_sum fun o (_ : o ∈ univ) => ih o (f o Ψ) Rc).trans
      (sum_roots univ _ _ (fun v => total_nonneg h0 _ _ _) fun v => total_nonneg h1 _ _ _)

/-- The number of cells that a database holds. -/
def held (D : DB C V) : ℕ := (univ.filter fun c => D c ≠ none).card
omit [Fintype V] [Nonempty V] in
theorem held_put (D : DB C V) (j : C) (v : V) : held (D.put j v) = held D + if D j = none then 1 else 0 := by
  have e : (univ.filter fun c => D.put j v c ≠ none) = insert j (univ.filter fun c => D c ≠ none) := by
    ext c
    rw [mem_insert, mem_filter, mem_filter]
    by_cases h : c = j
    · subst h; simp [DB.put]
    · simp [h, DB.put]
  unfold held
  rw [e]
  split_ifs with h
  · exact card_insert_of_notMem (by simp [h])
  · rw [insert_eq_of_mem (by simpa using h)]; rfl
/-- The call number i pays a + i b, so n calls pay n a + n (n - 1) b / 2. -/
theorem total_count {pt : C → Bool} (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (t : Run B C V) (hs : t.Sound op) :
    ∀ (Ψ : St B C V) (Rc : DB C V) c d n m, t.Fit pt Ψ c d n m →
    t.total (fun Rc _ Ψ => (a + held Rc * b) * nrm Ψ) Ψ Rc ≤ (n * (a + held Rc * b) + n * (n - 1) / 2 * b) * nrm Ψ := by
  have z : ∀ (t : Run B C V), t.Sound op → ∀ Rc (x : ℝ),
      t.total (fun Rc _ Ψ => (a + held Rc * b) * nrm Ψ) 0 Rc ≤ x * nrm (0 : St B C V) := fun t hs Rc x => by
    rw [total_zero (fun _ _ => by simp [nrm_zero]) t hs, nrm_zero, mul_zero]
  have tri : ∀ n : ℕ, (0 : ℝ) ≤ n * (n - 1) / 2 := fun n => by
    rcases n with _ | n
    · simp
    · push_cast; have := Nat.cast_nonneg (α := ℝ) n; nlinarith
  induction t with
  | stop =>
    intro Ψ Rc c d n m _
    have := tri n
    exact mul_nonneg (by positivity) (nrm_nonneg _)
  | call j next ih =>
    intro Ψ Rc c d n m hf
    rcases hf with rfl | ⟨hn, _, hf⟩
    · exact z _ hs _ _
    have h1 := sum_le_sum fun v (_ : v ∈ univ) => ih v (hs v) _ (Rc.put j v) _ _ _ _ (hf v)
    simp only [held_put] at h1
    rw [← mul_sum, sum_nrm_cut, Nat.cast_sub hn] at h1
    have hN := nrm_nonneg Ψ
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hi := Nat.cast_nonneg (α := ℝ) (held Rc)
    simp only [Run.total]
    split_ifs at h1 ⊢ with hj
    · refine (add_le_add le_rfl h1).trans (le_of_eq ?_)
      push_cast; ring
    · rw [zero_add]
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ hN)
      push_cast
      nlinarith [mul_nonneg hi hb, mul_nonneg (sub_nonneg.2 n1) hb]
  | step r k mm f next ih =>
    intro Ψ Rc c d n m hf
    rcases hf with rfl | ⟨_, _, hf⟩
    · exact z _ hs _ _
    have h1 := sum_le_sum fun o (_ : o ∈ univ) => ih o (hs.2 o) _ Rc _ _ _ _ (hf o)
    rw [← mul_sum, ← nrm_stack, hs.1.norm] at h1
    exact h1
omit [Nonempty V] in
theorem weight_nonneg' (Rc : DB C V) (j : C) (L : DB C V → Set V) (Ψ : St B C V) : 0 ≤ weight Rc j L Ψ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity
omit [Nonempty V] in
theorem weight_cover (Rc : DB C V) (j : C) {L L₁ L₂ : DB C V → Set V} (h : ∀ E, L E ⊆ L₁ E ∪ L₂ E) (Ψ : St B C V) :
    weight Rc j L Ψ ≤ weight Rc j L₁ Ψ + 1 * weight Rc j L₂ Ψ := by
  simp only [weight, one_mul, ← sum_add_distrib]
  refine sum_le_sum fun b _ => sum_le_sum fun E _ => sum_le_sum fun u _ => ?_
  have := h E (a := u)
  by_cases hj : E j = none <;> by_cases h0 : u ∈ L E <;> by_cases h1 : u ∈ L₁ E <;> by_cases h2 : u ∈ L₂ E <;>
    simp_all
end Common.Walk
