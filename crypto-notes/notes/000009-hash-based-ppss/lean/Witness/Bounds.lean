import Challenge
import OneRound.Examples

/-! The statements of Challenge.lean applied to two protocols, on the boundary of their hypotheses and inside them,
and to every protocol that meets the hypotheses with `π = 1`. Each figure is above the bound that the statement is to pass. -/

open scoped Classical

namespace OneRound.Witness

abbrev Key := ZMod (2 ^ 128)

/-- Two servers, `f₀ = 1`, four passwords, `q = 2` and `π = 1`. -/
theorem hashed_a (h : Claim.lower_bound) :
    ∃ M : Finset (Fin 2), M.card ≤ 1 ∧ ∃ A : (hashOnly (Fin 2) (Fin 4) Key).Adversary M,
      A.Queries (2 ^ 31) ∧ 33 / 128 - 2 / 2 ^ 128 ≤ A.advantage := by
  have ⟨queries, recovers, _⟩ := hashed (Fin 2) (Fin 4) Key
  have ⟨M, hM, A, hA, bound⟩ := h (hashOnly (Fin 2) (Fin 4) Key) (q := 2) (f₀ := 1) (π := 1) queries
    (by simp) (by simp) (by simp) (by simp) (by simp [Pr, recovers])
  exact ⟨M, by omega, A, hA, le_trans (by norm_num) bound⟩

/-- Four to six servers, `f₀ = 3`, two passwords, `q = 1` and `π = 255 / 256`. -/
theorem clear_a (h : Claim.lower_bound) {T : ℕ} (low : 4 ≤ T) (high : T ≤ 6) :
    ∃ M : Finset (Fin T), M.card ≤ 3 ∧ ∃ A : (clearText (fun _ : Unit => Unit) (Fin T) (Fin 2) Key).Adversary M,
      A.Queries (2 ^ 28) ∧ 1 / 2 + 3 / 256 - 2 / 2 ^ 128 ≤ A.advantage := by
  have ⟨M, hM, A, hA, bound⟩ := h (clearText (fun _ : Unit => Unit) (Fin T) (Fin 2) Key) (q := 1) (f₀ := 3) (π := 255 / 256)
    (clearText_queries ..) (by simp) (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega) (by simp)
    (by simp [Pr, clearText_recovers]; norm_num)
  exact ⟨M, by omega, A, hA, le_trans (by norm_num) bound⟩

/-- Two servers, `f₀ = 1`, four passwords, `q = 2` and `π = 1`. -/
theorem hashed_b (h : Claim.lower_bound_recoveries) :
    ∃ M : Finset (Fin 2), M.card ≤ 1 ∧ ∃ A : (hashOnly (Fin 2) (Fin 4) Key).Adversary M,
      A.Queries (2 ^ 31) ∧ A.recoveries / 4 + 33 / 128 - 2 / 2 ^ 128 ≤ A.advantage := by
  have ⟨queries, recovers, _⟩ := hashed (Fin 2) (Fin 4) Key
  have ⟨M, hM, A, hA, bound⟩ := h (hashOnly (Fin 2) (Fin 4) Key) (q := 2) (f₀ := 1) (π := 1) queries
    (by simp) (by simp) (by simp) (by simp) (by simp [Pr, recovers])
  exact ⟨M, by omega, A, hA, le_trans (by norm_num; linarith) bound⟩

/-- Four to six servers, `f₀ = 3`, three passwords, `q = 1` and `π = 255 / 256`. -/
theorem clear_b (h : Claim.lower_bound_recoveries) {T : ℕ} (low : 4 ≤ T) (high : T ≤ 6) :
    ∃ M : Finset (Fin T), M.card ≤ 3 ∧ ∃ A : (clearText (fun _ : Unit => Unit) (Fin T) (Fin 3) Key).Adversary M,
      A.Queries (2 ^ 28) ∧ (A.recoveries + 1) / 3 + 5 / 768 - 2 / 2 ^ 128 ≤ A.advantage := by
  have ⟨M, hM, A, hA, bound⟩ := h (clearText (fun _ : Unit => Unit) (Fin T) (Fin 3) Key) (q := 1) (f₀ := 3) (π := 255 / 256)
    (clearText_queries ..) (by simp) (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega) (by simp)
    (by simp [Pr, clearText_recovers]; norm_num)
  exact ⟨M, by omega, A, hA, le_trans (by norm_num; linarith) bound⟩

section Every

variable {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] {Server D K : Type}
  [Fintype Server] [Fintype D] [Fintype K] [Nonempty K] (P : Protocol Y Server D K) {q f₀ : ℕ}

omit [Nonempty K] in
private theorem surplus (pos : 0 < Fintype.card D) (keys : 64 * Fintype.card D < Fintype.card K) (n : ℝ) :
    (n + 1) / Fintype.card D < (n + 1 + 1 / 32) / Fintype.card D - (1 - 1) - 2 / Fintype.card K := by
  have d : (0 : ℝ) < Fintype.card D := by exact_mod_cast pos
  have k : (64 * Fintype.card D : ℝ) < Fintype.card K := by exact_mod_cast keys
  have : (2 : ℝ) / Fintype.card K < 1 / 32 / Fintype.card D := by
    rw [div_lt_div_iff₀ (by linarith) d]
    linarith
  rw [add_div (n + 1)]
  linarith

/-- With `π = 1` and more than `64 |D|` keys, the adversary is above the optimal bound. -/
theorem passes_a (h : Claim.lower_bound) (hq : P.Queries q) (q1 : 1 ≤ q) (low : f₀ < Fintype.card Server)
    (high : Fintype.card Server ≤ 2 * f₀) (hD : 2 ≤ Fintype.card D) (keys : 64 * Fintype.card D < Fintype.card K)
    (always : ∀ pw ω, P.Recovers pw ω) :
    ∃ M : Finset Server, M.card ≤ f₀ ∧ ∃ A : P.Adversary M,
      A.Queries (2 ^ 28 * q ^ 3) ∧ 1 / Fintype.card D < A.advantage := by
  have ⟨M, hM, A, hA, bound⟩ := h P (π := 1) hq q1 low high hD (by simp [Pr, always])
  exact ⟨M, hM, A, hA, lt_of_lt_of_le (by simpa only [zero_add] using surplus (by omega) keys 0) bound⟩

/-- For three or more passwords the adversary is above the weaker bound. -/
theorem passes_b (h : Claim.lower_bound_recoveries) (hq : P.Queries q) (q1 : 1 ≤ q) (low : f₀ < Fintype.card Server)
    (high : Fintype.card Server ≤ 2 * f₀) (hD : 3 ≤ Fintype.card D) (keys : 64 * Fintype.card D < Fintype.card K)
    (always : ∀ pw ω, P.Recovers pw ω) :
    ∃ M : Finset Server, M.card ≤ f₀ ∧ ∃ A : P.Adversary M,
      A.Queries (2 ^ 28 * q ^ 3) ∧ (A.recoveries + 1) / Fintype.card D < A.advantage := by
  have ⟨M, hM, A, hA, bound⟩ := h P (π := 1) hq q1 low high hD (by simp [Pr, always])
  exact ⟨M, hM, A, hA, lt_of_lt_of_le (surplus (by omega) keys _) bound⟩

end Every

end OneRound.Witness
