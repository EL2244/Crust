import OneRound.Adversaries

/-! The lower bound for one round. -/

open scoped BigOperators Classical
open Finset

namespace OneRound

theorem exists_halves {Server : Type} [Fintype Server] {f₀ : ℕ} (low : f₀ < Fintype.card Server)
    (high : Fintype.card Server ≤ 2 * f₀) : ∃ S : Finset Server, S.card ≤ f₀ ∧ Sᶜ.card ≤ f₀ := by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset Server)) low.le
  exact ⟨S, hS.le, by rw [card_compl]; omega⟩

theorem learner_bound {q : ℕ} (q1 : 1 ≤ q) : 3 * (Split.μ q 64 + Split.ν q 64 + 2 * q) ≤ 2 ^ 28 * q ^ 3 := by
  have : q ≤ q ^ 3 := Nat.le_self_pow (by omega) q
  have : q ^ 2 ≤ q ^ 3 := Nat.pow_le_pow_right q1 (by omega)
  simp only [Split.μ, Split.ν]
  nlinarith

/-- Either an adversary with no honest recovery beats `1 / |D|`, or one honest recovery tells any two passwords
apart. -/
theorem Protocol.dichotomy {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {Server D K : Type} [Fintype Server] [Fintype D] [Nonempty D] [Fintype K] [Nonempty K]
    {P : Protocol Y Server D K} {q f₀ : ℕ} {π : ℝ} (hq : P.Queries q) (q1 : 1 ≤ q)
    (hπ : ∀ pw, π ≤ Pr (P.Recovers pw)) {S : Finset Server} (h₁ : S.card ≤ f₀) (h₂ : Sᶜ.card ≤ f₀) :
    (∃ M : Finset Server, M.card ≤ f₀ ∧ ∃ A : P.Adversary M, A.Queries (2 ^ 28 * q ^ 3) ∧
      A.recoveries = 0 ∧
      (1 + 1 / 32) / Fintype.card D - (1 - π) - 2 / Fintype.card K ≤ A.advantage) ∨
    ∀ a b, a ≠ b → (P.split S).Tells False (Split.μ q 64 + Split.ν q 64) a b (1 - 5 / 16) := by
  have bound := learner_bound q1
  obtain (h | h) | h := Split.dichotomy (e := 64) (γ := 1 / 32) (hq.split S) q1 (by omega) fun pw =>
    (hπ pw).trans_eq (Protocol.Pr_split_recovers S pw).symm
  · obtain ⟨A, hA, blind, adv⟩ := Protocol.exists_of_guessable S hq hπ h
    exact .inl ⟨S, h₁, A, hA.mono (by omega), blind trivial, adv⟩
  · obtain ⟨A, hA, blind, adv⟩ := Protocol.exists_of_testable S hq h
    exact .inl ⟨Sᶜ, h₂, A, hA.mono (by omega), blind, adv⟩
  · exact .inr (by norm_num at h ⊢; exact h)

/-- If `f₀ < T ≤ 2 f₀`, some adversary with one online attempt beats `1 / |D|`. -/
theorem lower_bound {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {Server D K : Type} [Fintype Server] [Fintype D] [Fintype K] [Nonempty K]
    (P : Protocol Y Server D K) {q f₀ : ℕ} {π : ℝ} (hq : P.Queries q) (q1 : 1 ≤ q)
    (low : f₀ < Fintype.card Server) (high : Fintype.card Server ≤ 2 * f₀) (hD : 2 ≤ Fintype.card D)
    (hπ : ∀ pw, π ≤ Pr (P.Recovers pw)) :
    ∃ M : Finset Server, M.card ≤ f₀ ∧ ∃ A : P.Adversary M, A.Queries (2 ^ 28 * q ^ 3) ∧
      (1 + 1 / 32) / Fintype.card D - (1 - π) - 2 / Fintype.card K ≤ A.advantage := by
  obtain ⟨S, h₁, h₂⟩ := exists_halves low high
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.1 hD
  have : Nonempty D := ⟨a⟩
  obtain ⟨M, hM, A, hA, -, adv⟩ | h := Protocol.dichotomy hq q1 hπ h₁ h₂
  · exact ⟨M, hM, A, hA, adv⟩
  · obtain ⟨A, hA, -, adv⟩ := Protocol.exists_of_guessable S hq hπ ((h a b hab).guessable hab)
    refine ⟨S, h₁, A, hA.mono (by have := learner_bound q1; omega), le_trans ?_ adv⟩
    gcongr
    norm_num

/-- The same holds if each honest recovery is worth a further `1 / |D|`. -/
theorem lower_bound_recoveries {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {Server D K : Type} [Fintype Server] [Fintype D] [Fintype K] [Nonempty K]
    (P : Protocol Y Server D K) {q f₀ : ℕ} {π : ℝ} (hq : P.Queries q) (q1 : 1 ≤ q)
    (low : f₀ < Fintype.card Server) (high : Fintype.card Server ≤ 2 * f₀) (hD : 3 ≤ Fintype.card D)
    (hπ : ∀ pw, π ≤ Pr (P.Recovers pw)) :
    ∃ M : Finset Server, M.card ≤ f₀ ∧ ∃ A : P.Adversary M, A.Queries (2 ^ 28 * q ^ 3) ∧
      (A.recoveries + 1 + 1 / 32) / Fintype.card D - (1 - π) - 2 / Fintype.card K ≤ A.advantage := by
  obtain ⟨S, h₁, h₂⟩ := exists_halves low high
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.1 hD
  have : Nonempty D := ⟨a⟩
  obtain ⟨M, hM, A, hA, blind, adv⟩ | h := Protocol.dichotomy hq q1 hπ h₁ h₂
  · exact ⟨M, hM, A, hA, by simpa [blind] using adv⟩
  · obtain ⟨A, hA, -, adv⟩ := Protocol.exists_of_guessable S hq hπ
      (Split.guessable_of_three hab hac hbc (h a b hab) (h a c hac) (h b c hbc))
    refine ⟨S, h₁, A, hA.mono (by have := learner_bound q1; omega), le_trans ?_ adv⟩
    have : (A.recoveries : ℝ) ≤ 1 := by exact_mod_cast A.recoveries_le_one
    gcongr
    linarith

end OneRound
