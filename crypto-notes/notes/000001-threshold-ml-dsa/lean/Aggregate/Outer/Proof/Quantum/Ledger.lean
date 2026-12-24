import Aggregate.Outer.Proof.Quantum.Defs
import Quantum.Proof.Compressed.LiftSchur
open Compressed

open Classical Finset
open scoped ComplexConjugate

namespace Aggregate.Iop.Oracle.Flow

variable {C V : Type} [Fintype C] [Fintype V]
variable {S : System C V} {wt luck : DB C V → C → ℝ}

omit [Fintype C] [Fintype V] in
theorem reach_size {i : ℕ} {l : DB C V × (C → ℝ)} (hl : Reach wt i l) : l.1.AtMost i := by
  induction hl with
  | start => simp [DB.AtMost]
  | @step i l j v _ _ ih =>
    have : {c | l.1.put j v c ≠ none} ⊆ insert j {c | l.1 c ≠ none} := by
      intro c hc
      by_cases h : c = j
      · exact Or.inl h
      · exact Or.inr (by simpa [DB.put, Function.update_of_ne h] using hc)
    refine (Set.encard_le_encard this).trans ((Set.encard_insert_le _ _).trans ?_)
    push_cast
    exact add_le_add ih le_rfl

omit [Fintype C] [Fintype V] in
theorem reach_wt {i : ℕ} {l : DB C V × (C → ℝ)} (hl : Reach wt i l) (h0 : ∀ D j, 0 ≤ wt D j) :
    ∀ c, 0 ≤ l.2 c ∧ (l.1 c = none → l.2 c = 0) := by
  induction hl with
  | start => simp
  | @step i l j v _ _ ih =>
    intro c
    by_cases h : c = j
    · simp [h, DB.put, h0]
    · simpa [DB.put, Function.update_of_ne h] using ih c

omit [Fintype C] in
theorem chance_mono {A A' : Set V} (h : A ⊆ A') : (chance A : ℝ) ≤ chance A' := by
  simp only [chance_eq]
  gcongr with u
  by_cases hu : u ∈ A
  · simp [hu, h hu]
  · simp only [hu, if_false]; split_ifs <;> norm_num

omit [Fintype C] in
theorem share [Nonempty V] (A : Set V) (τ μ w : ℝ) (h : (chance A : ℝ) ≤ μ * τ) (hτ : 0 ≤ τ)
    (hμ : 0 ≤ μ) : (∑ u, if u ∈ A then w ^ 2 / τ else 0) / Fintype.card V ≤ w ^ 2 * μ ∧
      ∀ u ∈ A, 0 < τ := by
  have hM : (0 : ℝ) < Fintype.card V := card_pos'
  constructor
  · have e : (∑ u, if u ∈ A then w ^ 2 / τ else 0) / Fintype.card V = w ^ 2 / τ * chance A := by
      rw [chance_eq, ← mul_div_assoc, mul_sum]; simp
    rw [e]
    rcases hτ.eq_or_lt with rfl | h0
    · simp; positivity
    · refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
      field_simp
  · intro u hu
    refine hτ.lt_of_ne fun e => ?_
    rw [← e, mul_zero, chance_eq] at h
    have : 0 < (∑ u, if u ∈ A then (1 : ℝ) else 0) / Fintype.card V :=
      div_pos (sum_pos' (fun u _ => by split_ifs <;> norm_num) ⟨u, mem_univ u, by simp [hu]⟩) hM
    linarith

theorem clash_le [Nonempty V] {r2 : ℝ} (hr : 0 ≤ r2)
    (keys : ∀ j k, (chance {u | S.key j u = k} : ℝ) ≤ r2) (E : DB C V) (j : C) (A : Set C) (m : ℕ)
    (hA : A.encard ≤ m) :
    (chance {u | ∃ c ∈ A, ∃ v, E c = some v ∧ S.key j u = S.key c v} : ℝ) ≤ m * r2 := by
  let v0 : V := Classical.arbitrary V
  have hM : (0 : ℝ) < Fintype.card V := card_pos'
  have hc : (A.toFinset.card : ℝ) ≤ m := by
    rw [Set.encard_eq_coe_toFinset_card] at hA; exact_mod_cast hA
  refine le_trans ?_ ((sum_le_card_nsmul A.toFinset _ r2
    fun c _ => keys j (S.key c ((E c).getD v0))).trans (by rw [nsmul_eq_mul]; gcongr))
  simp only [chance_eq, ← sum_div]
  rw [sum_comm]
  gcongr with u
  split_ifs with hu
  · obtain ⟨c, hc, v, h1, h2⟩ := hu
    refine le_trans (by simp [h1, h2]) (single_le_sum (f := fun c =>
      if u ∈ {u | S.key j u = S.key c ((E c).getD v0)} then (1 : ℝ) else 0)
      (fun c _ => by split_ifs <;> norm_num) (Set.mem_toFinset.mpr hc))
  · exact sum_nonneg fun c _ => by split_ifs <;> norm_num

omit [Fintype C] [Fintype V] in
theorem atMost_of_put {E : DB C V} {j : C} {u : V} {s : ℕ} (h : (E.put j u).AtMost s) :
    E.AtMost s := by
  refine le_trans (Set.encard_le_encard fun c hc => ?_) h
  by_cases e : c = j
  · simp [e, DB.put]
  · simpa [DB.put, Function.update_of_ne e] using hc

end Aggregate.Iop.Oracle.Flow
