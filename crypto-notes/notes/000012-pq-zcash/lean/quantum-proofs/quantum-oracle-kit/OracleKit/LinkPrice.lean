import OracleKit.Links
/-! S7(iv): the price of a class, for collisions, for the entry itself and for links. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y Dg : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

/-- Bad is a collision, or g z for an entry z. While A is queried and the other cells hold Γ₀, an entry in A makes g z true with density ε, and g z for an entry outside A costs γ #A p outside collisions. -/
theorem class_price {dig : Y → Dg} {p ε γ : ℝ} (flat : Flat dig p) (p0 : 0 ≤ p) (ε0 : 0 ≤ ε) (γ0 : 0 ≤ γ) (R : X → X → Prop)
    (g : X → DB X Y → Prop) (entry : ∀ z Γ, g z Γ → Γ z ≠ none) {A : Finset X} (χ : X → AddChar Y ℂ) (T : ℕ)
    (self : ∀ Γ₀, ∀ z ∈ A, ∃ J, Thin J ε ∧ ∀ Γ, Off A Γ₀ Γ → ¬ Collide dig R Γ → (g z Γ ↔ In J (Γ z)))
    (link : ∀ Γ₀, ∀ z ∉ A, Lk (fun Γ => g z Γ ∧ ¬ Collide dig R Γ) (block A χ)
      (fun Γ => (¬ g z Γ ∧ ¬ Collide dig R Γ) ∧ Off A Γ₀ Γ) √(γ * #A * p)) :
    Lk (fun Γ => Collide dig R Γ ∨ ∃ z, g z Γ) (block A χ) (fun Γ => ¬ (Collide dig R Γ ∨ ∃ z, g z Γ) ∧ Room T A Γ)
      √(#A * (12 * T * p + 6 * ε + γ * T * p)) := by
  refine lk_off (Real.sqrt_nonneg _) fun Γ₀ v hv => ?_
  by_cases z0 : v = 0
  · rw [z0, mulVec_zero, show cut _ (0 : DB X Y → ℂ) = 0 from funext fun _ => ite_self _, nm_zero, mul_zero]
  obtain ⟨Γ₁, ne⟩ := Function.ne_iff.1 z0
  let Z : Finset X := {x | x ∉ A ∧ Γ₀ x ≠ none}
  have zT : (#Z : ℝ) ≤ T := by
    have := (hv Γ₁ ne).1.2
    have e : Z = univ.filter fun x => x ∉ A ∧ Γ₁ x ≠ none := filter_congr fun x _ => and_congr_right fun k => by rw [(hv Γ₁ ne).2 x k]
    rw [e]; exact_mod_cast le_trans (Nat.le_add_right _ _) this
  have := Lk.union (P := fun Γ => Collide dig R Γ ∨ ∃ z, g z Γ) (T := block A χ)
    (Q := fun Γ => (¬ (Collide dig R Γ ∨ ∃ z, g z Γ) ∧ Room T A Γ) ∧ Off A Γ₀ Γ) (insertNone (A ∪ Z))
    (Pi := fun i Γ => i.elim (Collide dig R Γ) fun z => g z Γ ∧ ¬ Collide dig R Γ)
    (a := fun i => i.elim (#A * (12 * T * p)) fun z => if z ∈ A then 6 * ε else γ * #A * p)
    (fun i _ => by cases i <;> simp only [Option.elim] <;> [positivity; (split_ifs <;> positivity)])
    (fun Γ Γ' k q b => by
      by_cases c : Collide dig R Γ
      · exact ⟨none, by simp, c⟩
      obtain ⟨z, b⟩ := b.resolve_left c
      refine ⟨some z, ?_, b, c⟩
      by_cases m : z ∈ A
      · simp [m]
      · simpa [Z, m, ← q.2 z m, ← bat_off k z m] using entry z Γ b)
    (fun i _ => by
      cases i with
      | none => exact (collisions χ flat p0 R T).mono (fun _ _ _ _ a => a) fun Γ a => ⟨fun c => a.1.1 (Or.inl c), a.1.2⟩
      | some z =>
        simp only [Option.elim]
        split_ifs with m
        · obtain ⟨J, t, e⟩ := self Γ₀ z m
          exact (one_cell χ m t).mono (fun Γ Γ' k q b => (e Γ (fun x hx => (bat_off k x hx).trans (q.2 x hx)) b.2).1 b.1)
            fun Γ a b => a.1.1 (Or.inr ⟨z, (e Γ a.2 fun c => a.1.1 (Or.inl c)).2 b⟩)
        · exact (link Γ₀ z m).mono (fun _ _ _ _ a => a) fun Γ a =>
            ⟨⟨fun b => a.1.1 (Or.inr ⟨z, b⟩), fun c => a.1.1 (Or.inl c)⟩, a.2⟩) v hv
  refine this.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (nm_nonneg _))
  rw [sum_insertNone, sum_union (disjoint_left.2 fun x a b => (mem_filter.1 b).2.1 a)]
  simp only [Option.elim]
  rw [sum_congr rfl fun x m => if_pos m, sum_congr rfl fun x m => if_neg (mem_filter.1 m).2.1]
  simp only [sum_const, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right zT (show 0 ≤ γ * #A * p by positivity)]

/-- A set G of patterns that equals g outside collisions prices g, if the absence of collisions gives Q. -/
theorem price_of_patterns {g G Q CL : DB X Y → Prop} {A : Finset X} {χ : X → AddChar Y ℂ} {Γ₀ : DB X Y} {c : ℝ}
    (hQ : ∀ Γ, Off A Γ₀ Γ → ¬ CL Γ → Q Γ) (hG : ∀ Γ, Off A Γ₀ Γ → ¬ CL Γ → (g Γ ↔ G Γ))
    (h : Lk (fun Γ => G Γ ∧ Q Γ) (block A χ) (fun Γ => (¬ G Γ ∧ Q Γ) ∧ Off A Γ₀ Γ) c) :
    Lk (fun Γ => g Γ ∧ ¬ CL Γ) (block A χ) (fun Γ => (¬ g Γ ∧ ¬ CL Γ) ∧ Off A Γ₀ Γ) c :=
  h.mono (fun Γ _ k q b => have o : Off A Γ₀ Γ := fun x hx => (bat_off k x hx).trans (q.2 x hx)
    ⟨(hG Γ o b.2).1 b.1, hQ Γ o b.2⟩) fun Γ a => ⟨⟨fun b => a.1.1 ((hG Γ a.2 a.1.2).2 b), hQ Γ a.2 a.1.2⟩, a.2⟩

/-- The squares in (W), (F) and (F*). -/
theorem link_squares {ι : Type} [Fintype ι] {A : Finset X} (El : ι → Finset X) (sub : ∀ b, El b ⊆ A) {p : ℝ} (p0 : 0 ≤ p) :
    (∑ b, √(13 * #(El b) * p)) ^ 2 ≤ 13 * Fintype.card ι * (∑ b, (#(El b) : ℝ)) * p ∧
    ∑ b, (#(El b) : ℝ) ≤ Fintype.card ι * #A ∧ (Pairwise (fun b b' => Disjoint (El b) (El b')) → ∑ b, (#(El b) : ℝ) ≤ #A) := by
  refine ⟨sq_sum_le_card_mul_sum_sq.trans_eq ?_, ?_, fun d => ?_⟩
  · rw [sum_congr rfl fun b _ => Real.sq_sqrt (by positivity), ← sum_mul, ← mul_sum, card_univ]; ring
  · exact (sum_le_card_nsmul _ _ _ fun b _ => Nat.cast_le.2 (card_le_card (sub b))).trans_eq (by simp)
  · rw [← Nat.cast_sum, ← card_biUnion fun b _ b' _ ne => d ne]
    exact Nat.cast_le.2 (card_le_card (biUnion_subset.2 fun b _ => sub b))
theorem walk_square {L m k T : ℕ} {p : ℝ} (p0 : 0 ≤ p) (le : k ≤ T) :
    (√(6 * m * k * p) + √L * (6 * m * k * p)) ^ 2 ≤ 6 * (1 + √(6 * L * m * T * p)) ^ 2 * m * k * p := by
  have s : (0 : ℝ) ≤ 6 * m * k * p := by positivity
  have a : √L * √(6 * m * k * p) ≤ √(6 * L * m * T * p) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have : (k : ℝ) ≤ T := by exact_mod_cast le
    nlinarith [mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 6 * L * m * p by positivity)]
  have e : √(6 * m * k * p) + √L * (6 * m * k * p) = √(6 * m * k * p) * (1 + √L * √(6 * m * k * p)) := by
    linear_combination (-√L) * Real.mul_self_sqrt s
  rw [e, mul_pow, Real.sq_sqrt s]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl a) 2) s).trans_eq (by ring)

end OracleKit
