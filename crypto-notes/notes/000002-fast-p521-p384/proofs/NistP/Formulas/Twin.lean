import NistP.Formulas.Repr
/-! # The curve at a scale: (x, y) ↦ (x z², y z³) goes to y² = x³ + a z⁴ x + b z⁶ and keeps sums -/
namespace NistP
variable {F : Type*} [Field F] [DecidableEq F] {a b z : F}

def Twin (z : F) (P : Pt a b) (Q : Pt (a * z ^ 4) (b * z ^ 6)) : Prop := P = 0 ∧ Q = 0 ∨ ∃ x y, IsAff P x y ∧ IsAff Q (x * z ^ 2) (y * z ^ 3)

theorem IsAff.twin (hz : z ≠ 0) {P : Pt a b} {x y} (h : IsAff P x y) : ∃ Q, IsAff Q (x * z ^ 2) (y * z ^ 3) ∧ Twin z P Q := by
  obtain ⟨n, e⟩ := h
  have m : (short (a * z ^ 4) (b * z ^ 6)).Nonsingular (x * z ^ 2) (y * z ^ 3) := by
    have k := n
    rw [WeierstrassCurve.Affine.nonsingular_iff', short_equation_iff] at k ⊢
    simp only [short, zero_mul, mul_zero, add_zero, zero_sub, neg_ne_zero] at k ⊢
    refine ⟨by linear_combination z ^ 6 * k.1, k.2.imp (fun c d => c ?_) fun c d => c ?_⟩
    · exact (mul_eq_zero.1 (show (3 * x ^ 2 + a) * z ^ 4 = 0 by linear_combination d)).resolve_right (pow_ne_zero _ hz)
    · exact (mul_eq_zero.1 (show (2 * y) * z ^ 3 = 0 by linear_combination d)).resolve_right (pow_ne_zero _ hz)
  exact ⟨_, ⟨m, rfl⟩, .inr ⟨x, y, ⟨n, e⟩, m, rfl⟩⟩

theorem Twin.neg {P : Pt a b} {Q} (h : Twin z P Q) : Twin z (-P) (-Q) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨x, y, p, q⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨x, -y, p.neg, by simpa using q.neg⟩

theorem Twin.add (hz : z ≠ 0) {P P' : Pt a b} {Q Q'} (h : Twin z P Q) (h' : Twin z P' Q') : Twin z (P + P') (Q + Q') := by
  rcases h with ⟨rfl, rfl⟩ | ⟨x, y, p, q⟩
  · rwa [zero_add, zero_add]
  rcases h' with ⟨rfl, rfl⟩ | ⟨u, v, p', q'⟩
  · rw [add_zero, add_zero]; exact .inr ⟨x, y, p, q⟩
  by_cases c : x = u
  · subst c
    by_cases d : y = -v
    · subst d
      exact .inl ⟨by rw [p.point_eq p'.neg, neg_add_cancel], by rw [q.point_eq (by simpa using q'.neg : IsAff (-Q') _ _), neg_add_cancel]⟩
    obtain rfl : y = v := by
      have : (y - v) * (y + v) = 0 := by linear_combination p.eqn - p'.eqn
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right fun e => d (eq_neg_of_add_eq_zero_left e))
    have n : 2 * y ≠ 0 := fun e => d (by linear_combination e)
    rw [← p.point_eq p', ← q.point_eq q']
    have s : (3 * x ^ 2 + a) / (2 * y) * (2 * y) = 3 * x ^ 2 + a := div_mul_cancel₀ _ n
    refine .inr ⟨_, _, p.double n s, ?_⟩
    convert q.double (l := (3 * x ^ 2 + a) / (2 * y) * z) (by rw [← mul_assoc]; exact mul_ne_zero n (pow_ne_zero _ hz)) (by linear_combination z ^ 4 * s) using 1 <;> ring
  · have s : (y - v) / (x - u) * (x - u) = y - v := div_mul_cancel₀ _ (sub_ne_zero.2 c)
    refine .inr ⟨_, _, p.add p' c s, ?_⟩
    convert q.add q' (l := (y - v) / (x - u) * z) (fun e => c (mul_right_cancel₀ (pow_ne_zero _ hz) e)) (by linear_combination z ^ 3 * s) using 1 <;> ring

theorem Twin.smul (hz : z ≠ 0) {P : Pt a b} {Q} (h : Twin z P Q) (k : ℤ) : Twin z (k • P) (k • Q) := by
  induction k using Int.induction_on with
  | zero => exact .inl ⟨zero_smul .., zero_smul ..⟩
  | succ k i => rw [add_smul, add_smul, one_smul, one_smul]; exact i.add hz h
  | pred k i => rw [sub_smul, sub_smul, one_smul, one_smul, sub_eq_add_neg, sub_eq_add_neg (_ • Q)]; exact i.add hz h.neg

theorem Twin.ne {P : Pt a b} {Q} (h : Twin z P Q) (n : P ≠ 0) : Q ≠ 0 := by
  rcases h with ⟨e, -⟩ | ⟨_, _, -, q⟩; exacts [absurd e n, q.ne_zero]

theorem Twin.jacN (hz : z ≠ 0) {P : Pt a b} {Q} (h : Twin z P Q) {X N Z} (j : Rep.jacN Q X N Z) : Rep.jacN P X N (Z * z) := by
  obtain ⟨u, v, q, n, rfl, rfl⟩ := j
  rcases h with ⟨-, e⟩ | ⟨x, y, p, q'⟩
  · exact absurd e q.ne_zero
  obtain ⟨rfl, rfl⟩ := q.unique q'
  exact ⟨x, y, p, mul_ne_zero n hz, by ring, by ring⟩

end NistP
