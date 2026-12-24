import NistP.SmallBase.Math.PartsSix
/-! # The chain with two products and six squares in a doubling -/
namespace NistP.SmallBase
open Formulas
variable {K : Type} [Field K] [DecidableEq K] {a b : K} {r : List K}

def Sixth (c : K) (R : Pt a b) (r : List K) : Prop := r.length = 28 ∧ Rep.jacSix R (r.getD 0 0) (r.getD 1 0) (r.getD 2 0) c (r.getD 3 0) (r.getD 4 0)

theorem Sixth.twice (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {c} {R : Pt a b} (h : Sixth c R r) (o : ∀ i, (2 : ℤ) ^ i • R ≠ 0) :
    ∀ k, Sixth (2 ^ k * c) ((-2 : ℤ) ^ k • R) ((ringOps K).plays Chain.six.twice k r)
  | 0 => by simpa [Ops.plays] using h
  | k + 1 => by
    have ih := h.twice h2 h3 o k
    refine played sixTwice (Sixth _ _) (six_twice ih.1) fun _ ⟨l, m, v, z, A, W, ε, e⟩ => ⟨l, ?_⟩
    simp only [read, List.map, List.cons.injEq] at e
    simp only [e]
    convert dbl_six_2m6s.correct h2 h3 ih.2 ε (goes o 1 k) using 1; exacts [by module, by ring]

/-- The state is over 2cz, where c doubles with the point and begins each window at F/64. -/
theorem Chain.six_sound : Chain.six.Sound := fun K _ _ b h2 h3 => by
  have h64 : (64 : K) ≠ 0 := by convert pow_ne_zero 6 h2 using 1; norm_num
  have f : ((Chain.six.fx : K) = 6 ∧ (Chain.six.fn : K) = -18) := ⟨by simp [Chain.six], by simp [Chain.six]⟩
  refine ⟨fun F => Sixth (F / 64), fun {F T U t u} hF ⟨x, y, p, e⟩ _ _ => ?_, fun {F R T r t} hF h o ⟨x, y, p, e⟩ s _ => ?_, fun {F R T r t} hF h o _ => ?_⟩
  · refine played sixEnter (Sixth _ T) (six_enter rfl) fun _ ⟨l, q⟩ => ⟨l, x, y, p, ?_⟩
    simp only [read, List.map, List.cons.injEq, opening_getD .six (by decide) t u (F ^ 2), f] at q
    simp only [q, e]
    refine ⟨by convert mul_ne_zero (pow_ne_zero 7 h2) h3 using 1; norm_num, div_ne_zero hF h64, ?_, ?_, ?_⟩ <;> field_simp <;> ring
  · show Sixth _ _ ((ringOps K).play Chain.six.seam (Ops.give ((ringOps K).plays Chain.six.twice 6 r) _))
    have g := Sixth.twice h2 h3 h o 6
    generalize (ringOps K).plays _ _ _ = ρ at g ⊢
    obtain ⟨l, u, w, p', z0, -, e1, e2, -⟩ := g
    refine played sixSeam (Sixth _ _) (six_seam ((give_length _).trans l)) fun _ ⟨l', m, v, z, A, W, ε, q⟩ => ⟨l', ?_⟩
    simp only [read, List.map, List.cons.injEq] at q
    simp only [give_getD (show 8 ≤ ρ.length by omega), stored_eq, e, f, Nat.reduceEqDiff, if_true, if_false] at ε
    simp only [q]
    exact madd_six_squares_9m3s.correct h2 h3 (mul_inv_cancel₀ h2) (mul_inv_cancel₀ h3)
      ⟨u, w, p', mul_ne_zero (mul_ne_zero (by convert pow_ne_zero 7 h2 using 1; norm_num) (div_ne_zero hF h64)) z0, by rw [e1]; field_simp; ring, by rw [e2]; ring⟩
      ⟨x, y, p, div_ne_zero hF h64, by rw [show (6 : K) = 2 * 3 by norm_num]; field_simp; ring, by rw [show (18 : K) = 2 * 3 ^ 2 by norm_num]; field_simp; ring⟩ (div_ne_zero hF h64) z0 ε (sub_ne_zero.1 s.1) fun c => s.2 (eq_neg_iff_add_eq_zero.1 c)
  · refine (if_neg Bool.false_ne_true).mpr (?_ : Ends F ((2 : ℤ) ^ 5 • R) ((ringOps K).play Chain.six.leave (Ops.give ((ringOps K).plays Chain.six.twice 5 r) t)))
    have g := Sixth.twice h2 h3 h o 5
    generalize (ringOps K).plays _ _ _ = ρ at g ⊢
    obtain ⟨l, u, w, p', z0, -, e1, e2, -⟩ := g
    refine played sixLeave _ (six_leave ((give_length t).trans l)) fun _ ⟨_, q⟩ => ?_
    simp only [read, List.map, List.cons.injEq, give_getD (show 8 ≤ ρ.length by omega), Nat.reduceEqDiff, if_false] at q
    rw [show 2 * (2 ^ 5 * (F / 64)) = F by field_simp; norm_num] at e1 e2
    exact ⟨_, mul_ne_zero h3 z0, by rw [q.2.2.1, q.2.2.2.1, ← pow_succ], u, -w, by convert p'.neg using 1; module,
      Prod.ext (by linear_combination q.1 + 3 * e1) (by linear_combination q.2.1 + 54 * e2)⟩

end NistP.SmallBase
