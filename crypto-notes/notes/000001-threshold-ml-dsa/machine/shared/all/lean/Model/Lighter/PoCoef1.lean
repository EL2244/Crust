import Model.Lighter.PoMom
/-! Rows of Hermite means in lists. -/
namespace Lighter.Po
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
open Rej.Num Rej.Num.NumSAux Rej.PiecesAux
/-- The list l holds A d i for i < n. -/
def RowIs (A : Nat → Nat → ℝ) (l : List Int) (d n : Nat) : Prop := n ≤ l.length ∧ ∀ i, i < n → ((l.getD i 0 : Int) : ℝ) = A d i

theorem rowStep_spec (c : Int) (lo : List Int) : ∀ (hi : List Int) (n : Nat), n ≤ lo.length → n ≤ hi.length →
    n ≤ (rowStep c lo hi).length ∧ ∀ i, i < n → (rowStep c lo hi).getD i 0 = hi.getD i 0 - c * lo.getD i 0 := by
  induction lo with
  | nil => intro hi n h _; exact ⟨Nat.le_trans h (Nat.zero_le _), fun i hi => absurd (Nat.lt_of_lt_of_le hi h) (Nat.not_lt_zero _)⟩
  | cons x lo ih =>
    intro hi n h1 h2
    cases hi with
    | nil => exact ⟨Nat.le_trans h2 (Nat.zero_le _), fun i hi => absurd (Nat.lt_of_lt_of_le hi h2) (Nat.not_lt_zero _)⟩
    | cons y hi =>
      have e : rowStep c (x :: lo) (y :: hi) = (y - c * x) :: rowStep c lo hi := rfl
      rw [List.length_cons] at h1 h2
      have a := ih hi (n - 1) (by omega) (by omega)
      rw [e, List.length_cons]
      refine ⟨by omega, fun i h => ?_⟩
      cases i with
      | zero => rfl
      | succ i => exact a.2 i (by omega)

theorem tail_getD (l : List Int) (i : Nat) : l.tail.getD i 0 = l.getD (i + 1) 0 := by cases l <;> simp

variable {A : Nat → Nat → ℝ} {V : ℝ}
theorem row_step (hA : ∀ d i, A (d + 2) i = A (d + 1) (i + 1) - ((d : ℝ) + 1) * V * A d i) {r0 r1 : List Int} {d n : Nat} {c : Int}
    (hc : (c : ℝ) = ((d : ℝ) + 1) * V) (h0 : RowIs A r0 d n) (h1 : RowIs A r1 (d + 1) (n - 1)) :
    RowIs A (rowStep c r0 r1.tail) (d + 2) (n - 2) := by
  have a := rowStep_spec c r0 r1.tail (n - 2) (by have := h0.1; omega) (by have := h1.1; rw [List.length_tail]; omega)
  refine ⟨a.1, fun i hi => ?_⟩
  rw [a.2 i hi, tail_getD, Ring.intCast_sub, Ring.intCast_mul, h0.2 i (by omega), h1.2 (i + 1) (by omega), hc, hA]

theorem heads_spec (hA : ∀ d i, A (d + 2) i = A (d + 1) (i + 1) - ((d : ℝ) + 1) * V * A d i) {v : Int} (hv : (v : ℝ) = V) (f : Nat) :
    ∀ (d n : Nat) (r0 r1 : List Int), RowIs A r0 d n → RowIs A r1 (d + 1) (n - 1) → 2 * f ≤ n →
      ∀ j, j < f → (((heads v f d r0 r1).getD j 0 : Int) : ℝ) = A (d + 2 * j) 0 := by
  induction f with
  | zero => intro _ _ _ _ _ _ _ j hj; exact absurd hj (Nat.not_lt_zero _)
  | succ f ih =>
    intro d n r0 r1 h0 h1 hn j hj
    have e : heads v (f + 1) d r0 r1 = r0.headD 0 :: heads v f (d + 2) (normI (rowStep (((d : Int) + 1) * v) r0 r1.tail) id)
        (normI (rowStep (((d : Int) + 2) * v) r1 (normI (rowStep (((d : Int) + 1) * v) r0 r1.tail) id).tail) id) := rfl
    rw [e, normI_eq, normI_eq, id, id]
    have c1 : (((((d : Int) + 1) * v : Int)) : ℝ) = ((d : ℝ) + 1) * V := by
      rw [Ring.intCast_mul, Ring.intCast_add, Ring.intCast_natCast, Ring.intCast_one, hv]
    have c2 : (((((d : Int) + 2) * v : Int)) : ℝ) = (((d + 1 : Nat) : ℝ) + 1) * V := by
      rw [show (d : Int) + 2 = ((d + 1 : Nat) : Int) + 1 by omega, Ring.intCast_mul, Ring.intCast_add, Ring.intCast_natCast,
        Ring.intCast_one, hv]
    have h2 := row_step hA c1 h0 h1
    have h3 := row_step hA c2 h1 (show RowIs A _ (d + 1 + 1) (n - 1 - 1) from h2)
    cases j with
    | zero =>
      have := h0.2 0 (by omega)
      rw [List.getD_cons_zero, show r0.headD 0 = r0.getD 0 0 by cases r0 <;> rfl]; exact this
    | succ j =>
      rw [List.getD_cons_succ, ih (d + 2) (n - 2) _ _ h2 (by rw [show n - 2 - 1 = n - 1 - 2 by omega]; exact h3) (by omega) j (by omega),
        show d + 2 + 2 * j = d + 2 * (j + 1) by omega]

theorem spread_spec (s : Nat) (m : List Nat) : ∀ c, (spread s m c).length = 2 * m.length ∧ ∀ i,
    (spread s m c).getD (2 * i) 0 = ((m.getD i 0 * (c * s ^ i) : Nat) : Int) ∧ (spread s m c).getD (2 * i + 1) 0 = 0 := by
  induction m with
  | nil => intro c; exact ⟨rfl, fun i => by simp [spread]⟩
  | cons x m ih =>
    intro c
    rw [spread]
    refine ⟨by rw [List.length_cons, List.length_cons, (ih _).1, List.length_cons]; omega, fun i => ?_⟩
    cases i with
    | zero => simp
    | succ i =>
      have a := (ih (c * s)).2 i
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ,
        List.getD_cons_succ, List.getD_cons_succ, a.1, a.2, Nat.pow_succ, Nat.mul_assoc c, Nat.mul_comm s]
      exact ⟨rfl, rfl⟩

theorem rat_parts {x : Rat} (h : 0 ≤ x) : ofRat x * (x.den : ℝ) = (x.num.toNat : ℝ) ∧ (0 : ℝ) < (x.den : ℝ) := by
  have dp : (0 : ℝ) < (x.den : ℝ) := Noise.cast_pos (Nat.pos_of_ne_zero x.den_nz)
  have e : x = (x.num : Rat) / (x.den : Rat) := by rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
  have e2 : ofRat x = ((x.num : Int) : ℝ) / (x.den : ℝ) := by
    have := congrArg ofRat e
    rwa [Real.ofRat_div, Real.ofRat_intCast, Real.ofRat_natCast] at this
  have e3 : ((x.num : Int) : ℝ) = (x.num.toNat : ℝ) := by
    rw [← Ring.intCast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.2 h)]
  refine ⟨?_, dp⟩
  rw [e2, e3]
  exact Field.div_mul_cancel (by grind)
end Lighter.Po
