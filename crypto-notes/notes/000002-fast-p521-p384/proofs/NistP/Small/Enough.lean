import NistP.SmallBase.Math.Layouts
import NistP.Small.Check.ExtraLift
import NistP.Small.Check.Tape
/-! # Bounds on recursions that statements reach: each suffices, so that more changes nothing -/
namespace NistP.Small
open SmallBase

theorem remain_more : ∀ d e n, n ≤ d + 4 → d ≤ e → remain e n = remain d n ∧ remain d n ≤ 4
  | 0, 0, _, h, _ => ⟨rfl, h⟩
  | 0, e + 1, n, h, _ => by have : n ≤ 4 := h; simp [remain, this]
  | d + 1, e + 1, n, h, l => by
    simp only [remain]; split
    · exact ⟨rfl, ‹_›⟩
    · exact remain_more d e _ (by omega) (by omega)

/-- STATUS: With n halvings allowed, n points come down to four or fewer, and a greater allowance gives the same number. -/
theorem remain_enough (n e : ℕ) (h : n ≤ e) : remain e n = remain n n ∧ remain n n ≤ 4 := remain_more n e n (by omega) h

variable {α : Type} (A : Ops α)

theorem allZero_more : ∀ d e (v : List α), v.length ≤ d + 1 → d ≤ e → A.allZero e v = A.allZero d v
  | 0, 0, _, _, _ => rfl
  | 0, e + 1, v, h, _ => by have : v.length ≤ 1 := h; simp [Ops.allZero, this]
  | d + 1, e + 1, v, h, l => by
    simp only [Ops.allZero]; split
    · rfl
    · exact allZero_more d e _ (by simp only [List.length_append, List.length_zipWith, List.length_take, List.length_drop]; omega) (by omega)

/-- STATUS: Where numbers are squared and added in pairs down to one, one level fewer than their count suffices. -/
theorem allZero_enough (v : List α) (d e : ℕ) (h : v.length ≤ d + 1) (l : d ≤ e) : A.allZero e v = A.allZero d v := allZero_more A d e v h l

theorem thin4_more : ∀ d e (st : List (α × α) × α), st.1.length ≤ d + 4 → d ≤ e → A.thin4 e st = A.thin4 d st
  | 0, 0, _, _, _ => rfl
  | 0, e + 1, st, h, _ => by have : st.1.length ≤ 4 := h; simp [Ops.thin4, this]
  | d + 1, e + 1, st, h, l => by
    simp only [Ops.thin4]; split
    · rfl
    · refine thin4_more d e _ ?_ (by omega)
      simp only [Ops.adds, Ops.secants, Bool.false_eq_true, ite_false, List.append_nil, List.length_append, List.length_map, List.length_zipWith, List.length_zip, List.length_take, List.length_drop]; omega

/-- STATUS: Where points are added in pairs down to four, as many levels as points suffice. -/
theorem thin4_enough (st : List (α × α) × α) (e : ℕ) (h : st.1.length ≤ e) : A.thin4 e st = A.thin4 st.1.length st := thin4_more A _ e st (by omega) h

theorem thin_more : ∀ d e (st : List (α × α) × α), st.1.length ≤ d + 2 → d ≤ e → A.thin e st = A.thin d st
  | 0, 0, _, _, _ => rfl
  | 0, e + 1, st, h, _ => by have : st.1.length ≤ 2 := h; simp [Ops.thin, this]
  | d + 1, e + 1, st, h, l => by
    simp only [Ops.thin]; split
    · rfl
    · refine thin_more d e _ ?_ (by omega)
      simp only [Ops.adds, Ops.secants, Bool.false_eq_true, ite_false, List.append_nil, List.length_append, List.length_map, List.length_zipWith, List.length_zip, List.length_take, List.length_drop]; omega

/-- STATUS: Where points are added in pairs down to two, as many levels as points suffice. -/
theorem thin_enough (st : List (α × α) × α) (e : ℕ) (h : st.1.length ≤ e) : A.thin e st = A.thin st.1.length st := thin_more A _ e st (by omega) h

theorem unroll_more (u : ℕ) : ∀ f g (l : List Ins), l.length ≤ f → l.length ≤ g → unroll u f l = unroll u g l
  | f, g, [], _, _ => by cases f <;> cases g <;> rfl
  | f + 1, g + 1, i :: r, a, b => by
    have e (n) := unroll_more u f g (r.drop n) (by simp at a ⊢; omega) (by simp at b ⊢; omega)
    have z : unroll u f r = unroll u g r := e 0
    simp only [unroll, e, z]

theorem decodeAll_length : ∀ p : List ℕ, (decodeAll p).length ≤ p.length
  | [] | [_] => by simp [decodeAll]
  | w :: v :: r => by
    have := decodeAll_length r; have := decodeAll_length (v :: r)
    simp only [decodeAll]; split <;> simp at * <;> omega

/-- STATUS: As many steps as the program has words suffice to unroll it. -/
theorem unroll_enough (u e : ℕ) (p : List ℕ) (h : p.length ≤ e) : unroll u e (decodeAll p) = unroll u p.length (decodeAll p) :=
  unroll_more u _ _ _ ((decodeAll_length p).trans h) (decodeAll_length p)
end NistP.Small
