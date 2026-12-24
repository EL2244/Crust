import NistP.Models.P384Avx2.Model
import NistP.Models.Common.Regs
import NistP.Spec.ExecThm
import NistP.Spec.P384

/-!
# P-384 on four lanes of double-precision floating point: what the proofs of the two cores share
-/
namespace NistP.Models.P384Avx2
open NistP.Sched

theorem h₂ : (2 : P384.F) ≠ 0 := P384.two_ne_zero'

theorem h₃ : (3 : P384.F) ≠ 0 := fun e =>
  absurd ((ZMod.natCast_eq_zero_iff 3 _).1 (by exact_mod_cast e)) (by decide +kernel)

theorem signs_eq (k : ℕ) : (Recoding.odd 384).x params384.n k = signs k := by
  rw [Recoding.x, signBits_eq (by decide), signs]

/-- Closes `u ≠ v` by a fact of this form that differs from it by moving terms and signs. -/
macro "ne_by " h:term : term =>
  `(fun ζ => $h (by first
    | with_reducible exact ζ | linear_combination (norm := module) ζ | linear_combination (norm := module) (-1 : ℤ) • ζ))

/-- The conditions of a window `4 R + B`. -/
theorem window_ok {A : Type*} [AddCommGroup A] {S : Schedule} {T : ℕ → ℕ → A} {x i r c : ℕ} (hs : S.Safe T x)
    (h1 : S.steps[i]? = some (.dbl r)) (h2 : S.steps[i + 1]? = some (.dblAdd i c)) (hr : r < i) (hc : c < i) :
    S.reg T x (i + 1) = (4 : ℤ) • S.reg T x r + S.reg T x c ∧ (2 : ℤ) • S.reg T x r ≠ 0 ∧
      (2 : ℤ) • S.reg T x r ≠ S.reg T x c ∧ (2 : ℤ) • S.reg T x r ≠ -S.reg T x c ∧
      (4 : ℤ) • S.reg T x r + S.reg T x c ≠ 0 := by
  obtain ⟨e1, -⟩ := Schedule.reg_dbl hs h1 hr
  obtain ⟨e2, o⟩ := Schedule.reg_dblAdd hs h2 (by omega) (by omega)
  rw [e1] at e2 o
  exact ⟨by rw [e2]; module, ne_by o.left_ne, ne_by o.ne, ne_by o.ne_neg, ne_by o.res_ne⟩

theorem look_aff {F : Type*} [Field F] [DecidableEq F] {a b : F} {T : ℕ → ℕ → Pt a b} {tx ty : ℕ → ℕ → F} {s m : ℕ}
    {t : Sel} {l : List Sel} (h : ∀ i < 2 ^ l.length, IsAff (T m i) (tx m i) (ty m i)) :
    IsAff (Schedule.looked T s m t l) (look tx ty s m t l).1 (look tx ty s m t l).2 := by
  have := h _ (index_lt s (t.eval s) l)
  simp only [Schedule.looked, look]
  split
  · exact this
  · exact this.neg

theorem jac_signed {F : Type*} [Field F] [DecidableEq F] {a b X Y Z : F} {P : Pt a b} (h : Rep.jac P X Y Z) (s : Bool) :
    Rep.jac (sgn s • P) X (if s then -Y else Y) Z := by
  obtain ⟨x, y, r, hZ, e1, e2⟩ := h
  cases s
  · exact ⟨x, y, by simpa [sgn] using r, hZ, e1, e2⟩
  · exact ⟨x, -y, by simpa [sgn] using r.neg, hZ, e1, by simp [e2]⟩

end NistP.Models.P384Avx2
