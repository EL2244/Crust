import Graupel.Moves.Statement.Dealing
import Graupel.Witness.Resharing.Alg
import Graupel.Proof.Tamper.Release.Tied
/-! # Polynomials that vanish at the corrupted parties -/
noncomputable section
namespace Graupel.Reshare.Moves.Deal
open Classical Finset Function Common
open Graupel.Tamper (away)
variable {M M' : Type} [AddCommGroup M] [Module ZQ M] [AddCommGroup M'] [Module ZQ M'] {T : ℕ} {C S : Finset Party}

/-- The values f lie on a polynomial of degree below T with the value v at 0. -/
def Fits (T : ℕ) (v : M) (f : Party → M) : Prop :=
  ∀ k, ∑ o ∈ insertNone (low T), basis (·.elim 0 point) (insertNone (low T)) (point k) o • o.elim v f = f k
theorem Fits.add {v v' : M} {f f' : Party → M} (h : Fits T v f) (h' : Fits T v' f') : Fits T (v + v') fun k => f k + f' k := fun k => by
  refine .trans ?_ (congrArg₂ (· + ·) (h k) (h' k))
  rw [← sum_add_distrib]
  exact sum_congr rfl fun o _ => by cases o <;> simp only [Option.elim, smul_add]
theorem Fits.map {v : M} {f : Party → M} (h : Fits T v f) (φ : M →ₗ[ZQ] M') : Fits T (φ v) fun k => φ (f k) := fun k => by
  refine .trans ?_ (congrArg φ (h k))
  rw [map_sum]
  exact sum_congr rfl fun o _ => by cases o <;> simp only [Option.elim, map_smul]
/-- The polynomial that is 1 at 0 and 0 at the points of C. -/
def awayPoly (C : Finset Party) : Polynomial ZQ := ∏ j ∈ C, (1 - Polynomial.C (Ring.inverse (point j)) * Polynomial.X)
theorem eval_away (k : Party) : (awayPoly C).eval (point k) = away C k := by simp [awayPoly, Polynomial.eval_prod, away, point]
theorem eval_away_zero : (awayPoly C).eval 0 = 1 := by simp [awayPoly, Polynomial.eval_prod]
theorem degree_away : (awayPoly C).natDegree ≤ #C := (Polynomial.natDegree_prod_le ..).trans
  ((sum_le_card_nsmul _ _ 1 fun _ _ => (Polynomial.natDegree_sub_le ..).trans (max_le (by simp)
    ((Polynomial.natDegree_C_mul_le ..).trans Polynomial.natDegree_X_le))).trans (by simp))
theorem fits_away (few : #C < T) (most : T ≤ 128) (v : M) : Fits T v fun k => away C k • v := fun k => by
  have e : low T = ({i | i.val < T - 1} : Finset Party) := by ext i; simp only [low, mem_filter, mem_univ, true_and]; omega
  have := Proof.Offsets.interpolate (fun o : Option Party => o.elim 0 point) (insertNone (low T)) nodes_apart (awayPoly C)
    (degree_away.trans_lt (by rw [card_insertNone, e, Fin.card_filter_val_lt]; omega)) (point k)
  refine .trans ?_ (congrArg (· • v) (this.trans (eval_away k)))
  rw [sum_smul]
  refine sum_congr rfl fun o _ => ?_
  cases o
  · simp only [Option.elim, eval_away_zero, mul_one]; rfl
  · simp only [Option.elim, eval_away, mul_smul]; rfl
theorem Fits.moved {v v' : M} {f p p' : Party → M} (h : Fits T v' f) (e : ∀ i ∈ low T, p' i = p i + f i) (i : Party) :
    ∑ o ∈ insertNone (low T), basis (·.elim 0 point) (insertNone (low T)) (point i) o • o.elim (v + v') p' =
      ∑ o ∈ insertNone (low T), basis (·.elim 0 point) (insertNone (low T)) (point i) o • o.elim v p + f i := by
  rw [← h i, ← sum_add_distrib]
  refine sum_congr rfl fun o m => ?_
  cases o with
  | none => simp only [Option.elim, smul_add]
  | some j => simp only [Option.elim, e j (by simpa using m), smul_add]
theorem Fits.through {v v' : Point} {f p p' : Party → Point} (h : Fits T v' f) (e : ∀ i ∈ low T, p' i = p i + f i) (i : Party) :
    through T (v + v') p' i = through T v p i + f i := h.moved e i
theorem away_mem {k : Party} (h : k ∈ C) : away C k = 0 :=
  prod_eq_zero h (sub_eq_zero.2 (Ring.inverse_mul_cancel _ (unit_point k)).symm)
theorem basis_away {m : Party} (h : m ∉ C) (k : Party) :
    basis (·.elim 0 point) (insertNone (insert m C)) (point k) (some m) * away C m = away C k - away (insert m C) k := by
  have e : (insertNone (insert m C)).erase (some m) = insertNone C := by
    ext (_ | j)
    · simp
    · simp only [mem_erase, ne_eq, Option.some.injEq, some_mem_insertNone, mem_insert]
      exact ⟨fun u => u.2.resolve_left u.1, fun u => ⟨fun e => h (e ▸ u), .inr u⟩⟩
  have one (j) (u : j ∈ C) : (point k - point j) * Ring.inverse (point m - point j) * (1 - Ring.inverse (point j) * point m) =
      1 - Ring.inverse (point j) * point k := by
    have a := Ring.inverse_mul_cancel _ (unit_point j)
    have b := Ring.inverse_mul_cancel _ (unit_points (i := m) (j := j) fun e => h (e ▸ u))
    linear_combination (1 - Ring.inverse (point j) * point k) * b +
      Ring.inverse (point m - point j) * (point m - point k) * a
  rw [basis, e, prod_insertNone, away, mul_assoc, ← prod_mul_distrib, away, away, prod_insert h]
  simp only [Option.elim, sub_zero]
  rw [show (∏ j ∈ C, (point k - point j) * Ring.inverse (point m - point j) * (1 - Ring.inverse ((j.val + 1 : ℕ) : ZQ) * (m.val + 1 : ℕ))) =
    ∏ j ∈ C, (1 - Ring.inverse ((j.val + 1 : ℕ) : ZQ) * (k.val + 1 : ℕ)) from prod_congr rfl one, point, point]
  ring
theorem lagrange_away (few : #C < #S) : ∑ j ∈ S, lagrange S j * away C j = 1 := by
  have := Proof.Offsets.interpolate point S (fun _ _ _ _ => unit_points) (awayPoly C) (degree_away.trans_lt few) 0
  simp only [eval_away, eval_away_zero] at this
  exact this
theorem start_away (few : #C < T) (x : RQ) : ∃ c : Fin (T - 1) → RQ, ∀ (a : Fin (T - 1) → RQ) (i : Party),
    x + ∑ k, point i ^ (k.val + 1) • (a + c) k = 0 + ∑ k, point i ^ (k.val + 1) • a k + away C i • x :=
  (Tamper.Release.shift few x).imp fun _ h a i => (h.1 a i).trans (by rw [zero_add, add_comm]; rfl)
end Graupel.Reshare.Moves.Deal
