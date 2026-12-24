import NistP.Models.Vartime.Sum
import NistP.Word.TableCheckSound
import NistP.Scalar.Comb

/-!
# A check of constant tables of odd multiples, for either curve
-/
namespace NistP.Models.Vartime
open NistP.Word NistP.Sched

/-- The lists hold pairs `(x, 2 y)` of the `2 ^ a` odd multiples of `G` and the `2 ^ b` of `2 ^ w G`. -/
def constantsOk (c : Params) (w a b : Nat) (g h : List (Int × Int)) : Bool :=
  areCombs c ⟨1, 0, ((c.p + 1) / 2 : Nat), 0⟩ (c.gx, c.gy) [combTable 0 1 a, combTable w 1 b] [g, h] &&
    (List.range (2 ^ a)).all (fun i => (combTable 0 1 a).entry i == 2 * (i : Int) + 1) &&
    (List.range (2 ^ b)).all (fun i => (combTable w 1 b).entry i == (2 * (i : Int) + 1) * 2 ^ w) && c.p % 2 == 1

/-- Entry `i` as field elements. -/
def pairAt (C : Curve) (l : List (Int × Int)) (i : ℕ) : C.F × C.F := ((l.getD i (0, 0)).1, (l.getD i (0, 0)).2)

/-- STATUS: Lists that pass the check are right constant tables for the variable-time sums. -/
theorem constantsOk_sound {C : Curve} {w a b : ℕ} {g h : List (ℤ × ℤ)}
    (e : constantsOk C.toParams w a b g h = true) : Constants w (2 ^ a) (2 ^ b) (pairAt C g) (pairAt C h) := by
  simp only [constantsOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at e
  obtain ⟨⟨⟨e, eg⟩, eh⟩, odd⟩ := e
  have h2 : 2 * (((C.p + 1) / 2 : ℕ) : C.F) = 1 := by
    have : ((2 * ((C.p + 1) / 2) : ℕ) : C.F) = ((C.p + 1 : ℕ) : C.F) := by congr 1; omega
    rwa [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one] at this
  have key : ∀ t < 2, ∀ i < 2 ^ ([combTable 0 1 a, combTable w 1 b].getD t default).low.length,
      Rep.affN (([combTable 0 1 a, combTable w 1 b].getD t default).entry i • C.G)
        (pairAt C ([g, h].getD t []) i).1 (pairAt C ([g, h].getD t []) i).2 := fun t ht i hi => by
    obtain ⟨h₁, h₃⟩ := areCombs_sound (C := C) C.G_isAff e t ht
    rw [← h₁] at hi
    refine ⟨_, _, h₃ i (([g, h].getD t []).getD i (0, 0))
      (by rw [List.getD_eq_getElem?_getD (l := [g, h].getD t []), List.getElem?_eq_getElem hi]; rfl), ?_, ?_⟩
    · simp only [Scale.x, pairAt, Int.cast_one, Int.cast_zero, one_mul, add_zero]
    · simp only [Scale.y, pairAt, Int.cast_natCast, Int.cast_zero, add_zero]
      rw [← mul_assoc, h2, one_mul]
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [← eg i hi]; exact key 0 (by omega) i (by simpa [combTable] using hi)
  · rw [← mul_smul, ← eh i hi]; exact key 1 (by omega) i (by simpa [combTable] using hi)

end NistP.Models.Vartime
