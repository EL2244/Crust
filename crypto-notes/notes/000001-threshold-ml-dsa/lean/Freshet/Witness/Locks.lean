import Freshet.Proof.Fibre
import Freshet.Proof.Span
import Common.Tools.RingSlots
/-! # Witnesses and controls for the algebra of the locks

The premise `Sizes` of Lemma 1's claims can be met: at four parties over a field of seven elements, and at the smallest of
the design's sizes, 25 parties, over the field of `q^9` elements for the modulus `q` of ML-DSA. `Witness.Premises` meets the
premises of the other claims. Three controls show that the claims need their
premises: two digests with equal multipliers put the key in the span, `D` rows of one digest put it there, and a row that
fits only `2f` senders, one of them corrupt, can be false. -/
open Finset
open scoped BigOperators
namespace Freshet.Locks.Witness
open Freshet.Locks QuorumLock

instance factPrimeSeven : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance factPrimeFive : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-! ## Sizes -/
/-- Four parties at the points 1 to 4, one corrupt, and a base of three. -/
def xSmall : Fin 4 → ZMod 7 := fun i => ((i : ℕ) : ZMod 7) + 1

/-- **Witness.** The sizes of a deal at four parties over a field of seven elements. -/
theorem sizes_small : Sizes xSmall 1 {0} {1, 2, 3} where
  inj := by decide
  ne := by decide
  parties := by simp
  corrupt := by decide
  base := by decide

noncomputable instance fintypeField : Fintype (GaloisField Common.q 9) := Fintype.ofFinite _
noncomputable instance decEqField : DecidableEq (GaloisField Common.q 9) := Classical.decEq _

/-- The parties of the design's size at the points 1 to 25 of the field with `q^9` elements. -/
noncomputable def xDesign : Fin 25 → GaloisField Common.q 9 :=
  fun i => algebraMap (ZMod Common.q) (GaloisField Common.q 9) (((i : ℕ) : ZMod Common.q) + 1)

theorem natCast_succ_ne_zero (i : ℕ) (hi : i < 25) : ((i : ZMod Common.q) + 1) ≠ 0 := by
  rw [show ((i : ZMod Common.q) + 1) = ((i + 1 : ℕ) : ZMod Common.q) by push_cast; ring]
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd (by omega) h
  simp [Common.q] at this; omega

/-- **Witness.** The sizes of a deal at 25 parties, 8 of them corrupt, over the field of `q^9` elements, which is the
size of the lock's field `F_q[U]/(U^9 - 10)`. -/
theorem sizes_design : Nat.card (GaloisField Common.q 9) = Common.q ^ 9 ∧
    Sizes xDesign 8 (univ.filter fun i : Fin 25 => (i : ℕ) < 8) (univ.filter fun i : Fin 25 => 8 ≤ (i : ℕ)) := by
  refine ⟨GaloisField.card _ _ (by norm_num), ⟨?_, ?_, by simp, by decide, by decide⟩⟩
  · intro i j h
    have h1 := (algebraMap (ZMod Common.q) (GaloisField Common.q 9)).injective h
    have h2 : ((i : ℕ) : ZMod Common.q) = ((j : ℕ) : ZMod Common.q) := add_right_cancel h1
    rw [ZMod.natCast_eq_natCast_iff'] at h2
    have hi := i.isLt; have hj := j.isLt
    rw [Nat.mod_eq_of_lt (by simp [Common.q]; omega), Nat.mod_eq_of_lt (by simp [Common.q]; omega)] at h2
    exact Fin.ext h2
  · intro i h
    have := (map_eq_zero_iff (algebraMap (ZMod Common.q) (GaloisField Common.q 9))
      (algebraMap (ZMod Common.q) (GaloisField Common.q 9)).injective).1 h
    exact natCast_succ_ne_zero i i.isLt this

/-! ## Controls -/
/-- Two voters at the points 1 and 2 of a field of five elements. -/
def xTwo : Fin 2 → ZMod 5 := fun i => ((i : ℕ) : ZMod 5) + 1

/-- `1 ⊗ (1, 0)` from the rows at 1 and 2: `(1, 0) = 2 (1, 1) + 4 (1, 2)` modulo 5. -/
theorem key_from_two (m : Fin 2 → ZMod 5) (S : Set (Fin 2 → Fin 2 → ZMod 5))
    (h1 : tensor (D := 2) m 1 ∈ S) (h2 : tensor (D := 2) m 2 ∈ S) : tensor (D := 2) m 0 ∈ Submodule.span (ZMod 5) S := by
  have e : tensor (D := 2) m 0 = (2 : ZMod 5) • tensor (D := 2) m 1 + (4 : ZMod 5) • tensor (D := 2) m 2 := by
    funext k i
    have h5 : (5 : ZMod 5) = 0 := by decide
    fin_cases i
    · simp [tensor]; linear_combination (-(m k)) * h5
    · simp [tensor]; linear_combination (-2 * m k) * h5
  rw [e]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span h1))
    (Submodule.smul_mem _ _ (Submodule.subset_span h2))

/-- **Control.** With one multiplier, a row for the digest `true` and a row for another digest with the same multiplier
give the key of `true`. So the claim needs multipliers that differ. -/
theorem equal_multipliers_open :
    tensor (D := 2) (mult ((fun _ _ => 1 : Bool → Fin 1 → ZMod 5) true)) 0 ∈
      Submodule.span (ZMod 5) {v | ∃ i g, (fun i : Fin 2 => if i = 0 then some true else some false) i = some g ∧
        v = tensor (D := 2) (mult ((fun _ _ => 1 : Bool → Fin 1 → ZMod 5) g)) (xTwo i)} := by
  refine key_from_two _ _ ⟨0, true, by simp, by simp [xTwo]⟩ ⟨1, false, by simp, ?_⟩
  simp only [xTwo]; norm_num

/-- **Control.** `D = 2` rows for one digest give its key. So the claim needs fewer than `D`. -/
theorem full_rows_open :
    tensor (D := 2) (mult ((fun _ _ => 3 : Bool → Fin 1 → ZMod 5) true)) 0 ∈
      Submodule.span (ZMod 5) {v | ∃ i g, (fun _ : Fin 2 => some true) i = some g ∧
        v = tensor (D := 2) (mult ((fun _ _ => 3 : Bool → Fin 1 → ZMod 5) g)) (xTwo i)} := by
  refine key_from_two _ _ ⟨0, true, rfl, by simp [xTwo]⟩ ⟨1, true, rfl, ?_⟩
  simp only [xTwo]; norm_num

/-- **Control.** At four parties with `f = 1`, two senders, one of them corrupt, can lead a party to a false row: all
rows are zero, the corrupt sender sends 1, and the line through its value and the honest one is not zero. So the claim
needs `2f + 1` senders. -/
theorem two_senders_mislead : ∃ (v : Fin 4 → ZMod 7) (p : Fin (1 + 1) → ZMod 7),
    (∀ l ∈ ({0, 1} : Finset (Fin 4)), l ∉ ({0} : Finset (Fin 4)) → v l = dealt xSmall {1, 2, 3} (fun _ _ => 0 : Fin 4 → Fin (1 + 1) → ZMod 7) (xSmall 2) (xSmall l)) ∧
    (∀ l ∈ ({0, 1} : Finset (Fin 4)), evalRow p (xSmall l) = v l) ∧
    evalRow p 0 ≠ dealt xSmall {1, 2, 3} (fun _ _ => 0 : Fin 4 → Fin (1 + 1) → ZMod 7) (xSmall 2) 0 := by
  refine ⟨fun l => if l = 0 then 1 else 0, ![2, 6], ?_, ?_, ?_⟩
  · intro l hl hlC
    have : l = 1 := by simp at hl hlC; tauto
    subst this
    simp [dealt, evalRow]
  · intro l hl
    simp at hl
    rcases hl with rfl | rfl <;> simp [evalRow, xSmall, Fin.sum_univ_two] <;> decide
  · simp [dealt, evalRow, Fin.sum_univ_two]
    decide

end Freshet.Locks.Witness
