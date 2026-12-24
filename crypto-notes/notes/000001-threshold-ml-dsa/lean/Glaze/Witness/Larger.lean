import Glaze.Proof.Larger

/-! # Rests of a larger set: the premises are met at the rows, and two of them are needed -/
noncomputable section
namespace Glaze.Witness
open Finset RimeWider Glaze

/-- The numbers up to 128 are not zero in the rationals, modulo `q` and modulo the prime of the cheaper responses. -/
theorem denominators (d : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ 128) :
    (d : ℚ) ≠ 0 ∧ (d : ZMod 8380417) ≠ 0 ∧ (d : ZMod 1048583) ≠ 0 := by
  refine ⟨by exact_mod_cast (by omega : d ≠ 0), ?_, ?_⟩ <;>
  · rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega

/-- At 17 of 25 with all 25 signing, the rests of the nine signers outside the corrupt set sum to the hidden piece plus
the offset, over the rationals. -/
theorem all_sign (C : PieceSet 25 17) (E : Type) (cut : Fin 25 → E → ℚ) (s : PieceSet 25 17 → ℚ) (e : E) :
    (univ \ C.1).card = 9 ∧
    ∑ i ∈ univ \ C.1, rest (evenPart ℚ univ) cut s e i = s C + offset ℚ univ C cut (fun U => s U.1) e := by
  have h := Proof.largerRests 25 17 ℚ ℚ E univ C cut (by norm_num) (by simp)
    fun d h1 h2 => (denominators d h1 (by omega)).1
  have h4 := h.2.2.2.1
  have h5 := h.2.2.2.2.1
  simp only [card_univ, Fintype.card_fin] at h4
  exact ⟨by omega, h.2.1 s e⟩

/-- The one piece at 1 of 2, which both parties hold. -/
def lone : PieceSet 2 1 := ⟨∅, rfl⟩

/-- Control: a modulus that divides a denominator loses the piece. At 1 of 2 with both signing, modulo 2, the even
shares of the piece 1 sum to 0. -/
theorem even_modulus_fails : ¬ Splits (univ : Finset (Fin 2)) (evenPart (T := 1) (M := ZMod 2) (ZMod 2) univ) := by
  intro h
  have := h lone 1
  simp only [evenPart, lone, sdiff_empty, card_univ, Fintype.card_fin, sum_const] at this
  rw [show ((2 : ℕ) : ZMod 2) = 0 by decide] at this
  simp at this

/-- The set of the first party, at 2 of 2. -/
def firstOnly : PieceSet 2 2 := ⟨{0}, rfl⟩

/-- Control: with fewer than `T` signers the hidden piece can be missing from the sum. At 2 of 2 with the corrupt party
signing alone, the rests of the honest signers sum to zero, whatever the hidden piece is. -/
theorem too_few_fails : ∃ s : PieceSet 2 2 → ℚ,
    ∑ i ∈ ({0} : Finset (Fin 2)) \ firstOnly.1, rest (evenPart ℚ {0}) (fun _ (_ : Unit) => 0) s () i ≠
      s firstOnly + offset ℚ {0} firstOnly (fun _ (_ : Unit) => 0) (fun U => s U.1) () := by
  refine ⟨fun _ => 1, ?_⟩
  simp [firstOnly, offset]

end Glaze.Witness
