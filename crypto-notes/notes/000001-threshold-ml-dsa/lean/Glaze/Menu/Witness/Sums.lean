import Glaze.Menu.Proof.Sums

/-! # Opened sums at 17 of 25, and controls -/

namespace Glaze.Menu.Witness

open Finset

variable {N : ℕ} {κ : Type}

/-- The bytes of a sum: over the step, rounded to the nearest integer with ties upward, and cut to `[-127, 127]`. -/
def bytes (step U : κ → ℤ) : κ → ℤ := fun i => max (-127) (min 127 (round ((U i : ℚ) / step i)))

/-- The nine parties outside the coalition. -/
def nine : Finset (Fin 25) := univ.filter fun i => i.val < 9

/-- The numbers `c_1, .., c_9` of the first kind of the first printed class. -/
def first : ℕ → ℤ := fun z => ((classes.headD (0, [])).2.headD []).getD (z - 1) 0

/-- The copies after the key moves by `s`: each inner copy moves, and the others stay. -/
def moved (H : Finset (Fin N)) (s : κ → ℤ) (n : Finset (Fin N) → κ → ℤ) : Finset (Fin N) → κ → ℤ :=
  fun Z => if Z ⊆ H then n Z + s else n Z

theorem known_moved (H : Finset (Fin N)) (s : κ → ℤ) (n : Finset (Fin N) → κ → ℤ) : known H s (moved H s n) = n := by
  funext Z; unfold known moved; split_ifs <;> simp

theorem known_zero (H : Finset (Fin N)) (n : Finset (Fin N) → κ → ℤ) : known H 0 n = n := by
  funext Z; unfold known; split_ifs <;> simp

theorem card_nine : nine.card = 9 := by decide +kernel
theorem zero_in_nine : ({0} : Finset (Fin 25)) ⊆ nine := by decide +kernel

/-- Witness: the first printed kind meets (O) on a party among the nine, its sum holds 70 inner copies of sets of five, and
the sum stays as the key moves, while the copy of the party moves. -/
theorem cancels : nine.card = 9 ∧ ({0} : Finset (Fin 25)) ⊆ nine ∧
    leftO nine.card ({0} : Finset (Fin 25)).card 9 first = 0 ∧
    ((univ.filter fun Z : Finset (Fin 25) => {0} ⊆ Z ∧ Z.card = 5).filter (· ⊆ nine)).card = 70 ∧
    ∀ (κ : Type) (s : κ → ℤ) (n : Finset (Fin 25) → κ → ℤ),
      opened 9 first (moved nine s n) {0} = opened 9 first n {0} ∧ (s ≠ 0 → moved nine s n {0} ≠ n {0}) := by
  have h0 : leftO nine.card ({0} : Finset (Fin 25)).card 9 first = 0 := by
    rw [card_nine, card_singleton]; decide +kernel
  refine ⟨card_nine, zero_in_nine, h0, ?_, fun κ s n => ⟨?_, fun hs => ?_⟩⟩
  · rw [card_inner nine {0} 5 (by simp), if_pos zero_in_nine, card_nine, card_singleton]; decide +kernel
  · rw [(sumsClaim 25 9 κ first nine {0} s (moved nine s n)).2 h0, known_moved]
  · rw [moved, if_pos zero_in_nine]; simpa using hs

/-- Control: if (O) fails and `P` lies in `H`, the sum and the known values fix the key. -/
theorem fixes_key (N h : ℕ) (κ : Type) (c : ℕ → ℤ) (H P : Finset (Fin N)) (s s' : κ → ℤ)
    (n n' : Finset (Fin N) → κ → ℤ) (hO : leftO H.card P.card h c ≠ 0) (hP : P ⊆ H)
    (hk : known H s n = known H s' n') (hU : opened h c n P = opened h c n' P) : s = s' := by
  rw [opened_eq h c H P s n, opened_eq h c H P s' n', hk, if_pos hP, add_right_inj] at hU
  exact smul_right_injective _ hO hU

/-- Control: the first printed kind misses (O) if the sets of nine are left out, or if its first number grows by one. -/
theorem misses : leftO 9 1 8 first = -8 ∧ leftO 9 1 9 (Function.update first 1 (first 1 + 1)) = 1 := by decide +kernel

theorem opened_add (h : ℕ) (c : ℕ → ℤ) (n n' : Finset (Fin N) → κ → ℤ) (P : Finset (Fin N)) :
    opened h c (n + n') P = opened h c n P + opened h c n' P := by
  simp only [opened, Pi.add_apply, sum_add_distrib, smul_add]

theorem opened_single (h : ℕ) (c : ℕ → ℤ) (P Y : Finset (Fin N)) (x : κ → ℤ) (hP : P ⊆ Y) (hY : Y.card ≤ h) :
    opened h c (Pi.single Y x) P = c Y.card • x := by
  unfold opened
  rw [sum_eq_single_of_mem Y.card (mem_Icc.2 ⟨card_le_card hP, hY⟩)]
  · rw [sum_eq_single_of_mem Y (by simp [hP]) fun Z _ hZ => Pi.single_eq_of_ne hZ _, Pi.single_eq_same]
  · intro z _ hz
    rw [sum_eq_zero, smul_zero]
    intro Z hZ
    exact Pi.single_eq_of_ne (by rintro rfl; exact hz (mem_filter.1 hZ).2.2.symm) _

/-- Control: with the sets of nine left out, two families of copies have the same known values and keys one apart (32 steps
of the grid) in one coefficient, and their sums differ, and so do the bytes at the printed step 7,961,534, on copies placed at an edge
of the rounding. -/
theorem shows : ∃ n n' : Finset (Fin 25) → Unit → ℤ, known nine 0 n = known nine (fun _ => 32) n' ∧
    opened 8 first n {0} ≠ opened 8 first n' {0} ∧
    bytes (fun _ => 7961534) (opened 8 first n {0}) ≠ bytes (fun _ => 7961534) (opened 8 first n' {0}) := by
  let n : Finset (Fin 25) → Unit → ℤ := Pi.single {0} (fun _ => 81) + Pi.single {0, 1} (fun _ => 178)
  have h1 : opened 8 first n {0} = fun _ => 3980888 := by
    rw [opened_add, opened_single 8 first {0} {0} _ (by simp) (by simp),
      opened_single 8 first {0} {0, 1} _ (by simp) (by decide +kernel)]
    decide +kernel
  have h2 : opened 8 first (moved nine (fun _ => 32) n) {0} = fun _ => 3980632 := by
    rw [opened_eq 8 first nine {0} (fun _ => 32), known_moved, h1, if_pos zero_in_nine, card_nine, card_singleton,
      misses.1]
    decide +kernel
  refine ⟨n, moved nine (fun _ => 32) n, by rw [known_zero, known_moved], ?_, ?_⟩
  · rw [h1, h2]; decide +kernel
  · rw [h1, h2]; decide +kernel

/-- Control: no printed kind meets (O) if `H` has eight or ten parties. -/
theorem other_m : ∀ cl ∈ classes, ∀ kind ∈ sizes.zip cl.2,
    leftO 8 kind.1 cl.1 (numbers kind) ≠ 0 ∧ leftO 10 kind.1 cl.1 (numbers kind) ≠ 0 := by decide +kernel

end Glaze.Menu.Witness
