import MoulinTables.Proof.Two.Wire.Sums

/-! # The values that terms read give the value and the verdict of the ideal step -/
noncomputable section
namespace MoulinTables.Two.Wire
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
variable {p : Profile} {R : Rings p}

theorem values_number (key : Key) (V : Vault p) (a : Name) (c : Chal) :
    weigh c ((values (R := R) key V).second a) ((values (R := R) key V).gram a) + (values (R := R) key V).mask a = (V.attempts a).value c := by
  simp only [values, weigh, Attempt.value, Cover.part, Piece.share, Nat.cast_add, Nat.cast_sum, mul_add, mul_sum, sum_add_distrib]
  rw [sum_comm, sum_comm (s := (univ : Finset (Fin 128)))]
  ring
theorem residues_injective : Injective (residues (p := p)) := fun x y h => by
  have e (i : Fin 5) : (primes p.seeds i : ℤ) ∣ (y.val : ℤ) - x.val :=
    (Nat.modEq_iff_dvd).1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 (congrFun h i))
  have c : Pairwise (IsCoprime on fun i => (primes p.seeds i : ℤ)) := fun i j ne => by
    rw [onFun, Nat.isCoprime_iff_coprime]; revert i j; unfold primes; split <;> decide
  have := Fintype.prod_dvd_of_coprime c e
  rw [← Nat.cast_prod] at this
  exact ZMod.val_injective _ (Nat.ModEq.eq_of_lt_of_lt (Nat.modEq_iff_dvd.2 this) (ZMod.val_lt x) (ZMod.val_lt y))
theorem digit_val (v : Fm p.seeds) : (∑ n, stride R n (residues v n)).val = digit p.digit v := by
  have := R.digit
  simp only [stride, residues, digit, ← Nat.cast_sum]
  exact ZMod.val_natCast ..
theorem bit_cell (key : Key) (V : Vault p) (a : Name) (v : Fm p.seeds) :
    (values (R := R) key V).bit a (cellAt R (∑ n, stride R n (residues v n))) = 1 ↔ (V.attempts a).Passes (arc p.row p.digit v) := by
  have pos : (0 : ℤ) < p.row.cells := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have e : (((cellAt R (∑ n, stride R n (residues v n))).val : ℕ) : ℤ) = arc p.row p.digit v % p.row.cells := by
    rw [cellAt, digit_val, Fin.val_ofNat, Int.natCast_mod, Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne'), Int.emod_emod_of_dvd _ dvd_rfl]; rfl
  have m (t : Attempt p.row p.seeds) (j : ℤ) : t.Passes (j % p.row.cells) ↔ t.Passes j := by
    have : (t.cell - j % p.row.cells - p.row.k₀ - 1 : ℤ) % p.row.cells = (t.cell - j - p.row.k₀ - 1) % p.row.cells :=
      (((Int.ModEq.refl _).sub (Int.mod_modEq j _)).sub_right _).sub_right _
    simp only [Attempt.Passes, this]
  simp only [values, e, m]
  split_ifs with h <;> simp [h]
theorem values_bits (key : Key) (V : Vault p) (a t) : (values (R := R) key V).bit a t = 0 ∨ (values (R := R) key V).bit a t = 1 := by
  simp only [values]; split_ifs <;> simp

end MoulinTables.Two.Wire
