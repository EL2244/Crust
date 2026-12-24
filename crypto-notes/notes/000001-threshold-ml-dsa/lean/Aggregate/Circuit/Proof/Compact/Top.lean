import Aggregate.Circuit.Statement.Bits
import Aggregate.Circuit.Statement.Nibbles

namespace Aggregate.Circuit.Compact

open Aggregate.Circuit

theorem nK_le (J M : Nib) : nK J M ≤ 31 := by
  obtain ⟨j0, j1, j2, j3⟩ := J
  obtain ⟨m0, m1, m2, m3⟩ := M
  revert j0 j1 j2 j3 m0 m1 m2 m3
  decide

theorem cast_formula (k : ℕ) (hk : k ≤ 31) (h : Bool) :
    ((((31 - k) / 2 + (xor (decide ((31 - k) % 2 = 1)) h).toNat) % 16 : ℕ) : ℤ) =
      (jOf k + bit (xor (bOf k) h)) % 16 := by
  interval_cases k <;> cases h <;> decide

theorem coeff_sound (J M C : Nib) (V : Ranged 17) (r : ℤ)
    (h1 : nRow1 J M C) (h2 : nRow2 J M C)
    (hr : 32 * r ≡ (nK J M + 32 * (vVal V + bit M.b1)) + 1 [ZMOD q]) :
    (nK J M + 32 * (vVal V + bit M.b1) = yOf r) ∧ ((nW1 J M C).val : ℤ) = useHint M.b2 r := by
  obtain ⟨hx, hw⟩ := nib_sound J M C h1 h2
  have hk := nK_le J M
  have hv := (v_range _).1 ⟨V, rfl⟩
  have hy : (nK J M : ℤ) + 32 * (vVal V + bit M.b1) = yOf r := by
    apply (yOf_iff r _ _ _).1 hr
    · have := bit_nonneg M.b1; omega
    · unfold q; unfold γ2 at hv
      cases hb : M.b1
      · simp; omega
      · have := hx hb; simp; omega
  refine ⟨hy, ?_⟩
  have hko : kOf r = nK J M := by unfold kOf; rw [← hy]; omega
  rw [hw, cast_formula _ hk, useHint_compact, hko]

abbrev Block := ℕ → W

def pbit (L : Block) (p : ℕ) : Bool := (L (p / 64)).getLsbD (p % 64)

theorem toNat_bit (b : Bool) : ((b.toNat : ℕ) : ℤ) = bit b := by cases b <;> rfl

theorem exists_block (f : ℕ → Bool) : ∃ L : Block, ∀ p, pbit L p = f p := by
  refine ⟨fun j => BitVec.ofFnLE fun i : Fin 64 => f (64 * j + i), fun p => ?_⟩
  unfold pbit
  rw [BitVec.getLsbD_ofFnLE]
  have : p % 64 < 64 := Nat.mod_lt _ (by omega)
  simp only [this, dite_true]
  congr 1; omega

end Aggregate.Circuit.Compact
