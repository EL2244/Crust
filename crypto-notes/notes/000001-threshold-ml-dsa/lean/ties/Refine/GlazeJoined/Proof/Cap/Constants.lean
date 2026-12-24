import Refine.GlazeJoined.Proof.Cap.Lanes
/-! # The round constants -/
noncomputable section
namespace Refine.GlazeJoined.Tree
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined
open Common (Bytes)
open Fips204 Fips204.Keccak Mldsa Mldsa.Round

/-- The shift register after i turns. -/
def register : ℕ → List ℕ × ℕ
  | 0 => (.replicate 24 0, 1)
  | i + 1 => let x := register i
    (x.1.set (i / 7) (x.1[i / 7]! ||| (x.2 &&& 1) <<< (2 ^ (i % 7) - 1) % 2 ^ 64), (x.2 <<< 1 % 256) ^^^ (x.2 >>> 7 * 113))
theorem shift_end : (register 168).1 = (List.range 24).map fun i => (constant i).toNat := by decide +kernel
theorem shift_succ (i : ℕ) (x : List ℕ) (g : ℕ) (h : (x, g) = register i) : register (i + 1) =
    (x.set (i / 7) (x[i / 7]! ||| (g &&& 1) <<< (2 ^ (i % 7) - 1) % 2 ^ 64), (g <<< 1 % 256) ^^^ (g >>> 7 * 113)) := by
  rw [register, ← h]
theorem shift_zero : register 0 = (.replicate 24 0, 1) := rfl
attribute [local irreducible] register
theorem read_off (r : Std.Array U64 24#usize) (f : ℕ → Lane) (h : nats r.val = (List.range 24).map fun i => (f i).toNat) :
    ∀ i < 24, W r i = f i := by
  intro i hi
  have l : i < r.val.length := by simpa using hi
  have e := List.getElem_of_eq h (i := i) (by simpa using hi)
  simp only [nats, List.getElem_map, List.getElem_range] at e
  rw [W, getElem!_pos r.val i l]
  exact BitVec.eq_of_toNat_eq e
theorem constants_spec : tree.CONSTANTS ⦃ r => ∀ i < 24, W r i = constant i ⦄ := by
  unfold tree.CONSTANTS tree.CONSTANTS_loop
  refine spec_mono (loop.spec_decr_nat (fun q => 168 - q.2.2.val)
    (fun q => q.2.2.val ≤ 168 ∧ (nats q.1.val, q.2.1.val) = register q.2.2.val) (fun r => nats r.val = (register 168).1) _ _ ?_ ⟨by simp, by simp [shift_zero, nats]⟩) ?_
  · rintro ⟨c, g, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold tree.CONSTANTS_loop.body
    step as ⟨n, hn⟩
    split
    · have hi : i.val < 168 := by scalar_tac
      have p7 : 2 ^ (i.val % 7) ≤ 64 := by
        have : i.val % 7 < 7 := Nat.mod_lt _ (by omega)
        interval_cases i.val % 7 <;> omega
      simp only [lift, bind_tc_ok]
      step as ⟨i4, h4⟩
      step as ⟨i5, h5, _⟩
      replace h5 : i5.val = (2 ^ (i.val % 7) : ℕ) := by
        have : i.val % 7 < 7 := Nat.mod_lt _ (by omega)
        have e : ∀ k : ℕ, k < 7 → ((1 : ℤ) <<< k).bmod (2 ^ 32) = (2 ^ k : ℕ) := by decide
        rw [h5, h4, show I32.size = 2 ^ 32 by simp [I32.size, I32.numBits]]
        exact e _ this
      have p0 : 0 < 2 ^ (i.val % 7) := by positivity
      have g8 : g.val >>> 7 ≤ 1 := by rw [Nat.shiftRight_eq_div_pow]; scalar_tac
      have r5 : 1 ≤ i5.val ∧ i5.val ≤ 64 := by omega
      step as ⟨i6, h6⟩
      step as ⟨i7, h7, _⟩
      step as ⟨i8, h8⟩
      step as ⟨i9, h9⟩
      step as ⟨a, ha⟩
      step as ⟨i11, h11, _⟩
      step as ⟨i12, h12, _⟩
      step as ⟨i13, h13⟩
      step as ⟨i14, h14⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [h14, shift_succ _ _ _ h2, ha]
      have l8 : i8.val < c.val.length := by simp; omega
      refine Prod.ext ?_ ?_
      · show nats (c.set i8 (i9 ||| i7)).val = _
        rw [Array.set_val_eq, nats, List.map_set, UScalar.val_or, h7, UScalar.val_and, U8.cast_U64_val_eq, h9,
          show i6.val.toNat = 2 ^ (i.val % 7) - 1 by omega, ← h8, getElem!_pos (nats c.val) _ (by simpa using l8),
          show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits]]
        simp only [nats, List.getElem_map]
        rfl
      · show (i11 ^^^ i13).val = _
        rw [UScalar.val_xor, h11, h13, h12, show U8.size = 256 by simp [U8.size, U8.numBits]]
    · have : i.val = 168 := by scalar_tac
      rw [this] at h2
      exact (spec_ok _).2 (congrArg Prod.fst h2)
  · exact fun r h => read_off r _ (h.trans shift_end)

end Refine.GlazeJoined.Tree
