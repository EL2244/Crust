import Nunatak.Proof.Adder.Correct
/-! # The adder outputs the rounding

The output bits of the adder, read as a number, are the top bits of `I_A + I_B + I_C + 1`, which is the rounding `rnd` of
`Statement.Round` on the indices of three pieces. -/
noncomputable section
namespace Nunatak.Adder
open Classical Common Finset

theorem bit_val (N j : ℕ) : (bit N j).val = N / 2 ^ j % 2 := by
  rw [bit_eq_mod, ZMod.val_natCast]; exact Nat.mod_mod_of_dvd _ (dvd_refl 2)

/-- The low `κ` bits of a number, read back, are the number modulo `2^κ`. -/
theorem sum_bits (N κ : ℕ) : ∑ j ∈ range κ, (bit N j).val * 2 ^ j = N % 2 ^ κ := by
  induction κ with
  | zero => simp [Nat.mod_one]
  | succ κ ih => rw [sum_range_succ, ih, bit_val, Nat.mod_pow_succ]; ring

theorem bit_shift (T b j : ℕ) : bit T (b + j) = bit (T / 2 ^ b) j := by
  unfold bit; rw [pow_add, Nat.div_div_eq_div_mul]

theorem rounds : Rounds := by
  intro κ b w x1 x2 x3 sA sB hS
  set T := index (2 ^ κ) b x1 + index (2 ^ κ) b x2 + index (2 ^ κ) b x3 + 1 with hT
  have hv : Run.value ⟨b + κ, b, w⟩
      (run ⟨b + κ, b, w⟩ (index (2 ^ κ) b x1) (index (2 ^ κ) b x2) (index (2 ^ κ) b x3) sA sB) =
      ∑ p : Fin (b + κ), if b ≤ p.val then (bit T p).val * 2 ^ (p.val - b) else 0 := by
    unfold Run.value
    refine sum_congr rfl fun p _ => ?_
    split_ifs with h
    · rw [correct ⟨b + κ, b, w⟩ _ _ _ sA sB hS p h]
    · rfl
  rw [hv, Fin.sum_univ_eq_sum_range (fun p => if b ≤ p then (bit T p).val * 2 ^ (p - b) else 0), sum_range_add]
  rw [sum_eq_zero (fun p hp => if_neg (by simp at hp; omega)), zero_add]
  rw [sum_congr rfl (fun j _ => by rw [if_pos (by omega), Nat.add_sub_cancel_left, bit_shift])]
  rw [sum_bits, rnd, ZMod.val_natCast]

theorem design : Design := by
  refine ⟨fun x1 x2 x3 sA sB => ?_, fun x1 x2 x3 sA sB => ?_⟩
  · exact rounds 3 16 3 x1 x2 x3 sA sB ⟨Or.inr rfl, by norm_num, by norm_num⟩
  · exact rounds 4 14 3 x1 x2 x3 sA sB ⟨Or.inr rfl, by norm_num, by norm_num⟩

/-- The output as a number, for any indices. -/
theorem value_eq (κ b w iA iB iC : ℕ) (sA sB : Seed (b + κ)) (hS : Shape.Ok ⟨b + κ, b, w⟩) :
    Run.value ⟨b + κ, b, w⟩ (run ⟨b + κ, b, w⟩ iA iB iC sA sB) = (iA + iB + iC + 1) / 2 ^ b % 2 ^ κ := by
  set T := iA + iB + iC + 1 with hT
  have hv : Run.value ⟨b + κ, b, w⟩ (run ⟨b + κ, b, w⟩ iA iB iC sA sB) =
      ∑ p : Fin (b + κ), if b ≤ p.val then (bit T p).val * 2 ^ (p.val - b) else 0 := by
    unfold Run.value
    refine sum_congr rfl fun p _ => ?_
    split_ifs with h
    · rw [correct ⟨b + κ, b, w⟩ _ _ _ sA sB hS p h]
    · rfl
  rw [hv, Fin.sum_univ_eq_sum_range (fun p => if b ≤ p then (bit T p).val * 2 ^ (p - b) else 0), sum_range_add]
  rw [sum_eq_zero (fun p hp => if_neg (by simp at hp; omega)), zero_add]
  rw [sum_congr rfl (fun j _ => by rw [if_pos (by omega), Nat.add_sub_cancel_left, bit_shift])]
  rw [sum_bits]

theorem masked : Masked := by
  intro x1 x2 x3 ηA ηB sA sB
  have h := value_eq 4 14 3 (index 16 14 x1 + 2 ^ 14 * ηA.val) (index 16 14 x2 + 2 ^ 14 * ηB.val) (index 16 14 x3) sA sB
    ⟨Or.inr rfl, by norm_num, by norm_num⟩
  have e : (index 16 14 x1 + 2 ^ 14 * ηA.val + (index 16 14 x2 + 2 ^ 14 * ηB.val) + index 16 14 x3 + 1) / 2 ^ 14 =
      (index 16 14 x1 + index 16 14 x2 + index 16 14 x3 + 1) / 2 ^ 14 + ηA.val + ηB.val := by omega
  refine (congrArg (Nat.cast : ℕ → ZMod 16) h).trans ?_
  rw [e, show (2 ^ 4 : ℕ) = 16 from rfl, ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val]
  rfl
end Nunatak.Adder
