import NistP.Field.Fma384
import NistP.Field.FmaMore
import NistP.Field.Ifma
import NistP.Field.Reduce384Words
import NistP.Field.ReduceMore
import NistP.Field.ReduceN
import NistP.Field.TenLimbs

/-!
# The hypotheses at their edges

The hypotheses of the theorems on limbs can be met, and just beyond their bounds the conclusions fail.
-/
namespace NistP.Limbs

/-! ## Words of split products -/

/-- STATUS: For every product of size at most `2^99`, in any rounding mode, the two words that `dblMul384_closed` and
`dblMul384_closed2` take as given exist. -/
theorem splitWords_exist {rnd : ℚ → ℚ} (hr : Faithful rnd) {P : ℤ} (hP : |P| ≤ 2 ^ 99) :
    ∃ wh wl, SplitWords rnd P wh wl := by
  have hP' := abs_le.1 hP
  have lo : (-(2:ℚ) ^ 99) ≤ P := by exact_mod_cast hP'.1
  have hi : (P : ℚ) ≤ 2 ^ 99 := by exact_mod_cast hP'.2
  obtain ⟨e, -, ⟨k, hk, k1, k2⟩, ⟨j, hj, j1, j2⟩⟩ := split_weight hr (f := 0) (P := P) (X := 3 * 2 ^ 99) (C := 3 * 2 ^ 51)
    (Grid.int P) ⟨3 * 2 ^ 51, by norm_num⟩ ⟨24, by norm_num⟩ (by norm_num) (by norm_num)
    (by norm_num at lo ⊢; linarith) (by norm_num at hi ⊢; linarith) (by norm_num) (by norm_num)
  refine ⟨1122 * 2 ^ 52 + k, 1074 * 2 ^ 52 + j, ?_, ?_⟩
  · rw [decodeNormal_word k1 k2, hk]; norm_num
  · rw [decodeNormal_word j1 j2, e, hj]; norm_num

/-- The products of `dblMul384_closed` are that small. -/
example : 17 * unit384 ^ 2 ≤ 2 ^ 99 := by decide +kernel

theorem nat_of_binade {g : ℤ} {x : ℚ} (hg : Grid g x) (h1 : 2 ^ 52 * 2 ^ g ≤ x) (h2 : x ≤ 2 ^ 53 * 2 ^ g) :
    ∃ k : ℕ, x = k * 2 ^ g ∧ 2 ^ 52 ≤ k ∧ k ≤ 2 ^ 53 := by
  obtain ⟨k, rfl⟩ := hg
  have p := two_zpow_pos g
  have a : (2:ℚ) ^ 52 ≤ k := le_of_mul_le_mul_right h1 p
  have b : (k:ℚ) ≤ 2 ^ 53 := le_of_mul_le_mul_right h2 p
  have a' : (2:ℤ) ^ 52 ≤ k := by exact_mod_cast a
  have b' : k ≤ (2:ℤ) ^ 53 := by exact_mod_cast b
  lift k to ℕ using by omega
  exact ⟨k, by simp, by exact_mod_cast a', by exact_mod_cast b'⟩

/-- STATUS: For every product in the binade of `2^100`, in any rounding mode, the two words that `dblMul384_offset` takes as
given exist. -/
theorem offsetWords_exist {rnd : ℚ → ℚ} (hr : Faithful rnd) {P : ℤ} (h1 : 2 ^ 100 ≤ P) (h2 : P + 3 * 2 ^ 51 ≤ 2 ^ 101) :
    ∃ wh wl, OffsetWords rnd P wh wl := by
  have lo : (2:ℚ) ^ 100 ≤ P := by exact_mod_cast h1
  have hi : (P : ℚ) + 3 * 2 ^ 51 ≤ 2 ^ 101 := by exact_mod_cast h2
  obtain ⟨-, gh, a, b, gl, -, c, d⟩ := split_offset hr (g := 48) (by norm_num) (by norm_num) (P := P) (Grid.int P)
    (by norm_num at lo ⊢; linarith) (by norm_num at hi ⊢; linarith)
  obtain ⟨k, hk, k1, k2⟩ := nat_of_binade gh a b
  obtain ⟨j, hj, j1, j2⟩ := nat_of_binade gl (by simpa using c) (by simpa using d)
  refine ⟨1122 * 2 ^ 52 + k, 1074 * 2 ^ 52 + j, ?_, ?_⟩
  · rw [decodeNormal_word k1 k2, hk]; norm_num
  · rw [decodeNormal_word j1 j2, hj]; norm_num

/-! ## Bounds that cannot be raised -/

private instance (L T m x) : Decidable (Mag L T m x) := by unfold Mag; infer_instance

/-- STATUS: Nine limbs of 58 bits: factors of 16 units each meet the bound of `nine_mul`, and factors of 2 and 137 units give a
column that leaves 128 bits. -/
theorem nine_mul_edge : (Mag 9 unit9 16 fun i => 16 * unit9 i) ∧
    Mag 9 unit9 2 (fun i => 2 * unit9 i) ∧ Mag 9 unit9 137 (fun i => 137 * unit9 i) ∧
    ∃ k < 9, 2 ^ 128 ≤ mixMul 521 9 (fun i => 2 * unit9 i) (fun i => 137 * unit9 i) k := by decide +kernel

/-- STATUS: Eleven limbs on 52-bit multipliers: with a left factor of eight units the doubled limbs lose bit 52 and the product
is wrong. -/
theorem ifma_mul_edge :
    let a := fun i => (8 * unitS 521 11 13 i).toNat
    let b := fun i => (unitS 521 11 13 i).toNat
    mixVal 521 11 (ifmaCol 521 11 a b) % (2 ^ 521 - 1) ≠ mixVal 521 11 (up a) * mixVal 521 11 (up b) % (2 ^ 521 - 1) := by
  decide +kernel

/-- STATUS: P-384, on words: `reduce384W` is right for twelve full words under `h = 2^32 - 2`, and wrong for `h = 2^32`. -/
theorem reduce384W_edge :
    wval (reduce384W (List.replicate 12 (-1)) (2 ^ 32 - 2) (2 ^ 32 - 1))
      = (2 ^ 768 - 1 + 2 ^ 768 * (2 ^ 32 - 2) + 2 ^ 384 - delta384) % params384.p ∧
    wval (reduce384W (List.replicate 12 0) (2 ^ 32) (2 ^ 32 + 1))
      ≠ (2 ^ 768 * 2 ^ 32 + 2 ^ 384 - delta384) % params384.p := by
  decide +kernel

/-- STATUS: The bound of `zero_flag58` is sharp: with `2^59 - 1` as the lowest limb, the value `p` has `2^58 - 2` as limb 3. -/
theorem zero_flag58_sharp : hornerN (2 ^ 58) [2 ^ 59 - 1, 2 ^ 59 - 2, 2 ^ 59 - 2, 2 ^ 58 - 2, 2 ^ 58 - 1, 2 ^ 58 - 1, 2 ^ 58 - 1,
    2 ^ 58 - 1, 2 ^ 57 - 1] = params521.p := by decide +kernel

/-- STATUS: Two folds modulo the order of P-521 do not reduce `2^1046 - 1`. -/
theorem reduceN521two_edge : reduceN521two (2 ^ 1046 - 1) ≠ (2 ^ 1046 - 1) % params521.n := by decide +kernel

/-- STATUS: Ten limbs: one ripple of carries can lose the value. -/
theorem one_ripple_fails :
    let x : ℕ → ℤ := fun i => if i = 9 then 2 ^ 53 - 1 else if i = 8 then 2 ^ 52 else 0
    valAt 10 (fun i => 52 * i) (ripple tenWidth x (x 9 / 2 ^ 53)) % (2 ^ 521 - 1)
      ≠ valAt 10 (fun i => 52 * i) x % (2 ^ 521 - 1) := by
  decide +kernel

/-! ## The roots of two -/

set_option exponentiation.threshold 600 in
set_option maxRecDepth 4000 in
/-- STATUS: Modulo `2^521 - 1`, the weight of limb `i` is `t ^ f i` with `t = 2^379` for eleven limbs and `t = 2^304` for
twelve. -/
theorem root_379_304 : (∀ i, ((2 : ZMod (2 ^ 521 - 1)) ^ 379) ^ mixIdx 521 11 i = 2 ^ mixPos 521 11 i) ∧
    ∀ i, ((2 : ZMod (2 ^ 521 - 1)) ^ 304) ^ mixIdx 521 12 i = 2 ^ mixPos 521 12 i :=
  ⟨(root_of_two (two_pow_zmod 521) (by norm_num) mix521_11_12.2.2.2.2.1).2,
   (root_of_two (two_pow_zmod 521) (by norm_num) mix521_11_12.2.2.2.2.2).2⟩

end NistP.Limbs
