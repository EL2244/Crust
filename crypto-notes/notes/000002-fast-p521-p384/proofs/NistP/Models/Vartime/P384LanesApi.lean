import NistP.Models.Vartime.P384Ifma256Tables
import NistP.Models.Vartime.P384Avx512fTables
import NistP.Models.Vartime.P384Avx2Tables
import NistP.Protocol.VartimeApi

/-!
# P-384, IFMA-256, AVX-512F and AVX2 designs: the variable-time models meet the contracts for sums on public inputs
-/
set_option exponentiation.threshold 400

namespace NistP.Models.Vartime
open NistP.Vartime NistP.Curve NistP.Models.P384Avx512f

def triple (l : List P384.F) : Fast P384 := (nth l 0, nth l 1, nth l 2)

/-- The tests that precede a sum with half-size numbers; `fits` is the design's own test of `k₂ + 2 ^ 192 k₃`. If one
fails the result is inconclusive. -/
def guarded (fits : ℕ → Prop) [DecidablePred fits] (core : (ℕ → ℕ) → (ℕ → Bool) → ℕ → List P384.F)
    (k₀ k₁ k₂ k₃ : ℤ) (good : Bool) : Fast P384 :=
  if good ∧ (k₀.natAbs % 2 = 1 ∧ k₀.natAbs < 2 ^ 192) ∧ (k₁.natAbs % 2 = 1 ∧ k₁.natAbs < 2 ^ 192) ∧
      (0 ≤ k₂ ∧ k₂.natAbs < 2 ^ 192) ∧ (0 ≤ k₃ ∧ k₃.natAbs < 2 ^ 192) ∧ fits (k₂.natAbs + 2 ^ 192 * k₃.natAbs) then
    triple (core (fun t => if t = 0 then k₀.natAbs else k₁.natAbs) (fun t => if t = 0 then k₀ < 0 else k₁ < 0)
      (k₂.natAbs + 2 ^ 192 * k₃.natAbs))
  else (0, 0, 0)

def both {α : Type} (a b : α) (t : ℕ) : α := if t = 0 then a else b

private theorem isJac {P : P384.Point} {l : List P384.F} (h : ∃ X Y Z, l = [X, Y, Z] ∧ (Z ≠ 0 → Rep.jac P X Y Z))
    (hz : (triple l).2.2 ≠ 0) : IsJac P (triple l).1 (triple l).2.1 (triple l).2.2 := by
  obtain ⟨X, Y, Z, rfl, h⟩ := h
  obtain ⟨x, y, a, hZ, eX, eY⟩ := h hz
  exact ⟨hZ, x, y, a, eX, eY⟩

private theorem sum2 {f : ℕ → ℕ → P384.Point → List P384.F} (h : ∀ a < P384.n, ∀ b < P384.n, ∀ P ≠ 0,
    ∃ X Y Z, f a b P = [X, Y, Z] ∧ (Z ≠ 0 → Rep.jac (a • P384.G + b • P) X Y Z)) :
    IsSum2 (C := P384) fun a b P => triple (f a.val b.val P) := fun a b P hP hz => by
  have := isJac (h _ (ZMod.val_lt a) _ (ZMod.val_lt b) P hP) hz
  rwa [val_smul, val_smul] at this

private theorem sum4 {fits : ℕ → Prop} [DecidablePred fits]
    {f : P384.Point → P384.Point → (ℕ → ℕ) → (ℕ → Bool) → ℕ → List P384.F}
    (h : ∀ P ≠ 0, ∀ Q ≠ 0, ∀ k : ℕ → ℕ, (∀ t < 2, k t % 2 = 1 ∧ k t < 2 ^ 192) → ∀ minus w, w < 2 ^ 384 → fits w →
      ∃ X Y Z, f P Q k minus w = [X, Y, Z] ∧
        (Z ≠ 0 → Rep.jac (sgn (minus 0) • k 0 • P + sgn (minus 1) • k 1 • Q + w • P384.G) X Y Z)) :
    IsSum4 (C := P384) 192 fun k₀ k₁ k₂ k₃ good P Q => guarded fits (f P Q) k₀ k₁ k₂ k₃ good := by
  intro k₀ k₁ k₂ k₃ good P Q hP hQ hz
  simp only [guarded] at hz ⊢
  split at hz
  swap
  · exact absurd rfl hz
  rename_i g
  rw [ite_eq_left g]
  obtain ⟨hg, h₀, h₁, h₂, h₃, hf⟩ := g
  refine ⟨hg, fun _ _ _ _ => ?_⟩
  have := isJac (h P hP Q hQ _ (fun t ht => by interval_cases t <;> assumption) _ _ (by
    have : 2 ^ 384 = 2 ^ 192 * 2 ^ 192 := by decide +kernel
    have := Nat.mul_le_mul_left (2 ^ 192) (Nat.succ_le_of_lt h₃.2)
    omega) hf) hz
  have e : ∀ (k : ℤ) (R : P384.Point), sgn (decide (k < 0)) • k.natAbs • R = k • R := fun k R => by
    rw [← natCast_zsmul, smul_smul]
    congr 1
    unfold sgn; split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega
  simp only [ite_true, one_ne_zero, ite_false, e] at this
  rwa [← natCast_zsmul, show ((k₂.natAbs + 2 ^ 192 * k₃.natAbs : ℕ) : ℤ) = k₂ + k₃ * 2 ^ 192 by
    push_cast; rw [abs_of_nonneg h₂.1, abs_of_nonneg h₃.1]; ring] at this

private theorem both_aff {P Q : P384.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∀ t < 2, IsAff (both P Q t) (both (Vartime.coords P) (Vartime.coords Q) t).1 (both (Vartime.coords P) (Vartime.coords Q) t).2 := fun t ht => by
  interval_cases t
  exacts [isAff_coords hP, isAff_coords hQ]

/-- STATUS: P-384, AVX-512F design: the model of the variable-time `[a] G + [b] P`, with the stored tables,
meets the contract for sums of two multiples. -/
theorem avx512f_isSum2 : IsSum2 (C := P384) fun a b P =>
    triple (coreMul2 2⁻¹ (entryAt (doubleTables sumsWords 4)) a.val b.val (Vartime.coords P).1 (Vartime.coords P).2) :=
  sum2 (f := fun a b P => coreMul2 2⁻¹ _ a b (Vartime.coords P).1 (Vartime.coords P).2) fun _ ha _ hb _ hP =>
    coreMul2_shipped (mul_inv_cancel₀ two_ne384) (isAff_coords hP) ha hb

/-- STATUS: P-384, AVX-512F design: the model of the sum with half-size numbers, behind its tests and with the stored tables,
meets the contract for four multiples. -/
theorem avx512f_isSum4 : IsSum4 (C := P384) 192 fun k₀ k₁ k₂ k₃ good P Q => guarded (halfSigns · < 2 ^ 384)
    (fun k m w => Half.coreHalf 2⁻¹ (entryAt (doubleTables oddWords 2)) k m w (both (Vartime.coords P) (Vartime.coords Q)))
    k₀ k₁ k₂ k₃ good :=
  sum4 fun P hP Q hQ _ hk m _ _ hw =>
    coreHalf_shipped (P := both P Q) (mul_inv_cancel₀ two_ne384) (both_aff hP hQ) hk m hw

/-- STATUS: P-384, AVX2 design: the model of the variable-time `[a] G + [b] P`, with the stored tables, meets
the contract for sums of two multiples. -/
theorem avx2_isSum2 : IsSum2 (C := P384) fun a b P => triple
    (P384Avx2.coreMul2 (entryAt (doubleTables P384Avx2.mul2Words 2)) a.val b.val (Vartime.coords P).1 (Vartime.coords P).2) :=
  sum2 (f := fun a b P => P384Avx2.coreMul2 _ a b (Vartime.coords P).1 (Vartime.coords P).2) fun _ ha _ hb _ hP =>
    P384Avx2.coreMul2_shipped (isAff_coords hP) ha hb

/-- STATUS: P-384, AVX2 design: the model of the sum with half-size numbers, behind its tests and with the stored tables,
meets the contract for four multiples. -/
theorem avx2_isSum4 : IsSum4 (C := P384) 192 fun k₀ k₁ k₂ k₃ good P Q => guarded (fun _ => True)
    (P384Avx2.Half.coreHalf (both (Vartime.coords P) (Vartime.coords Q)) 3⁻¹ (entryAt (doubleTables P384Avx2.halfWords 2)))
    k₀ k₁ k₂ k₃ good :=
  sum4 fun P hP Q hQ _ hk m _ hw _ =>
    P384Avx2.coreHalf_shipped (P := both P Q) (mul_inv_cancel₀ three_ne384) (both_aff hP hQ) hk m hw

open P384Ifma256 in
/-- STATUS: P-384, IFMA-256 design: given a function that makes the tables `tab P` of a point over `p P * q P`, the model of the
variable-time `[a] G + [b] P` meets the contract for sums of two multiples. -/
theorem ifma256_isSum2 {tab : P384.Point → ℕ → ℕ → P384.F × P384.F} {p q : P384.Point → P384.F}
    (hT : ∀ P ≠ 0, ∀ j < 4, P384Ifma256.Holds (partTeeth j 0) P (tab P j) (p P * q P)) : IsSum2 (C := P384) fun a b P =>
      triple (P384Ifma256.coreMul2 (tab P) (entryAt (wordTables mul2Words 2)) (p P) (q P) a.val b.val) :=
  sum2 (f := fun a b P => P384Ifma256.coreMul2 (tab P) _ (p P) (q P) a b) fun _ ha _ hb P hP =>
    P384Ifma256.coreMul2_correct hP (hT P hP) mul2_tables ha hb

open P384Ifma256 in
/-- STATUS: P-384, IFMA-256 design: given a function that makes the tables of `P, 16 P, Q, 16 Q`, the model of the sum with
half-size numbers meets the contract for four multiples. -/
theorem ifma256_isSum4 {tab : P384.Point → P384.Point → ℕ → ℕ → P384.F × P384.F} {p q : P384.Point → P384.Point → P384.F}
    (hT : ∀ P ≠ 0, ∀ Q ≠ 0, ∀ j < 4, P384Ifma256.Holds (halfTeeth (j % 2) 0) (both P Q (j / 2)) (tab P Q j) (p P Q * q P Q)) :
    IsSum4 (C := P384) 192 fun k₀ k₁ k₂ k₃ good P Q => guarded (· ≤ P384.n)
      (P384Ifma256.coreHalf (tab P Q) (entryAt (wordTables halfWords 2)) (p P Q) (q P Q)) k₀ k₁ k₂ k₃ good :=
  sum4 fun P hP Q hQ _ hk m _ _ hw =>
    P384Ifma256.coreHalf_correct (P := both P Q) (hT P hP Q hQ) half_tables hk m hw

end NistP.Models.Vartime
