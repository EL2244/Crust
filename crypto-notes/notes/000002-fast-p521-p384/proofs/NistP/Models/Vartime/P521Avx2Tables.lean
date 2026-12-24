import NistP.Models.Vartime.P521Avx2
import NistP.Models.Common.Words
import NistP.Scalar.Comb

/-! # P-521, AVX2 design, variable time: the stored tables -/
namespace NistP.Models.Vartime.P521Avx2
open Isa NistP.Word NistP.Sched

asm_words gWords "tables/P521Avx2.S" "g"
asm_words hWords "tables/P521Avx2.S" "h"

def signed32 (v : Nat) : Int := if v < 2 ^ 31 then v else (v : Int) - 2 ^ 32

/-- Two signed limbs of 29 bits a word. -/
def limbs : List W → Int
  | [] => 0
  | w :: r => signed32 (w.toNat % 2 ^ 32) + 2 ^ 29 * signed32 (w.toNat / 2 ^ 32) + 2 ^ 58 * limbs r

def pairsOf (ws : List W) (n : Nat) : List (Int × Int) := (rows 18 n ws).map fun r => (limbs (r.take 9), limbs (r.drop 9))

def stored : List (List (Int × Int)) := [pairsOf gWords 1024, pairsOf hWords 512]

def oddTables : List Table := [combTable 0 1 10, combTable 260 1 9]

theorem stored_check : areCombs params521 ⟨1, 0, 1, 0⟩ (params521.gx, params521.gy) oddTables stored = true := by
  decide +kernel

def fixed (t i : ℕ) : P521.F × P521.F :=
  (((stored.getD t []).getD i (0, 0)).1, ((stored.getD t []).getD i (0, 0)).2)

private theorem on_fixed {t i : ℕ} (ht : t < 2) (hi : i < 2 ^ (oddTables.getD t default).low.length) :
    On ((oddTables.getD t default).entry i • P521.G) (fixed t i) 1 := by
  obtain ⟨h₁, h₂⟩ := areCombs_sound (C := P521) P521.G_isAff stored_check t ht
  rw [← h₁] at hi
  refine ⟨_, _, h₂ i ((stored.getD t []).getD i (0, 0))
    (by rw [List.getD_eq_getElem?_getD (l := stored.getD t []), List.getElem?_eq_getElem hi]; rfl), one_ne_zero, ?_, ?_⟩ <;>
  simp only [Scale.x, Scale.y, fixed, Int.cast_one, Int.cast_zero, one_mul, add_zero, one_pow, mul_one]

/-- STATUS: The first stored table holds 1,024 odd multiples of `G`. -/
theorem fixed_g : FixedOk P521.G 1024 (fixed 0) := fun i hi => by
  have e : ∀ i < 1024, (oddTables.getD 0 default).entry i = 2 * (i : ℤ) + 1 := by decide +kernel
  rw [← e i hi]; exact on_fixed (by omega) hi

/-- STATUS: The second stored table holds 512 odd multiples of `2 ^ 260 G`. -/
theorem fixed_h : FixedOk ((2 : ℤ) ^ 260 • P521.G) 512 (fixed 1) := fun i hi => by
  have e : ∀ i < 512, (oddTables.getD 1 default).entry i = (2 * (i : ℤ) + 1) * 2 ^ 260 := by decide +kernel
  rw [← mul_smul, ← e i hi]; exact on_fixed (by omega) hi

/-- STATUS: P-521, AVX2 design, variable time: with the stored table, the model gives `Z = 0` or
Jacobian coordinates of `[a] G + [b] P`. -/
theorem coreMul2_shipped {P : P521.Point} {p : P521.F × P521.F} (hP : IsAff P p.1 p.2) {a b : ℕ} (ha : a < P521.n)
    (hb : b < P521.n) :
    let r := coreMul2 (fixed 0) a b p
    r.2.2 ≠ 0 → Rep.jac (a • P521.G + b • P) r.1 r.2.1 r.2.2 :=
  coreMul2_correct hP fixed_g ha hb

/-- STATUS: The same for the sum of four multiples of half the length. -/
theorem coreHalf_shipped {P₀ P₁ : P521.Point} {p₀ p₁ : P521.F × P521.F} (a₀ : IsAff P₀ p₀.1 p₀.2)
    (a₁ : IsAff P₁ p₁.1 p₁.2) (k : ℕ → ℕ) (s : ℕ → Bool) :
    let r := coreHalf (fixed 0) (fixed 1) k s p₀ p₁
    r.2.2 ≠ 0 → Rep.jac (sgn (s 0) • k 0 • P₀ + sgn (s 1) • k 1 • P₁ + sgn (s 2) • k 2 • P521.G +
      sgn (s 3) • k 3 • (2 : ℤ) ^ 260 • P521.G) r.1 r.2.1 r.2.2 :=
  coreHalf_correct a₀ a₁ fixed_g fixed_h k s

end NistP.Models.Vartime.P521Avx2
