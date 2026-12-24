import NistP.Models.Vartime.Sum
import NistP.Models.Common.Words
import NistP.Scalar.Comb

/-!
# P-384 on 64-bit words, variable time: the stored constant tables
-/
namespace NistP.Models.Vartime.P384Adx
open Isa NistP.Word NistP.Sched NistP.Vartime

asm_words gWords "tables/P384Adx.S" "g"
asm_words hWords "tables/P384Adx.S" "h"

/-- `n` pairs `(x, 2 y)` of six words each. -/
def pairsOf (ws : List W) (n : Nat) : List (Int × Int) :=
  (rows 12 n ws).map fun r => ((packWords (r.take 6) : Nat), (packWords (r.drop 6) : Nat))

def stored : List (List (Int × Int)) := [pairsOf gWords 256, pairsOf hWords 128]

/-- The odd multiples of `G` and of `2 ^ 192 G`, as sums of signed powers of two. -/
def oddTables : List Table := [combTable 0 1 8, combTable 192 1 7]

def halving : Scale := ⟨1, 0, ((params384.p + 1) / 2 : Nat), 0⟩

theorem stored_check : areCombs params384 halving (params384.gx, params384.gy) oddTables stored = true := by
  decide +kernel

/-- Entry `i` of table `t` as field elements. -/
def pair (t i : ℕ) : P384.F × P384.F :=
  (((stored.getD t []).getD i (0, 0)).1, ((stored.getD t []).getD i (0, 0)).2)

private theorem affN_pair {t i : ℕ} (ht : t < 2) (hi : i < 2 ^ (oddTables.getD t default).low.length) :
    Rep.affN ((oddTables.getD t default).entry i • P384.G) (pair t i).1 (pair t i).2 := by
  have h2 : 2 * (((params384.p + 1) / 2 : ℕ) : P384.F) = 1 := by
    have : ((2 * ((params384.p + 1) / 2) : ℕ) : P384.F) = ((1 : ℕ) : P384.F) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by decide +kernel)
    exact_mod_cast this
  refine ⟨_, _, holds_of_areCombs P384.G_isAff stored_check t ht i hi, ?_, ?_⟩
  · simp only [tabX, Scale.x, halving, pair, Int.cast_one, Int.cast_zero, one_mul, add_zero]
  · simp only [tabY, Scale.y, halving, pair, Int.cast_natCast, Int.cast_zero, add_zero]
    rw [← mul_assoc, h2, one_mul]

/-- STATUS: The stored tables hold 256 odd multiples of `G` and 128 of `2 ^ 192 G`. -/
theorem constants : Constants (C := P384) 192 256 128 (pair 0) (pair 1) where
  g i hi := by
    have e : ∀ i < 256, (oddTables.getD 0 default).entry i = 2 * (i : ℤ) + 1 := by decide +kernel
    rw [← e i hi]; exact affN_pair (by omega) hi
  h i hi := by
    have e : ∀ i < 128, (oddTables.getD 1 default).entry i = (2 * (i : ℤ) + 1) * 2 ^ 192 := by decide +kernel
    rw [← mul_smul, ← e i hi]; exact affN_pair (by omega) hi

/-- STATUS: P-384 on 64-bit words, variable time: with the stored tables, the field-level
model gives `Z = 0` or Jacobian coordinates of the sum, for every list of steps that passes the check. -/
theorem coreSum_shipped {two : Bool} {p₀ p₁ : P384.F × P384.F} {P₀ P₁ : P384.Point} (h₀ : IsAff P₀ p₀.1 p₀.2)
    (h₁ : two → IsAff P₁ p₁.1 p₁.2) {steps : List PosStep} {ks : List ℤ}
    (hs : checkSteps [16, if two then 16 else 0, 256, 128] ks steps) :
    let r := coreSumSigned makeSteps two p₀ p₁ (pair 0) (pair 1) steps
    SumResult 192 P₀ P₁ steps r.1 r.2.1 r.2.2 :=
  coreSumSigned_correct makeSteps_ok h₀ h₁ constants hs

end NistP.Models.Vartime.P384Adx
