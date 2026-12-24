import Model.Sign.VecSum
import Model.Sign.MLDSA
set_option linter.unusedSectionVars false
namespace Sig
open Lean.Grind

def tTilde (a : Int) (κ : Nat) : Int := (a + 𝐪 * κ) % 𝐏

def Below (τ : Int) : Prop := τ < 2 ^ 20 * 𝐪

instance (τ : Int) : Decidable (Below τ) := inferInstanceAs (Decidable (_ < _))

def NoWrapKey (m : Int) : Prop := 𝐏 > (2 ^ 20 + m) * 𝐪

theorem noWrapKey_iff (m : Int) : NoWrapKey m ↔ m ≤ 917504 := by unfold NoWrapKey; omega

theorem noWrapKey_printed : NoWrapKey 2560 ∧ NoWrapKey 9600 := by
  constructor <;> rw [noWrapKey_iff] <;> decide

theorem openKey_pass_iff {m a : Int} {κ : Nat} (hm : NoWrapKey m) (ha : -(m * 𝐪) ≤ a ∧ a ≤ m * 𝐪)
    (hκ : κ < 2 ^ 20) :
    (Below (tTilde a κ) ↔ 0 ≤ a + 𝐪 * κ ∧ a + 𝐪 * κ < 2 ^ 20 * 𝐪) ∧
    (Below (tTilde a κ) → tTilde a κ = a + 𝐪 * κ ∧ tTilde a κ % 𝐪 = a % 𝐪) := by
  unfold NoWrapKey at hm
  have h : (tTilde a κ = a + 𝐪 * κ ∧ 0 ≤ a + 𝐪 * κ) ∨ (tTilde a κ = a + 𝐪 * κ + 𝐏 ∧ a + 𝐪 * κ < 0) := by
    unfold tTilde; omega
  unfold Below
  rcases h with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] <;> omega

theorem count_lt (N k : Nat) : sumTo N (fun i => (iv (i < k) : Int)) = ((min N k : Nat) : Int) := by
  induction N with
  | zero => simp [sumTo_zero]
  | succ N ih =>
    rw [sumTo_succ, ih]
    by_cases e : N < k
    · rw [iv_true e]; omega
    · rw [iv_false e]; omega

theorem mul_abs_le {x y a b : Int} (hx : -a ≤ x ∧ x ≤ a) (hy : -b ≤ y ∧ y ≤ b) :
    -(a * b) ≤ x * y ∧ x * y ≤ a * b := by
  have h1 := Int.mul_nonneg (show 0 ≤ a - x by omega) (show 0 ≤ b - y by omega)
  have h2 := Int.mul_nonneg (show 0 ≤ a + x by omega) (show 0 ≤ b + y by omega)
  have h3 := Int.mul_nonneg (show 0 ≤ a - x by omega) (show 0 ≤ b + y by omega)
  have h4 := Int.mul_nonneg (show 0 ≤ a + x by omega) (show 0 ≤ b - y by omega)
  constructor <;> grind

end Sig
