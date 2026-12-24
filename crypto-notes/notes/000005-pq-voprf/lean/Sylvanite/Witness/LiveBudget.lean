import Sylvanite.Spec.Claims.Rom
import Sylvanite.Spec.Final.Defined
import Sylvanite.Spec.Lemmas.Math.Oracle.Basic
/-! The games of `live` admit the calls that they judge, at a bound far below 1, and POPRIV1 swaps the inputs. -/
open ENNReal
namespace Sylvanite.Witness.LiveBudget
open Final Final.Scheme Final.Model
open Sylvanite.Comp hiding pure bind

/-- A key, a direct evaluation, a watched session and a relayed one. -/
def four {L} (t x : Final.Bytes) (xs : List Final.Bytes) : Rom.Adv Srv (Srv.Ans L) Unit :=
  .query (.inr (.key none)) fun _ => .query (.inr (.value 0 t x)) fun _ => .query (.inr (.session 0 t xs true)) fun _ =>
    .query (.inr (.start 0 t xs)) fun _ => .pure ()
def count : Count := ⟨0, 1, 0, 0, 1, 0, 2, 0, 0, 0, 0⟩

theorem four_within {L} (t x xs) : AtServers (four (L := L) t x xs) count := by
  have h (w : (Rom.E ⊕ Final.Bytes) ⊕ Srv → ℕ) (n) (e : n = w (.inr (.key none)) + (w (.inr (.value 0 t x)) +
      (w (.inr (.session 0 t xs true)) + (w (.inr (.start 0 t xs)) + 0)))) : (four (L := L) t x xs).Cost w n :=
    e ▸ .query _ _ _ fun _ => .query _ _ _ fun _ => .query _ _ _ fun _ => .query _ _ _ fun _ => .pure ..
  constructor <;> exact h _ _ rfl

theorem four_bound (s : SuiteId) : failBound s.row.blindBits s.row.tagBits count count.work ≤ 4 / 2 ^ 77 := by
  have e (a k : ℕ) (h : a * 2 ^ 77 ≤ 2 ^ k) : (a : ℝ≥0∞) / 2 ^ k ≤ 1 / 2 ^ 77 := by
    rw [ENNReal.div_le_iff (by simp) (by simp), one_div, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    exact_mod_cast h
  have := add_le_add (add_le_add (add_le_add (e count.session s.row.blindBits (by cases s <;> decide +kernel))
    (e count.work s.row.tagBits (by cases s <;> decide +kernel))) (e (count.work ^ 2) 442 (by decide +kernel)))
    (e (count.key + count.session) 230 (by decide +kernel))
  simp only [Nat.cast_pow, Nat.cast_add, ← ENNReal.add_div] at this
  exact this.trans_eq (by norm_num)

/-- Against servers that show the inputs, the first session is that of `x_b` and the outputs keep their order. -/
theorem each_swaps {Q R L} {M : Model Q R} (H : ∀ q, SumR (SumR M.RE R) (Srv.Ans L) q) (i t x₀ x₁ b) (e : SameLengths x₀ x₁)
    (h : ∀ xs, H (.inr (.session i t xs true)) = ([], some xs.flatten, none, some xs)) :
    (transEach (M := M) b (.trans i t x₀ x₁) ()).eval H = PMF.pure (some (([], some (if b then x₁ else x₀).flatten, none),
      ([], some (if b then x₀ else x₁).flatten, none), some x₀, some x₁), ()) := by
  cases b <;> simp [transEach, e, call, h]

end Sylvanite.Witness.LiveBudget
