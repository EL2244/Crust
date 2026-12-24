import Refine.Pingo.Proof.Draws.Wide
import Refine.Pingo.Proof.Squares.Words
import Refine.Glaze.Proof.Rotation.Loops
/-! # The chance to keep a value -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Glaze (Runs firstKept draws retry)
open _root_.Pingo.Squares (Vectors horner variance)
open _root_.Pingo.Relation (spin adjoint)
namespace Rn
open Rust.Scalar Real

def keepList : List ℤ := [503709246968708096794221, 503709246968708096794221, 251854623484354048397110, 83951541161451349465703,
  20987885290362837366425, 4197577058072567473285, 699596176345427912214, 99942310906489701744, 12492788863311212718,
  1388087651479023635, 138808765147902363, 12618978649809305, 1051581554150775, 80890888780828, 5777920627202, 385194708480,
  24074669280, 1416157016, 78675389, 4140809, 207040, 9859]
def near : ℚ := ∑ m ∈ Finset.range 34, (-1793 / 2048 : ℚ) ^ m / m.factorial
theorem exp_near : |exp (-7 / 8 - 1 / 2048) - near| ≤ 1 / 2 ^ 120 := by
  have := Real.exp_bound (x := (-1793 / 2048 : ℝ)) (by norm_num [abs_le]) (n := 34) (by norm_num)
  rw [show (-7 / 8 - 1 / 2048 : ℝ) = -1793 / 2048 by norm_num]
  unfold near; push_cast
  refine this.trans ?_
  have : |(-1793 / 2048 : ℝ)| ^ 34 ≤ 1 := pow_le_one₀ (abs_nonneg _) (by norm_num [abs_le])
  refine (mul_le_of_le_one_left (by positivity) this).trans ?_
  norm_num [Nat.factorial]
theorem keep_pin : (List.ofFn fun k : Fin 22 => ⌊2 ^ 80 * exp (-7 / 8 - 1 / 2048) / k.val.factorial⌋) = keepList := by
  have t : ∀ k : Fin 22, (keepList[k.val]! : ℚ) ≤ 2 ^ 80 * (near - 1 / 2 ^ 120) / k.val.factorial ∧
      2 ^ 80 * (near + 1 / 2 ^ 120) / k.val.factorial < keepList[k.val]! + 1 := by decide +kernel
  have e : ∀ k : Fin 22, ⌊2 ^ 80 * exp (-7 / 8 - 1 / 2048) / k.val.factorial⌋ = keepList[k.val]! := fun k => by
    have h1 : ((keepList[k.val]! : ℚ) : ℝ) ≤ ((2 ^ 80 * (near - 1 / 2 ^ 120) / k.val.factorial : ℚ) : ℝ) := Rat.cast_le.2 (t k).1
    have h2 : ((2 ^ 80 * (near + 1 / 2 ^ 120) / k.val.factorial : ℚ) : ℝ) < ((keepList[k.val]! + 1 : ℚ) : ℝ) := Rat.cast_lt.2 (t k).2
    generalize keepList[k.val]! = N at h1 h2 ⊢
    push_cast at h1 h2
    have a := abs_le.1 exp_near
    have f : (0 : ℝ) < k.val.factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
    rw [Int.floor_eq_iff]
    exact ⟨h1.trans (div_le_div_of_nonneg_right (by linarith [a.1]) f.le),
      lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith [a.2]) f.le) h2⟩
  rw [funext e]; decide +kernel
/-- The argument of the series. -/
def arg (y f : ℤ) : ℤ := (2 * y * f * 2 ^ 64 - f ^ 2 + 897 * 2 ^ 126) / 2 ^ 57
theorem keepOf_iff (c y : ℤ) (coin : ℕ) : (coin : ℝ) < 2 ^ 80 * Scores.keepOf c y ↔
    (coin : ℤ) < horner keepList (arg y (c - (c + 2 ^ 63) / 2 ^ 64 * 2 ^ 64)) 80 := by
  unfold Scores.keepOf arg
  dsimp only
  rw [keep_pin, mul_div_cancel₀ _ (by positivity)]
  exact_mod_cast Iff.rfl
theorem horner_le (c : List ℤ) (hc : ∀ a ∈ c, 0 ≤ a) (x : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ 2 ^ 80) : 0 ≤ horner c x 80 ∧ horner c x 80 ≤ c.sum := by
  induction c with
  | nil => simp [horner]
  | cons a l ih =>
    obtain ⟨i1, i2⟩ := ih fun b hb => hc b (List.mem_cons_of_mem _ hb)
    have := hc a List.mem_cons_self
    have e : horner (a :: l) x 80 = a + horner l x 80 * x / 2 ^ 80 := rfl
    have p : 0 ≤ horner l x 80 * x / 2 ^ 80 := Int.ediv_nonneg (mul_nonneg i1 h0) (by norm_num)
    have q : horner l x 80 * x / 2 ^ 80 ≤ horner l x 80 := Int.ediv_le_of_le_mul (by norm_num) (mul_le_mul_of_nonneg_left h1 i1)
    rw [e, List.sum_cons]; constructor <;> linarith
theorem arg_mem {y f : ℤ} (hy : |y| ≤ 212) (hf : |f| ≤ 2 ^ 63) : arg y f = y * f * 2 ^ 8 + -(f * f) / 2 ^ 57 + 897 * 2 ^ 69 ∧
    |y * f| ≤ 212 * 2 ^ 63 ∧ 0 ≤ f * f ∧ f * f ≤ 2 ^ 126 ∧ 0 ≤ arg y f ∧ arg y f < 2 ^ 80 := by
  have a : |y * f| ≤ 212 * 2 ^ 63 := by rw [abs_mul]; exact mul_le_mul hy hf (abs_nonneg _) (by norm_num)
  have b : f * f ≤ 2 ^ 126 := by rw [← abs_mul_abs_self]; exact (mul_le_mul hf hf (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have c := mul_self_nonneg f
  have e : arg y f = y * f * 2 ^ 8 + -(f * f) / 2 ^ 57 + 897 * 2 ^ 69 := by
    unfold arg
    rw [show 2 * y * f * 2 ^ 64 - f ^ 2 + 897 * 2 ^ 126 = -(f * f) + (y * f * 2 ^ 8 + 897 * 2 ^ 69) * 2 ^ 57 by ring,
      Int.add_mul_ediv_right _ _ (by norm_num)]; ring
  have := abs_le.1 a
  refine ⟨e, a, c, b, ?_, ?_⟩ <;> rw [e] <;> generalize y * f = p at * <;> generalize f * f = s at * <;> omega

theorem mul_spec (a b : U128) (ha : a.val < 2 ^ 81) (hb : b.val < 2 ^ 81) : round.mul a b ⦃ r => r.val = a.val * b.val / 2 ^ 80 ⦄ := by
  unfold round.mul
  simp only [lift, bind_tc_ok]
  step as ⟨i1, e1⟩
  step as ⟨i3, e3⟩
  step as ⟨i9, e9⟩
  step as ⟨i12, e12⟩
  step as ⟨i13, e13⟩
  simp only [core.num.U128.wrapping_add_val_eq, core.num.U128.wrapping_mul_val_eq, core.num.U64.wrapping_mul_val_eq, UScalar.cast_val_eq,
    size_eq, UScalarTy.numBits, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, U128.size, U128.numBits] at *
  rw [e1, e3] at *
  have h1 : a.val / 2 ^ 64 < 2 ^ 17 := by omega
  have h2 : b.val / 2 ^ 64 < 2 ^ 17 := by omega
  have h3 : a.val % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
  have h4 : b.val % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
  have da := Nat.div_add_mod a.val (2 ^ 64)
  have db := Nat.div_add_mod b.val (2 ^ 64)
  generalize a.val / 2 ^ 64 = a1 at *
  generalize b.val / 2 ^ 64 = b1 at *
  generalize a.val % 2 ^ 64 = a0 at *
  generalize b.val % 2 ^ 64 = b0 at *
  have p1 : a1 * b0 < 2 ^ 81 := by nlinarith
  have p2 : a0 * b1 < 2 ^ 81 := by nlinarith
  have p3 : a0 * b0 < 2 ^ 128 := by nlinarith
  have p4 : a1 * b1 < 2 ^ 34 := by nlinarith
  have e : a.val * b.val = a1 * b1 * 2 ^ 128 + (a1 * b0 + a0 * b1) * 2 ^ 64 + a0 * b0 := by rw [← da, ← db]; ring
  have m1 : a1 % 2 ^ 64 = a1 := Nat.mod_eq_of_lt (by omega)
  have m2 : b1 % 2 ^ 64 = b1 := Nat.mod_eq_of_lt (by omega)
  have m3 : a0 % 2 ^ 128 = a0 := Nat.mod_eq_of_lt (by omega)
  have m4 : b0 % 2 ^ 128 = b0 := Nat.mod_eq_of_lt (by omega)
  have m5 : a1 % 2 ^ 128 = a1 := Nat.mod_eq_of_lt (by omega)
  have m6 : b1 % 2 ^ 128 = b1 := Nat.mod_eq_of_lt (by omega)
  simp only [m1, m2, m3, m4, m5, m6] at *
  rw [e, e12, e13, e9]
  generalize a1 * b0 = p at *
  generalize a0 * b1 = q at *
  generalize a0 * b0 = r at *
  generalize a1 * b1 = s at *
  omega
end Rn

end Refine.Pingo
