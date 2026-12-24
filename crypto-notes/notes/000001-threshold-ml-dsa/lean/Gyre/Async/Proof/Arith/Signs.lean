import Gyre.Async.Proof.Arith.Plan
import Gyre.Async.Proof.Arith.SignsHint
open Common

noncomputable section
namespace Gyre.Async.Arith.Signs
open Classical Finset

theorem getD_ofFn {n : ℕ} (v : Fin n → Fq) (i : ℕ) : (List.ofFn v).getD i 0 = nth v i := by
  unfold nth
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]
  · rw [List.getD_eq_default _ _ (by simpa using h)]

theorem norm_of_int {n : ℕ} {v : Fin n → Fq} {B : ℕ} (h : ∀ i, ∃ m : ℤ, -(B : ℤ) ≤ m ∧ m ≤ B ∧ v i = m) :
    infNorm v ≤ B := infNorm_le.2 fun i => let ⟨_, h0, h1, e⟩ := h i; size_le e (by omega)

theorem low_norm (t : Vec 6 Fq) : infNorm (t - fun i => (high (t i) * 2 ^ 13 : Fq)) ≤ 4096 := by
  refine norm_of_int fun i => ?_
  have h0 : (0 : ℤ) ≤ (t i).val := Int.natCast_nonneg _
  have hh : (high (t i) : ℤ) * 8192 = (t i).val - modpm (t i).val 8192 := by (rewrite [high_fun]; beta_reduce; unfold modpm); split_ifs <;> omega
  refine ⟨modpm (t i).val 8192, by unfold modpm; split_ifs <;> omega, by unfold modpm; split_ifs <;> omega, ?_⟩
  have h2 := congrArg (Int.cast : ℤ → Fq) hh
  push_cast at h2
  rw [ZMod.natCast_zmod_val] at h2
  rw [Pi.sub_apply]
  linear_combination -h2

theorem w1_back (d : Vec 6 Fq) (w : Vec 6 (ZMod 16)) (k : Fin (6 * 256)) :
    (((nth (pack 308 5 16 (digits d w + 1 - 1)) (k / 5)).val / 16 ^ (k % 5 : ℕ) % 16 : ℕ) : ZMod 16) + 1 - (d k).val
      = w k := by
  rw [add_sub_cancel_right, pack_digit (v := digits d w) (a := fun k => (w k + (d k).val - 1).val)
    (fun _ => rfl) (fun _ => ZMod.val_lt _) (by norm_num) (by norm_num) (by norm_num), ZMod.natCast_zmod_val]
  ring

end Gyre.Async.Arith.Signs
