import Refine.MoulinHelped.Core.Statement.Readings.Fields
import Rust.Std.DefaultsSpec
import Rust.Std.SpecFuns
open Moulin.Proof
/-! # The score of an offset, at the margin 122 -/
namespace Refine.Helped.Steer
open Rust moulin_core
open Finset Shared.Games

def cost (p : ℕ) : ℕ :=
  let off := (p + 512) % 2 ^ 16 % 1024
  let far := if off < 512 then 512 - off else off - 512
  let past := if far < 390 then 0 else far - 390
  past * past
theorem cost_le (p : ℕ) : cost p ≤ 122 ^ 2 := by
  unfold cost; simp only
  refine (Nat.mul_self_le_mul_self (n := 122) ?_).trans (by norm_num)
  split_ifs <;> omega
theorem cost_eq (p : ℕ) (x : ZMod (2 ^ 14)) (h : (p : ZMod (2 ^ 14)) = x) :
    (cost p : ℤ) = max 0 (((122 : ℕ) : ℤ) - 512 + |((x.val + 512) % 1024 : ℕ) - (512 : ℤ)|) ^ 2 := by
  have e : (x.val + 512) % 1024 = (p + 512) % 2 ^ 16 % 1024 := by rw [← h, ZMod.val_natCast]; omega
  rw [e, cost, Nat.cast_mul, ← sq]
  have : (p + 512) % 2 ^ 16 % 1024 < 1024 := Nat.mod_lt _ (by decide)
  generalize (p + 512) % 2 ^ 16 % 1024 = off at *
  refine congrArg (· ^ 2) ?_
  rcases abs_cases ((off : ℤ) - 512) with a | a <;> rw [a.1] <;> split_ifs <;> omega
theorem cost_congr {p p' : ℕ} (h : (p : ZMod (2 ^ 14)) = (p' : ℕ)) : cost p = cost p' := by
  exact_mod_cast (cost_eq p _ h).trans (cost_eq p' _ rfl).symm

theorem sum_rows {M : Type} [AddCommMonoid M] (F : ℕ → ℕ → M) :
    ∑ l ∈ range 6, ∑ n ∈ range 256, F l n = ∑ m : Fin (6 * 256), F m.divNat m.modNat := by
  rw [← Fin.sum_univ_eq_sum_range fun l => ∑ n ∈ range 256, F l n]
  simp only [← Fin.sum_univ_eq_sum_range (F _)]
  rw [← Fintype.sum_prod_type', ← finProdFinEquiv.symm.sum_comp]; rfl
def score (P : Digits) : ℕ := ∑ m, cost (P m).val
theorem score_eq {r : Row} (hr : r.near = 122) (P : Digits) : Moulin.Proof.score r P = score P := by
  rw [Moulin.Proof.score, hr, score, Nat.cast_sum]
  exact sum_congr rfl fun m _ => (cost_eq _ _ (ZMod.natCast_zmod_val _)).symm
theorem score_rows (P : Digits) (p : ℕ → ℕ → ℕ)
    (h : ∀ m : Fin (6 * 256), (p m.divNat m.modNat : ZMod (2 ^ 14)) = P m) :
    ∑ l ∈ range 6, ∑ n ∈ range 256, cost (p l n) = score P := by
  rw [sum_rows fun l n => cost (p l n), score]
  exact sum_congr rfl fun m _ => cost_congr ((h m).trans (ZMod.natCast_zmod_val _).symm)
theorem costs_le (p : ℕ → ℕ) (n : ℕ) : ∑ i ∈ range n, cost (p i) ≤ n * 122 ^ 2 := by
  simpa using sum_le_card_nsmul (range n) _ _ fun i _ => cost_le (p i)
theorem rows_le (p : ℕ → ℕ → ℕ) (n : ℕ) : ∑ l ∈ range n, ∑ i ∈ range 256, cost (p l i) ≤ n * (256 * 122 ^ 2) := by
  simpa using sum_le_card_nsmul (range n) _ _ fun l _ => costs_le (p l) 256
theorem score_lt (P : Digits) : score P < 2 ^ 25 :=
  (sum_le_card_nsmul univ _ _ fun m _ => cost_le (P m).val).trans_lt (by simp)
end Refine.Helped.Steer
