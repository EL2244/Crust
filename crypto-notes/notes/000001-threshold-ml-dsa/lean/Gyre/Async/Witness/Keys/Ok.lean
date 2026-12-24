import Gyre.Async.Statement.Game.Simulator
import Gyre.Async.Witness.Keys.Base
/-! # A setup from key generation on that passes the test on eps, and the size of the first cost terms

This module defines `kgSetup`, a setup over `K48` from key generation on. It has four parties, 0 to 3, on the
committee `r4`. Party 3 is corrupt, `L` has degree 48, and `wide` bounds eps.

Every committee of the form that the specification fixes passes the game's test of eps under `wide`. Take any setup
with eps at most `wide`, and q and a up to 2^64. Then the first terms of `Setup.cost` lie below 2^-150. -/
open Common
noncomputable section
namespace Gyre.Async.Game.Wit
open Gyre.Async.Arith Classical
open Gyre.Async.Base
open Gyre.Async.Game (K48)
open Gyre.Async.Wit48

/-- A bound on eps, in units of q^-16, that serves every committee of the form that the specification fixes. It equals
2^50 · q^4. -/
def wide : ℕ := 2 ^ 50 * q ^ 4
set_option exponentiation.threshold 400 in
theorem wide_serves (r : Committee ℕ) (hn : r.n ≤ 128) (hf : 2 * r.f + 1 ≤ r.t) (ht : r.t ≤ r.n) :
    Luck.epsNum r.n r.f r.t * q ^ (16 - degree r) ≤ wide := by
  have he := epsNum_le r.n r.f r.t
  have h1 := min_le_left r.f (r.n - r.t)
  have h2 := min_le_right r.f (r.n - r.t)
  unfold degree wide Committee.a
  generalize min r.f (r.n - r.t) = a at *
  split_ifs with h
  · refine Nat.mul_le_mul_right _ (he.trans ?_)
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 28 (Nat.pow_le_pow_left h 2))
      (Nat.pow_le_pow_right two_pos (show r.f + a + 1 ≤ 25 by omega))).trans (by norm_num)
  · rw [Nat.sub_self, pow_zero, mul_one]
    exact he.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left 28 (Nat.pow_le_pow_left (show r.t + a ≤ 128 by omega) 2))
      (Nat.pow_le_pow_right two_pos (show r.f + a + 1 ≤ 86 by omega))).trans (by norm_num [q]))
theorem resolve_committee {L : Type} [Field L] [Algebra Fq L] {p : Setup L} (he : p.eps = wide) {τ ς σ pid} (r : Committee ℕ)
    (hn : r.n ≤ 128) (hf : 2 * r.f + 1 ≤ r.t) (ht : r.t ≤ r.n) :
    p.resolve τ ς σ (.approve pid (.committee r)) = some (.approve pid (.committee r)) := by
  simp only [Setup.resolve, he, wide_serves r hn hf ht, if_true]
attribute [irreducible] wide
/-- The setup over `K48` from key generation on. It takes `textSetup` and makes party 3 the only corrupt party. It uses
`wide` as the bound on eps and `basesOf48` as the bases. -/
def kgSetup : Setup K48 := ⟨{ textSetup with cor := fun p => decide (p = 3) }, 1, 24, wide, fun _ => 0, basesOf48⟩
theorem kgSetup_ok : kgSetup.Ok := ⟨le_rfl, by decide, le_rfl, by decide, basesOf48_dim⟩

set_option exponentiation.threshold 400 in
theorem first_le {L : Type} [Field L] [Algebra Fq L] (p : Setup L) (he : p.eps ≤ wide)
    {qc a : ℕ} (hq : qc ≤ 2 ^ 64) (ha : a ≤ 2 ^ 64) :
    ((91 * (qc + a) * p.eps : ℕ) : ℝ) / q ^ 16 + (qc : ℝ) / 2 ^ 256 ≤ 1 / 2 ^ 150 := by
  have hb : 91 * (qc + a) * p.eps * 2 ^ 151 ≤ q ^ 16 := calc
    _ ≤ 91 * (2 ^ 64 + 2 ^ 64) * wide * 2 ^ 151 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add hq ha)) he)
    _ ≤ _ := by unfold wide; norm_num [q]
  have h1 : ((91 * (qc + a) * p.eps : ℕ) : ℝ) / q ^ 16 ≤ 1 / 2 ^ 151 := by
    rw [div_le_div_iff₀ (by norm_num [q]) (by positivity), one_mul]
    exact_mod_cast hb
  have h2 : (qc : ℝ) / 2 ^ 256 ≤ 1 / 2 ^ 151 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (qc : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hq
    nlinarith [show (2 : ℝ) ^ 64 * 2 ^ 151 ≤ 2 ^ 256 by norm_num]
  calc _ ≤ (1 : ℝ) / 2 ^ 151 + 1 / 2 ^ 151 := add_le_add h1 h2
    _ = 1 / 2 ^ 150 := by norm_num
theorem kgSetup_eps : kgSetup.eps ≤ wide := le_rfl
end Gyre.Async.Game.Wit
