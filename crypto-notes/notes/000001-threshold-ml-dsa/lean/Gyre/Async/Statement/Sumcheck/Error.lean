import Gyre.Async.Statement.Model.Values
/-! # Per-call error shares against the specification's eps

The specification charges q_H · eps for a false dealing, sum or vector that passes its proof or check. Here eps = 28
(T + a)^2 C(d + 1, a) q^-e, the largest value over the committees in use. The specification reads eps as a rate for
each query. Outside a collision, a call has one tag and one place in one chain, so it succeeds at most at the largest
per-call rate, not at a sum of rates. This module defines the numerator of eps over |K| = q^e (`epsNum`) and shows, as
arithmetic on the specification's ranges, that it bounds the union over sets in Lemma 2 (a).

`Ranges` fixes these ranges:
- a committee of size N from 3 to 128, with counts f ≥ 1 and threshold T, where 2f + 1 ≤ T ≤ N, a = min(f, N − T) and
d = f + a;
- a session's m members with T ≤ m ≤ T + a (rule J3);
- at most 28 challenges c in box P.

On these ranges, `lemma2_le` proves 28 m^2 C(f + 1 + m − T, f + 1) ≤ `epsNum`. The per-call counts are in
Gyre.Async.Proof.Model: `luckySums_share` and `omega_share` in HidingLuck, `round_call` and `end_call` in LuckChain,
and the counts for box D in LuckDeal.

The module is arithmetic only. No lemma here checks |K| = q^e, the rule on e, or the value of eps. -/

namespace Gyre.Async.Luck

structure Ranges (n f t m c : ℕ) : Prop where
  n_ge : 3 ≤ n
  n_le : n ≤ 128
  f_ge : 1 ≤ f
  t_ge : 2 * f + 1 ≤ t
  t_le : t ≤ n
  m_ge : t ≤ m
  m_le : m ≤ t + min f (n - t)
  c_le : c ≤ 28

/-- The numerator of eps over q^e is 28 (t + a)^2 C(d + 1, a), with a = min(f, n − t) and d = f + a. Here `n` is the
committee size, `t` the threshold and `f` the count of cheaters tolerated. -/
def epsNum (n f t : ℕ) : ℕ := 28 * (t + min f (n - t)) ^ 2 * Nat.choose (f + min f (n - t) + 1) (min f (n - t))

variable {n f t m c : ℕ}

theorem choose_one (n f t : ℕ) : 1 ≤ Nat.choose (f + min f (n - t) + 1) (min f (n - t)) :=
  Nat.choose_pos (by omega)

theorem lemma2_le (h : Ranges n f t m c) : 28 * m ^ 2 * Nat.choose (f + 1 + m - t) (f + 1) ≤ epsNum n f t := by
  have hC : Nat.choose (f + 1 + m - t) (f + 1) ≤ Nat.choose (f + min f (n - t) + 1) (min f (n - t)) := by
    have e : Nat.choose (f + min f (n - t) + 1) (min f (n - t)) =
        Nat.choose (f + 1 + min f (n - t)) (f + 1) := by
      rw [show f + min f (n - t) + 1 = (f + 1) + min f (n - t) by omega]
      exact (Nat.choose_symm_add).symm
    rw [e]
    exact Nat.choose_le_choose _ (by have := h.m_le; have := h.m_ge; omega)
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.m_le 2)) hC

end Gyre.Async.Luck
