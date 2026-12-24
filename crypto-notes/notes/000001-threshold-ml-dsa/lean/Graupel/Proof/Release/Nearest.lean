import Graupel.Proof.Delivery.TieCloseCentre
import Graupel.Proof.Release.Plan
import Graupel.Proof.Top.NumRanged
import Graupel.Proof.TwoUpFit
/-! # Graupel: a ciphertext with a small error is read as the constant that it holds -/
noncomputable section
namespace Graupel.Release
open Classical Finset Function Common
open Graupel.Proof Graupel.Proof.Two.Up
theorem nearest_eq {m k : ℕ} (hk : k < m) {x : ZQ} {e : ℝ} (h : EqModOne x (k / m + e)) (small : |e| * (2 * m) < 1) :
    nearest m x = k := by
  obtain ⟨z, hz⟩ := (Up.aims_val x).differ h
  have Q0 : (0 : ℝ) < realQ := by norm_num [realQ]
  have m0 : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_le k).trans_lt hk
  unfold nearest
  set n := (2 * m * x.val + Q) / (2 * Q)
  have h1 : (2 * realQ * n : ℝ) ≤ 2 * m * x.val + realQ := by rw [← q6]; exact_mod_cast Nat.mul_div_le _ _
  have h2 : (2 * m * x.val + realQ : ℝ) < 2 * realQ * (n + 1) := by
    rw [← q6]; exact_mod_cast Nat.lt_mul_div_succ _ (Nat.pos_of_ne_zero (mul_ne_zero two_ne_zero (NeZero.ne Q)))
  have val : (m * x.val : ℝ) = realQ * (k + m * e + m * z) := by
    rw [div_eq_iff Q0.ne'] at hz; rw [hz]; field_simp
  obtain ⟨lo, hi⟩ := abs_lt.1 (show |2 * m * e| < 1 by rw [abs_mul, abs_of_pos (by positivity)]; linarith)
  have a : ((n : ℤ) : ℝ) < (k + m * z + 1 : ℤ) := by
    push_cast; refine lt_of_mul_lt_mul_left ?_ (show 0 ≤ 2 * realQ by positivity); nlinarith
  have b : ((k + m * z : ℤ) : ℝ) < (n + 1 : ℤ) := by
    push_cast; refine lt_of_mul_lt_mul_left ?_ (show 0 ≤ 2 * realQ by positivity); nlinarith
  have e : (n : ℤ) = k + m * z := by have := Int.cast_lt.1 a; have := Int.cast_lt.1 b; omega
  have : ((n % m : ℕ) : ℤ) = k := by
    rw [Int.natCast_mod, e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hk)]
  exact_mod_cast this
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} {κ : Proof.Up.Keys E}
theorem const_nearest (unit : S.coef 1 0 = 1) {m k : ℕ} (hk : k < m) {ct cap low} (h : S.Const κ ct (k / m) cap low) (c : 0 ≤ cap)
    (l : 0 ≤ low) (small : cap ≤ 1 / 2 ^ 100 ∧ low ≤ 1 / 2 ^ 100) (most : m ≤ 2 ^ 40) : nearest m (S.coef (S.phase κ ct) 0) = k := by
  obtain ⟨v, J, N, e, j, a1, a2, -⟩ := h
  obtain ⟨y, hy, a1⟩ := Up.Sums.one_value a1 c
  obtain ⟨y', hy', a2⟩ := Up.Sums.one_value (r := 0) a2 l
  have at0 : S.coef (S.phase κ ct) 0 = v + S.coef N 0 := by
    rw [e, map_add, map_add, Algebra.algebraMap_eq_smul_one, map_smul]; simp [unit, j.1]
  have most' : (m : ℝ) ≤ 2 ^ 40 := by exact_mod_cast most
  refine nearest_eq hk (e := y + y') (by simpa only [at0, zero_add, add_assoc] using a1.add a2) ?_
  have := (abs_add_le _ _).trans (add_le_add (hy.trans small.1) (hy'.trans small.2))
  exact (mul_le_mul this (mul_le_mul_of_nonneg_left most' zero_le_two) (by positivity) (by positivity)).trans_lt (by norm_num)
/-- Ciphertexts within the bounds on phases are read as v and as 1 - b. -/
theorem reads_both (unit : S.coef 1 0 = 1) {ct ct'} {v l' : Fin P4} {b : Bool}
    (h : S.Const κ ct (v.val / P4) (2 ^ (-101.49 : ℝ) - 1 / realQ) (2 ^ (-122.55 : ℝ)))
    (h' : S.Const κ ct' ((if b then 0 else 1) / P) (24 * 2 ^ (-123 : ℝ)) (2 ^ (-127.9 : ℝ))) :
    nearest P4 (S.coef (S.phase κ ct) 0) = l' ∧ nearest P (S.coef (S.phase κ ct') 0) = 0 ↔ l' = v ∧ b := by
  have Q0 : 0 ≤ 1 / realQ := by norm_num [realQ]
  have s1 := Flood.two_small (k := 101.49) 100 (by norm_num); have s2 := Flood.two_small (k := 122.55) 100 (by norm_num)
  have s3 := Flood.two_small (k := 123) 105 (by norm_num); have s4 := Flood.two_small (k := 127.9) 100 (by norm_num)
  rw [const_nearest unit v.2 h Two.Up.Sums.room (by positivity) ⟨by linarith, s2⟩ (by decide),
    const_nearest (k := if b then 0 else 1) unit (by cases b <;> decide) (by cases b <;> simpa using h') (by positivity)
      (by positivity) ⟨by linarith, s4⟩ (by decide)]
  cases b <;> simp [Fin.ext_iff, eq_comm]
theorem holds_iff (unit : S.coef 1 0 = 1) (ex : S.Exact κ) {α k c} (j l') (ok : S.passes (S.eval κ.table α)) (good : GoodChallenge c) :
    Holds S κ κ.table j (S.eval κ.table α) k c l' ↔ l' = (Up.Sums.armed κ α k c).v ∧ (Up.Sums.armed κ α k c).accepts (rangeOf l') :=
  reads_both unit (ex.const α k c j ok good).1 ((ex.const α k c j ok good).2 _)
/-- The phase shares of T or more parties add up to the phase under the dealer's key. -/
theorem phase_sum {E : Evaluator} {T : ℕ} {ok : rowsOk.Sec} {c : Fin (T - 1) → RQ} {state : Party → State E} {S : Finset Party}
    (pos : 0 < T) (room : T ≤ #S) (h : ∀ i ∈ S, (state i).secrets.id = i ∧
      (state i).secrets.share = ringElement ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • c k) (ct : Ciphertext) :
    ∑ j ∈ S, phaseShare (state j).secrets S ct = phase ok ct := by
  have hS : S.Nonempty := card_pos.1 (by omega)
  have key := Reshare.low_dealt pos (ringElement ok) c S room 0
  beta_reduce at key
  rw [sum_eq_zero (s := univ) fun k _ => by rw [zero_pow (Nat.succ_ne_zero _)]; exact zero_smul ZQ (c k), add_zero] at key
  rw [sum_congr rfl fun j hj => show phaseShare (state j).secrets S ct = ct.2 * (lagrange S j • (ringElement ok +
      ∑ k, ((j.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • c k)) + if j = S.min' hS then ct.1 else 0 by
    rw [phaseShare, (h j hj).1, (h j hj).2, if_congr ⟨fun u => u.unique (S.isLeast_min' hS), fun e => e ▸ S.isLeast_min' hS⟩ rfl rfl],
    sum_add_distrib, sum_ite_eq', if_pos (S.min'_mem hS), ← mul_sum, phase, add_comm]
  exact congrArg (ct.1 + ct.2 * ·) key
/-- The dealer's keys with no lock secrets, which the reading of a constant does not use. -/
def plainKeys (κ : Keys) : Proof.Up.Keys engine := ⟨κ.table.below, ⟨κ.table.pk, κ.table.t, κ.s, κ.Γ, 0⟩, κ.sk, κ.ok⟩
theorem const_of (E : Evaluator) (κ : Keys) {ct r cap} {x : ℝ} (h : HoldsConstant (phase κ.ok ct) r cap (2 ^ x)) :
    (setup E 1 1 ∅).Const (plainKeys κ) ct r cap (2 ^ (x - 4)) := by
  rw [show (2 : ℝ) ^ (x - 4) = 2 ^ x / 16 by rw [Real.rpow_sub two_pos]; norm_num]
  exact (Two.Actual.junked _ _ _ E.host 1 1 ∅).2 (plainKeys κ) ct r cap _ (by positivity)
    (fun _ => (sum_eq_zero fun _ _ => zero_pow two_ne_zero).trans_le (by norm_num)) h
theorem reads_phase (E : Evaluator) (κ : Keys) {ct ct'} {v l' : Fin P4} {b : Bool}
    (h : HoldsConstant (phase κ.ok ct) (v.val / P4) (2 ^ (-101.49 : ℝ) - 1 / Q) (2 ^ (-118.55 : ℝ)))
    (h' : HoldsConstant (phase κ.ok ct') ((if b then 0 else 1) / P) (24 * 2 ^ (-123 : ℝ)) (2 ^ (-123.9 : ℝ))) :
    nearest P4 (coefficients (phase κ.ok ct) 0) = l' ∧ nearest P (coefficients (phase κ.ok ct') 0) = 0 ↔ l' = v ∧ b := by
  have a1 := const_of E κ h; have a2 := const_of E κ h'
  rw [q6, show (-118.55 - 4 : ℝ) = -122.55 by norm_num] at a1
  rw [show (-123.9 - 4 : ℝ) = -127.9 by norm_num] at a2
  exact reads_both (S := setup E 1 1 ∅) (κ := plainKeys κ) (Two.Actual.fits _ _ _ E.host 1 1 ∅ le_rfl (by decide) one_pos).unit a1 a2
end Graupel.Release
