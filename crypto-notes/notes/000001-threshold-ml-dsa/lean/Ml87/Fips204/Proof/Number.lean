import Ml87.Common.MLDSA
import Fips204.Statement.Algorithms
-- A copy of `Fips204.Proof.Number` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The number of a byte string -/
namespace Fips204.Pack
open Finset Common

/-- The number whose bytes, low end first, are x. -/
def number (x : Bytes) : ℕ := Nat.ofDigits 256 (x.map Fin.val)

/-- The number whose digits in base 2^b are the first m values of v. -/
def joined (b : ℕ) (v : ℕ → ℕ) (m : ℕ) : ℕ := ∑ i ∈ range m, v i * 2 ^ (b * i)
theorem joined_succ (b v m) : joined b v (m + 1) = joined b v m + v m * 2 ^ (b * m) := sum_range_succ _ _
theorem joined_add (b v m n) : joined b v (m + n) = joined b v m + 2 ^ (b * m) * joined b (fun i => v (m + i)) n := by
  simp only [joined, sum_range_add, mul_sum]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  rw [mul_add, pow_add]; ring
theorem joined_congr {b m : ℕ} {v w : ℕ → ℕ} (h : ∀ i < m, v i = w i) : joined b v m = joined b w m :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]

@[simp] theorem number_nil : number [] = 0 := rfl
theorem number_cons (a : Fin 256) (x : Bytes) : number (a :: x) = a.val + 256 * number x := by
  simp [number, Nat.ofDigits_cons]
theorem number_append (x y : Bytes) : number (x ++ y) = number x + 256 ^ x.length * number y := by
  simp [number, Nat.ofDigits_append]
theorem number_lt (x : Bytes) : number x < 256 ^ x.length := by
  induction x with
  | nil => simp
  | cons a x ih => rw [number_cons, List.length_cons, pow_succ]; have := a.isLt; omega
theorem number_byte (x : Bytes) (j : ℕ) (h : j < x.length) : number x / 256 ^ j % 256 = x[j].val := by
  induction x generalizing j with
  | nil => simp at h
  | cons a x ih =>
    have := a.isLt
    cases j with
    | zero => simp [number_cons]
    | succ j =>
      rw [number_cons, pow_succ', ← Nat.div_div_eq_div_mul, show (a.val + 256 * number x) / 256 = number x by omega]
      exact ih j (by simpa using h)
/-- A string of the right length is bitPack of the values whose digits make its number. -/
theorem eq_bitPack {n b : ℕ} (v : Fin n → ℕ) (w : ℕ → ℕ) (hw : ∀ i : Fin n, w i = v i) (x : Bytes)
    (hl : x.length = n * b / 8) (hn : number x = joined b w n) : x = Common.bitPack b v := by
  have e : ∑ i, v i * 2 ^ (b * i.val) = number x := by
    rw [hn, joined, ← Fin.sum_univ_eq_sum_range (fun i => w i * 2 ^ (b * i))]
    exact sum_congr rfl fun i _ => by rw [hw]
  refine List.ext_getElem (by simp [Common.bitPack, hl]) fun j h1 h2 => Fin.ext ?_
  simp only [Common.bitPack, List.getElem_ofFn, Fin.val_ofNat, e]
  exact (number_byte x j h1).symm
theorem pow256 (k : ℕ) : 256 ^ k = 2 ^ (8 * k) := by rw [pow_mul]; norm_num
variable {b m acc held : ℕ} {v : ℕ → ℕ} {out : Bytes}
variable {x : Bytes} {k : ℕ}
end Fips204.Pack
