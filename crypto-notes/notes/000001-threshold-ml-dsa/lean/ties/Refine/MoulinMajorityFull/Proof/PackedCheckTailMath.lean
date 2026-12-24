import Refine.MoulinMajorityFull.Proof.PackedCheckTailParts
open Moulin MoulinMajority MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Finset Moulin.Proof
open MoulinMajority.Check (weightAt)

def tailAt (a m : ℕ) (T : ℕ → Kp) (p : ℕ) : Kp := if a ≤ p ∧ p < a + m then T (p - a) else 0

def narrow (R : Fold) (m : ℕ) : Fold := { R with size := m }

def narrowClaim (k2 a m : ℕ) (X T : ℕ → Kp) (c : Fin 8) : InnerProduct :=
  ⟨fun p => X (k2 * (p / m) + (a + p % m) % k2),
    fun p => algebraMap Fp Kp (if p / m = (a + p % m) / k2 then Check.coords (T (p % m)) c else 0), 0⟩

theorem ext_add (R : Fold) (v w : ℕ → Kp) (r : Kp) (n : ℕ) : R.ext (v + w) r n = R.ext v r n + R.ext w r n := by
  simp only [Fold.ext, Check.through, Pi.add_apply, smul_add, sum_add_distrib]

theorem H_add_y (R : Fold) (x y₀ y₁ : ℕ → Kp) (r : Kp) :
    R.H ⟨x, y₀ + y₁, 0⟩ r = R.H ⟨x, y₀, 0⟩ r + R.H ⟨x, y₁, 0⟩ r := by
  simp only [Fold.H, ext_add, mul_add, sum_add_distrib]

theorem zZ_eq : zZ = AdjoinRoot.root (Polynomial.X ^ 8 - Polynomial.C 7 : Polynomial Fp) := by
  rw [zZ, Run.elem4_eq, Fin.sum_univ_eight]; simp

theorem sum_vals4 (v : Kp) : ∑ c : Fin 8, Check.coords v c • zZ ^ (c : ℕ) = v := by
  rw [zZ_eq]
  have := Run.elem4_eq (Check.coords v)
  rw [show ofCoords (Check.coords v) = v by simp [ofCoords]] at this
  exact this.symm

theorem sum_blocksF (f : ℕ → Kp) (m n : ℕ) : ∑ h ∈ range (m * n), f h = ∑ b ∈ range n, ∑ j ∈ range m, f (m * b + j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

theorem sum_window (g : ℕ → Kp) {a m N : ℕ} (h : a + m ≤ N) :
    ∑ p ∈ range N, (if a ≤ p ∧ p < a + m then g p else 0) = ∑ o ∈ range m, g (a + o) := by
  rw [← sum_filter, show (range N).filter (fun p => a ≤ p ∧ p < a + m) = Ico a (a + m) by
    ext p; simp only [mem_filter, mem_range, mem_Ico]; omega, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

theorem tail_H (R : Fold) (hk : 0 < R.size) (X T : ℕ → Kp) (a m : ℕ) (hat : a + m ≤ R.len * R.size) (r : Kp) :
    R.H ⟨X, tailAt a m T, 0⟩ r = ∑ c : Fin 8, zZ ^ (c : ℕ) * (narrow R m).H (narrowClaim R.size a m X T c) r := by
  set k2 := R.size
  set w : ℕ → Kp := fun j => weightAt (range R.len) R.at j r
  have hx' : ∀ c o, o < m → (narrow R m).ext (narrowClaim k2 a m X T c).x r o = R.ext X r ((a + o) % k2) := by
    intro c o ho
    simp only [Fold.ext, narrow, narrowClaim, Check.through]
    refine sum_congr rfl fun j _ => ?_
    have hm : 0 < m := by omega
    rw [show (j * m + o) / m = j by rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt ho, add_zero],
      show (j * m + o) % m = o by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ho], mul_comm k2 j]
  have hy' : ∀ c o, o < m → (narrow R m).ext (narrowClaim k2 a m X T c).y r o =
      w ((a + o) / k2) • algebraMap Fp Kp (Check.coords (T o) c) := by
    intro c o ho
    simp only [Fold.ext, narrow, narrowClaim, Check.through]
    have hm : 0 < m := by omega
    have hj : (a + o) / k2 < R.len := (Nat.div_lt_iff_lt_mul hk).2 (by omega)
    rw [sum_eq_single ((a + o) / k2)]
    · rw [show (((a + o) / k2) * m + o) / m = (a + o) / k2 by
          rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt ho, add_zero],
        show (((a + o) / k2) * m + o) % m = o by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ho], if_pos rfl]
    · intro j _ hne
      rw [show (j * m + o) / m = j by rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt ho, add_zero],
        show (j * m + o) % m = o by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ho], if_neg hne, map_zero, smul_zero]
    · intro hn; exact absurd (mem_range.2 hj) hn
  have hR : ∑ c : Fin 8, zZ ^ (c : ℕ) * (narrow R m).H (narrowClaim k2 a m X T c) r =
      ∑ o ∈ range m, R.ext X r ((a + o) % k2) * (w ((a + o) / k2) • T o) := by
    simp only [Fold.H, show (narrow R m).size = m from rfl]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun o ho => ?_
    have ho := mem_range.1 ho
    simp only [hx' _ o ho, hy' _ o ho]
    conv_rhs => rw [← sum_vals4 (T o), smul_sum, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    simp only [smul_eq_mul, Algebra.smul_def]
    ring
  rw [hR]
  simp only [Fold.H, Fold.ext, Check.through]
  rw [show (∑ n ∈ range k2, (∑ j ∈ range R.len, weightAt (range R.len) R.at j r • X (j * k2 + n)) *
      ∑ j ∈ range R.len, weightAt (range R.len) R.at j r • tailAt a m T (j * k2 + n)) =
      ∑ p ∈ range (k2 * R.len), R.ext X r (p % k2) * (w (p / k2) • tailAt a m T p) by
    rw [sum_blocksF, sum_comm]
    refine sum_congr rfl fun n hn => ?_
    have hn := mem_range.1 hn
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [show (k2 * j + n) % k2 = n by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hn],
      show (k2 * j + n) / k2 = j by rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hn, add_zero], mul_comm k2 j]
    rfl]
  rw [show R.len * k2 = k2 * R.len from mul_comm _ _] at hat
  simp only [tailAt, smul_ite, smul_zero, mul_ite, mul_zero]
  rw [sum_window (fun p => R.ext X r (p % k2) * (w (p / k2) • T (p - a))) hat]
  simp only [Nat.add_sub_cancel_left]
  rfl
end Refine.MoulinMajorityFull.Packed
