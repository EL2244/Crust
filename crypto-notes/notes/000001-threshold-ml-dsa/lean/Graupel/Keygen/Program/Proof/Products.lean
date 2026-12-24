import Graupel.Keygen.Program.Proof.Roots
import Graupel.Proof.RowsRing
import Graupel.Statement.Plain
/-! # Integer vectors of products in the two rings -/
noncomputable section
namespace Graupel.Keygen.Program.Products
open Classical Finset Function Sizes

variable {S : Type} [CommRing S] {x y z : S}
/-- The value at x of the polynomial with the coefficients a. -/
def ev (x : S) : (Fin 256 → ℤ) →ₗ[ℤ] S := Fintype.linearCombination ℤ fun i => x ^ i.val
theorem ev_apply (a : Fin 256 → ℤ) : ev x a = ∑ i, (a i : S) * x ^ i.val := by
  simp only [ev, Fintype.linearCombination_apply, zsmul_eq_mul]
theorem ev_mul (hx : x ^ 256 = -1) (a b : Fin 256 → ℤ) : ev x (polyMul a b) = ev x a * ev x b := by
  simp only [ev_apply, polyMul, Int.cast_sum, Int.cast_mul, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight e)]
  refine sum_congr rfl fun m _ => ?_
  have hm := m.isLt
  have he := e.isLt
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [mul_mul_mul_comm, ← pow_add]
  by_cases h : m.val + e < 256
  · have h1 : (m + e).val = m + e := by rw [Fin.val_add]; omega
    rw [if_pos (by rw [Fin.le_def]; omega), h1]
  · have h1 : (m + e).val + 256 = m + e := by rw [Fin.val_add]; omega
    rw [if_neg (by rw [Fin.le_def]; omega), ← h1, pow_add, hx, Int.cast_neg]
    ring
theorem ev_conj (hx : x ^ 256 = -1) (hy : x * y = 1) (a : Fin 256 → ℤ) : ev x (polyConj a) = ev y a := by
  rw [ev_apply, ev_apply, ← Equiv.sum_comp (Equiv.neg (Fin 256))]
  refine sum_congr rfl fun m _ => ?_
  simp only [Equiv.neg_apply, polyConj, neg_eq_zero, neg_neg]
  split_ifs with h
  · simp [h]
  · have h1 : (-m).val + m.val = 256 := by
      have := m.2; have : m.val ≠ 0 := fun e => h (Fin.ext e)
      rw [Fin.val_neg, if_neg h]; omega
    have h2 : x ^ (-m).val * x ^ m.val = -1 := by rw [← pow_add, h1, hx]
    have h3 : x ^ m.val * y ^ m.val = 1 := by rw [← mul_pow, hy, one_pow]
    push_cast
    linear_combination (a m : S) * x ^ (-m).val * h3 - (a m : S) * y ^ m.val * h2

theorem turn (s t : Finset ℕ) (W : ℕ → S) (D : ℕ → ℕ → S) (Y : ℕ → ℕ → ℕ → S) :
    ∑ n ∈ s, W n * ∑ j ∈ t, ∑ k ∈ t, D j k * Y j k n = ∑ j ∈ t, ∑ k ∈ t, D j k * ∑ n ∈ s, W n * Y j k n := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun n _ => by ring
/-- A product of two sums over a family whose products lie in its span. -/
theorem expand {m : ℕ} {e : ℕ → S} {D : ℕ → ℕ → ℕ → ℤ} (h : ∀ j k, e j * e k = ∑ i ∈ range m, (D i j k : S) * e i) (α β : ℕ → S) :
    (∑ j ∈ range m, e j * α j) * ∑ k ∈ range m, e k * β k =
      ∑ i ∈ range m, e i * ∑ j ∈ range m, ∑ k ∈ range m, D i j k * (α j * β k) := by
  simp only [mul_sum, sum_mul]
  conv_rhs => rw [sum_comm]; enter [2, j]; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [mul_mul_mul_comm, h, sum_mul]
  exact sum_congr rfl fun i _ => by ring
/-- The unit of component j, for roots y and z of the orders 7 and 11. -/
def unitAt (y z : S) (j : ℕ) : S := y ^ 3 ^ (j / 10) * z ^ 2 ^ (j % 10)
theorem unitAt_mul (hy : ∑ s ∈ range 7, y ^ s = 0) (hz : ∑ s ∈ range 11, z ^ s = 0) (j k : ℕ) :
    unitAt y z j * unitAt y z k = ∑ i ∈ range 60, (units i j k : S) * unitAt y z i := by
  rw [unitAt, unitAt, mul_mul_mul_comm, ← pow_add, ← pow_add, power_eq (g := 3) (by norm_num) hy (by decide) (by decide),
    power_eq (g := 2) (by norm_num) hz (by decide) (by decide), sum_mul_sum, show 60 = 10 * 6 from rfl, sum_runs]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c hc => ?_
  have hc := mem_range.1 hc
  rw [unitAt, units, show (10 * b + c) / 10 = b by omega, show (10 * b + c) % 10 = c by omega]
  push_cast
  ring

/-- Run j of 256 values, and the row of all runs. -/
def run (u : ℕ → ℤ) (j : ℕ) : Fin 256 → ℤ := fun i => u (256 * j + i)
def flat (W : ℕ → Fin 256 → ℤ) (i : ℕ) : ℤ := W (i / 256) (.ofNat _ i)
theorem run_flat (W : ℕ → Fin 256 → ℤ) (j : ℕ) : run (flat W) j = W j := funext fun i => by
  have := i.2
  rw [run, flat, show (256 * j + i) / 256 = j by omega]
  exact congrArg _ (Fin.ext (by rw [Fin.val_ofNat]; omega))
theorem value_runs (u : ℕ → ℤ) : ∑ k : Fin 15360, u k • (x ^ (k.val % 256) * y ^ 3 ^ (k.val / 2560) * z ^ 2 ^ (k.val / 256 % 10)) =
    ∑ j ∈ range 60, unitAt y z j * ev x (run u j) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => u k • (x ^ (k % 256) * y ^ 3 ^ (k / 2560) * z ^ 2 ^ (k / 256 % 10))),
    show 15360 = 256 * 60 from rfl, sum_runs]
  refine sum_congr rfl fun j _ => ?_
  rw [ev_apply, mul_sum, ← Fin.sum_univ_eq_sum_range fun i => u (256 * j + i) •
    (x ^ ((256 * j + i) % 256) * y ^ 3 ^ ((256 * j + i) / 2560) * z ^ 2 ^ ((256 * j + i) / 256 % 10))]
  refine sum_congr rfl fun i _ => ?_
  have := i.2
  rw [show (256 * j + i) % 256 = i by omega, show (256 * j + i) / 2560 = j / 10 by omega,
    show (256 * j + i) / 256 = j by omega, unitAt, run, zsmul_eq_mul]
  ring

/-- Run J of the product of u and v in the small ring, and run J of part c of the square of u in the main ring. -/
def smallRun (u v : ℕ → ℤ) (J : ℕ) : Fin 256 → ℤ := ∑ j ∈ range 60, ∑ l ∈ range 60, units J j l • polyMul (run u j) (run v l)
def mainRun (u : ℕ → ℤ) (c J : ℕ) : Fin 256 → ℤ := ∑ j ∈ range 60, ∑ l ∈ range 60, units J j l •
  ∑ a ∈ range 4, ∑ b ∈ range 4, coord 5 2 c (2 ^ a + 2 ^ b) • polyMul (run u (60 * a + j)) (run u (60 * b + l))
theorem ev_small (hx : x ^ 256 = -1) (u v : ℕ → ℤ) (J : ℕ) : ev x (smallRun u v J) =
    ∑ j ∈ range 60, ∑ l ∈ range 60, units J j l * (ev x (run u j) * ev x (run v l)) := by
  simp only [smallRun, map_sum, map_zsmul, ev_mul hx]
  simp only [zsmul_eq_mul]
theorem ev_main (hx : x ^ 256 = -1) (u : ℕ → ℤ) (c J : ℕ) : ev x (mainRun u c J) =
    ∑ j ∈ range 60, ∑ l ∈ range 60, units J j l * ∑ a ∈ range 4, ∑ b ∈ range 4,
      coord 5 2 c (2 ^ a + 2 ^ b) * (ev x (run u (60 * a + j)) * ev x (run u (60 * b + l))) := by
  simp only [mainRun, map_sum, map_zsmul, ev_mul hx]
  simp only [zsmul_eq_mul]

theorem small_element (u v : ℕ → ℤ) : invFun RingOk.element ((RingOk.element fun k => u k) * RingOk.element fun k => v k) =
    fun k : Fin 15360 => flat (smallRun u v) k := by
  refine (congrArg _ ?_).trans (leftInverse_invFun RingOk.element_bijective.1 _)
  simp only [RingOk.element, RingOk.basis, value_runs, run_flat, ev_small RingOk.X_half]
  exact expand (unitAt_mul (RingOk.zeta7_prim.geom_sum_eq_zero (by norm_num)) (RingOk.zeta11_prim.geom_sum_eq_zero (by norm_num))) _ _
theorem parts_runs (w : S) (u : ℕ → ℕ → ℤ) : partsValue w x y z (fun a k => u a k) =
    ∑ j ∈ range 60, unitAt y z j * ∑ a ∈ range 4, w ^ 2 ^ a * ev x (run (u a) j) := by
  simp only [partsValue, ← mul_smul_comm _ (w ^ _), ← mul_sum, value_runs]
  rw [Fin.sum_univ_eq_sum_range fun a => w ^ 2 ^ a * ∑ j ∈ range 60, unitAt y z j * ev x (run (u a) j)]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => mul_left_comm ..
theorem main_element (u : ℕ → ℤ) : invFun RingSk.element (RingSk.element (fun a k => u (15360 * a + k)) ^ 2) =
    fun (c : Fin 4) (k : Fin 15360) => flat (mainRun u c) k := by
  refine (congrArg _ ?_).trans (leftInverse_invFun Proof.Rows.elt_bijective.1 _)
  have up {r : RingOk} {n : ℕ} (h : IsPrimitiveRoot r n) (hn : 1 < n) : ∑ s ∈ range n, RingSk.ofOk r ^ s = 0 := by
    simpa only [map_sum, map_pow, map_zero] using congrArg RingSk.ofOk (h.geom_sum_eq_zero hn)
  have half : RingSk.ofOk RingOk.X ^ 256 = -1 := by rw [← map_pow, RingOk.X_half, map_neg, map_one]
  have five (a b : ℕ) : RingSk.zeta5 ^ 2 ^ a * RingSk.zeta5 ^ 2 ^ b =
      ∑ c ∈ range 4, (coord 5 2 c (2 ^ a + 2 ^ b) : RingSk) * RingSk.zeta5 ^ 2 ^ c := by
    rw [← pow_add, power_eq (g := 2) (by norm_num) (Proof.Rows.zeta5_prim.geom_sum_eq_zero (by norm_num)) (by decide) (by decide)]
  have shift (a j : ℕ) : run (fun k => u (15360 * a + k)) j = run u (60 * a + j) := funext fun i => congrArg u (by ring)
  rw [RingSk.element, parts_runs _ fun a k => u (15360 * a + k), parts_runs _ fun c => flat (mainRun u c), pow_two,
    expand (unitAt_mul (up RingOk.zeta7_prim (by norm_num)) (up RingOk.zeta11_prim (by norm_num)))]
  simp only [run_flat, ev_main half, expand five, shift]
  exact sum_congr rfl fun J _ => congrArg _ (turn ..).symm
end Graupel.Keygen.Program.Products
