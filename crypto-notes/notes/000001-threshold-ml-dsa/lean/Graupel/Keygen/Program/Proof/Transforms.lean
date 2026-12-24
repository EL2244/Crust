import Graupel.Keygen.Program.Proof.Products
import Graupel.Keygen.Program.Proof.Points
/-! # Products at points are the products in the rings -/
noncomputable section
namespace Graupel.Keygen.Program.Products
open Classical Finset Function Sizes
open Moulin (Fp)
open Moulin.Proof (psi)
open Moulin.Proof.Up.Alg (psi_half psi_full columns ne256)
variable {x y : ℕ → Val} {τ : ℕ → Fp} {u v : ℕ → ℤ} {b k r n N : ℕ}

theorem slot_pow (n : ℕ) : (psi ^ (2 * n + 1)) ^ 256 = -1 := by
  rw [← pow_mul, mul_comm, pow_mul, psi_half]
  exact Odd.neg_one_pow ⟨n, rfl⟩
theorem ntt_ev (hx : ∀ i < 256 * N, x i τ = u i) (hb : b < N) (hn : n < 256) :
    ntt x (256 * b + n) τ = ev (psi ^ (2 * n + 1)) (run u b) := by
  rw [ntt, show (256 * b + n) % 256 = n by omega, show (256 * b + n) / 256 = b by omega, Finset.sum_apply, ev_apply,
    ← Fin.sum_univ_eq_sum_range fun j => (psi ^ ((2 * n + 1) * j) • x (256 * b + j)) τ]
  exact sum_congr rfl fun j _ => by rw [Pi.smul_apply, hx _ (by omega), smul_eq_mul, mul_comm, pow_mul, run]
theorem intt_ev {w : Fin 256 → ℤ} {i : ℕ} (e : ∀ n < 256, x (256 * (i / 256) + n) τ = ev (psi ^ (2 * n + 1)) w) :
    intt x i τ = w (.ofNat _ i) := by
  rw [intt, Finset.sum_apply, ← Fin.sum_univ_eq_sum_range fun j =>
    (((256 : Fp)⁻¹ * psi⁻¹ ^ ((2 * j + 1) * (i % 256))) • x (256 * (i / 256) + j)) τ]
  have c (j : Fin 256) := columns (.ofNat _ i) j
  simp only [Pi.smul_apply, smul_eq_mul, e _ (Fin.is_lt _), ev_apply, mul_sum, ← pow_mul, mul_comm (w _ : Fp), ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul]
  simp only [mul_assoc, ← mul_sum, Fin.val_ofNat] at c ⊢
  simp only [c, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true, inv_mul_cancel_left₀ ne256]
theorem small_at (hn : n < 256) :
    smallPoints x (256 * k + n) τ = ∑ j ∈ range 60, entry toPoints k j * ntt x (256 * j + n) τ := by
  rw [smallPoints, show (256 * k + n) % 256 = n by omega, show (256 * k + n) / 256 = k by omega, Finset.sum_apply]; rfl
theorem main_at (hr : r < 4) (hn : n < 256) : mainPoints x (1024 * k + 256 * r + n) τ =
    ∑ j ∈ range 60, entry toPoints k j * ∑ a ∈ range 4, entry toParts r a * ntt x (256 * (60 * a + j) + n) τ := by
  rw [mainPoints, show (1024 * k + 256 * r + n) % 256 = n by omega, show (1024 * k + 256 * r + n) / 1024 = k by omega,
    show (1024 * k + 256 * r + n) / 256 % 4 = r by omega, Finset.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  exact congrArg _ (sum_congr rfl fun a _ => by rw [show 15360 * a + 256 * j + n = 256 * (60 * a + j) + n by ring]; rfl)

theorem small_product (hx : ∀ i < 256 * 60, x i τ = u i) (hy : ∀ i < 256 * 60, y i τ = v i) (k : Fin 15360) :
    fromSmall (fun n => smallPoints x n * smallPoints y n) k τ =
      invFun RingOk.element ((RingOk.element fun k => u k) * RingOk.element fun k => v k) k := by
  rw [small_element]
  refine intt_ev fun n hn => ?_
  generalize e : k.val / 256 = J
  have hJ : J < 60 := by omega
  rw [show (256 * J + n) % 256 = n by omega, show (256 * J + n) / 256 = J by omega, Finset.sum_apply, ev_small (slot_pow n),
    ← bilinear fun j hj l hl => points multiplies hJ hj hl]
  refine sum_congr rfl fun k _ => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  beta_reduce
  rw [Pi.mul_apply, small_at hn, small_at hn, sum_congr rfl fun j hj => by rw [ntt_ev hx (mem_range.1 hj) hn],
    sum_congr (f := fun j => _ * ntt y _ τ) rfl fun j hj => by rw [ntt_ev hy (mem_range.1 hj) hn]]
theorem main_square (hx : ∀ i < 256 * 240, x i τ = u i) (c : Fin 4) (k : Fin 15360) :
    fromMain (fun n => mainPoints x n * mainPoints x n) (15360 * c + k) τ =
      invFun RingSk.element (RingSk.element (fun a k => u (15360 * a + k)) ^ 2) c k := by
  rw [main_element]
  beta_reduce
  rw [flat, show Fin.ofNat 256 k = Fin.ofNat 256 (15360 * c + k) from Fin.ext (by simp only [Fin.val_ofNat]; omega)]
  refine intt_ev fun n hn => ?_
  generalize e : k.val / 256 = J
  have hJ : J < 60 := by omega
  rw [show (15360 * c.val + k) / 256 = 60 * c + J by omega, show (256 * (60 * c + J) + n) % 256 = n by omega,
    show (256 * (60 * c + J) + n) / 15360 = c by omega, show (256 * (60 * c + J) + n) / 256 % 60 = J by omega,
    Finset.sum_apply, ev_main (slot_pow n)]
  simp only [← bilinear fun a ha b hb => parts multiplies.1 c.2 ha hb]
  rw [← Sizes.swap]
  refine sum_congr rfl fun r hr => ?_
  rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, ← bilinear fun j hj l hl => points multiplies hJ hj hl]
  refine congrArg _ (sum_congr rfl fun k _ => ?_)
  rw [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, main_at (mem_range.1 hr) hn, sum_congr rfl fun j hj => congrArg _
    (sum_congr rfl fun a ha => by rw [ntt_ev hx (by have := mem_range.1 hj; have := mem_range.1 ha; omega) hn])]
theorem mirrored (hx : ∀ i < 256 * 11, x i τ = u i) (k : Fin 256) :
    intt (fun n => ∑ b ∈ range 11, (if b < 5 then 1 else 36 : Fp) • (ntt x (256 * b + n) * ntt x (256 * b + (255 - n)))) k τ =
      correlation 1 36 (fun i => u i, fun i => u (1280 + i)) (fun i => u i, fun i => u (1280 + i)) k := by
  have back : Fin.ofNat 256 k = k := Fin.ext (Nat.mod_eq_of_lt k.2)
  refine (intt_ev fun n hn => ?_).trans (congrArg (fun i => ((correlation _ _ _ _ i : ℤ) : Fp)) back)
  have inv : psi ^ (2 * n + 1) * psi ^ (2 * (255 - n) + 1) = 1 := by
    rw [← pow_add, show 2 * n + 1 + (2 * (255 - n) + 1) = 512 by omega, psi_full]
  have e : correlation 1 36 (fun i => u i, fun i => u (1280 + i)) (fun i => u i, fun i => u (1280 + i)) =
      ∑ b ∈ range (5 + 6), (if b < 5 then 1 else 36 : ℤ) • polyMul (run u b) (polyConj (run u b)) := funext fun k => by
    have low (j : Fin 5) : Common.part (fun i => u i) j = run u j := funext fun i => congrArg u (Nat.add_comm ..)
    have high (j : Fin 6) : Common.part (fun i => u (1280 + i)) j = run u (5 + j) :=
      funext fun i => congrArg u (show 1280 + (i.val + 256 * j.val) = 256 * (5 + j) + i by ring)
    rw [sum_range_add]
    simp only [correlation, low, high, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum,
      ← Fin.sum_univ_eq_sum_range, Fin.is_lt, if_true, add_lt_iff_neg_left, not_lt_zero, if_false]
  rw [e, Nat.div_eq_of_lt k.2, Nat.mul_zero, Nat.zero_add, Finset.sum_apply, map_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [Pi.smul_apply, Pi.mul_apply, ntt_ev hx (mem_range.1 hb) hn, ntt_ev hx (mem_range.1 hb) (by omega), map_zsmul,
    ev_mul (slot_pow n), ev_conj (slot_pow n) inv, smul_eq_mul, zsmul_eq_mul]
  split_ifs <;> simp
end Graupel.Keygen.Program.Products
