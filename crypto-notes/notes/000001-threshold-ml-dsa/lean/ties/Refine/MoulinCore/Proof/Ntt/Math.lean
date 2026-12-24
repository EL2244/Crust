import Rust.Std.DefaultsSpec
import Rust.Std.SpecFuns
import Moulin.Proof.Signer.Whole.AlgRingRoot
open Moulin
namespace Refine.Moulin.Slots
open Rust
open Finset Moulin.Proof
variable {R : Type} [CommRing R]

def brv (i : ℕ) : ℕ :=
  let j := (i &&& 15) <<< 4 ||| i >>> 4
  let j := (j &&& 51) <<< 2 ||| j >>> 2 &&& 51
  (j &&& 85) <<< 1 ||| j >>> 1 &&& 85
theorem brv_lt : ∀ i < 256, brv i < 256 := by decide +kernel
theorem brv_brv : ∀ i < 256, brv (brv i) = i := by decide +kernel
theorem brv_half : ∀ t < 8, ∀ b < 128 / 2 ^ t, brv (2 * 2 ^ t * b + 2 ^ t) = brv (2 * 2 ^ t * b) + 128 / 2 ^ t := by
  decide +kernel

def layer {α : Type} (m : ℕ) (u v : ℕ → α → α → α) (f : ℕ → α) (k : ℕ) : α :=
  if k % (2 * m) < m then u (k % m) (f k) (f (k + m)) else v (k % m) (f (k - m)) (f k)

def stage (w : R) (a : ℕ → R) (m k : ℕ) : R :=
  ∑ i ∈ range m, a (brv (m * (k / m)) + 256 / m * i) * w ^ (256 / m * i * (k % m))
theorem stage_one (w : R) (a : ℕ → R) (k : ℕ) : stage w a 1 k = a (brv k) := by simp [stage]
theorem stage_all (w : R) (a : ℕ → R) {k : ℕ} (h : k < 256) : stage w a 256 k = ∑ i ∈ range 256, a i * w ^ (i * k) := by
  have : brv 0 = 0 := rfl
  simp [stage, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, this]
theorem sum_even_odd (g : ℕ → R) (m : ℕ) : ∑ i ∈ range (2 * m), g i = ∑ i ∈ range m, g (2 * i) + ∑ i ∈ range m, g (2 * i + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [mul_add, mul_one, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]; ring

theorem stage_step {w : R} (hw : w ^ 128 = -1) (a : ℕ → R) {t k : ℕ} (ht : t < 8) (hk : k < 256) :
    stage w a (2 * 2 ^ t) k = layer (2 ^ t) (fun j x y => x + y * w ^ (j * (128 / 2 ^ t)))
      (fun j x y => x - y * w ^ (j * (128 / 2 ^ t))) (stage w a (2 ^ t)) k := by
  have facts : ∀ t < 8, 128 / 2 ^ t * 2 ^ t = 128 ∧ 256 / 2 ^ t = 2 * (128 / 2 ^ t) ∧ 256 / (2 * 2 ^ t) = 128 / 2 ^ t := by decide
  obtain ⟨f1, f2, f3⟩ := facts t ht
  have hb := brv_half t ht
  have m0 : 0 < 2 ^ t := by positivity
  generalize 2 ^ t = m at *
  generalize 128 / m = s at *
  obtain ⟨b, j, hj, rfl⟩ : ∃ b j, j < 2 * m ∧ k = 2 * m * b + j :=
    ⟨k / (2 * m), k % (2 * m), Nat.mod_lt _ (by omega), (Nat.div_add_mod ..).symm⟩
  have bs : b < s := by
    by_contra h
    have := Nat.mul_le_mul_left (2 * m) (not_lt.1 h)
    nlinarith
  have dm (c x : ℕ) (hx : x < m) : (m * c + x) / m = c ∧ (m * c + x) % m = x :=
    ⟨by rw [Nat.mul_add_div m0, Nat.div_eq_of_lt hx, add_zero], by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hx]⟩
  have d2 : (2 * m * b + j) / (2 * m) = b ∧ (2 * m * b + j) % (2 * m) = j :=
    ⟨by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero], by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]⟩
  have low (x : ℕ) (hx : x < m) : stage w a m (2 * m * b + x) =
      ∑ i ∈ range m, a (brv (2 * m * b) + s * (2 * i)) * w ^ (s * (2 * i) * x) := by
    rw [stage, show 2 * m * b + x = m * (2 * b) + x by ring, (dm _ _ hx).1, (dm _ _ hx).2, f2, show m * (2 * b) = 2 * m * b by ring]
    exact sum_congr rfl fun i _ => by ring_nf
  have high (x : ℕ) (hx : x < m) : stage w a m (2 * m * b + x + m) =
      ∑ i ∈ range m, a (brv (2 * m * b) + s * (2 * i + 1)) * w ^ (s * (2 * i) * x) := by
    rw [stage, show 2 * m * b + x + m = m * (2 * b + 1) + x by ring, (dm _ _ hx).1, (dm _ _ hx).2, f2,
      show m * (2 * b + 1) = 2 * m * b + m by ring, hb b bs]
    exact sum_congr rfl fun i _ => by ring_nf
  rw [layer, stage, d2.1, d2.2, f3, sum_even_odd]
  split
  · next h =>
    rw [low j h, high j h, show 2 * m * b + j = m * (2 * b) + j by ring, (dm _ _ h).2, sum_mul]
    exact congrArg _ (sum_congr rfl fun i _ => by ring)
  · next h =>
    obtain ⟨x, rfl⟩ : ∃ x, j = x + m := ⟨j - m, by omega⟩
    have hx : x < m := by omega
    have full (i : ℕ) : w ^ (s * (2 * i) * (x + m)) = w ^ (s * (2 * i) * x) := by
      rw [show s * (2 * i) * (x + m) = s * (2 * i) * x + s * m * (2 * i) by ring, f1, pow_add, pow_mul w 128, hw, pow_mul (-1 : R)]
      simp
    have half (i : ℕ) : w ^ (s * (2 * i + 1) * (x + m)) = -(w ^ (s * (2 * i) * x) * w ^ (x * s)) := by
      rw [show s * (2 * i + 1) * (x + m) = s * (2 * i) * (x + m) + x * s + s * m by ring, f1, pow_add, pow_add, full, hw]; ring
    rw [← add_assoc, add_tsub_cancel_right, low x hx, high x hx, show 2 * m * b + x + m = m * (2 * b + 1) + x by ring,
      (dm _ _ hx).2, sum_mul, sub_eq_add_neg, ← sum_neg_distrib]
    simp only [full, half]
    exact congrArg _ (sum_congr rfl fun i _ => by ring)

theorem omega_half : (psi * psi) ^ 128 = -1 := by rw [← pow_two, ← pow_mul]; exact Up.Alg.psi_half
theorem omega_inv_half : (psi * psi)⁻¹ ^ 128 = -1 := by rw [inv_pow, omega_half, inv_neg, inv_one]
theorem ntt_eq (a : ℕ → Fp) (k : Fin 256) :
    ntt (fun i : Fin 256 => a i) k = ∑ i ∈ range 256, a i * psi ^ i * (psi * psi) ^ (i * k.val) := by
  rw [ntt, ← Fin.sum_univ_eq_sum_range (fun i => a i * psi ^ i * (psi * psi) ^ (i * k.val))]
  exact sum_congr rfl fun i _ => by rw [smul_eq_mul]; ring
theorem intt_eq (b : ℕ → Fp) (i : Fin 256) : intt (fun k : Fin 256 => b k) i =
    (∑ k ∈ range 256, b k * (psi * psi)⁻¹ ^ (k * i.val)) * ((256 : Fp)⁻¹ * psi⁻¹ ^ i.val) := by
  rw [intt, ← Fin.sum_univ_eq_sum_range (fun k => b k * (psi * psi)⁻¹ ^ (k * i.val)), smul_eq_mul, sum_mul, mul_sum]
  exact sum_congr rfl fun k _ => by rw [smul_eq_mul, mul_inv]; ring
theorem psi_val : ((11602859195429 : ℤ) : Fp) = psi := by
  show _ = (7 : ZMod 16476570255361) ^ ((16476570255361 - 1) / 512)
  norm_num only
  reduce_mod_char
end Refine.Moulin.Slots
