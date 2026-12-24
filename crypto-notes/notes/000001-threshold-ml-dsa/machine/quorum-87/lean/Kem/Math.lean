import Kem.Facts
import Prog.Math.NttBlock
/-! The layers of the transforms and the inner product, place by place. -/
namespace Threshold.Kem
open Threshold.Lang

def fwd (len : Nat) (w : Poly) : Poly := poly fun j =>
  let z := zeta (128 / len + j / (2 * len))
  if j % (2 * len) < len then w[j]! + z * w[j + len]! else w[j - len]! + (q - 1) * (z * w[j]!)
def bwd (len : Nat) (w : Poly) : Poly := poly fun j =>
  let z := zeta (256 / len - 1 - j / (2 * len))
  if j % (2 * len) < len then w[j]! + w[j + len]! else z * (w[j]! + (q - 1) * w[j - len]!)
def fwdTo (w : Poly) : Nat → Poly | 0 => w | l + 1 => fwd (128 / 2 ^ l) (fwdTo w l)
def bwdTo (w : Poly) : Nat → Poly | 0 => w | l + 1 => bwd (2 * 2 ^ l) (bwdTo w l)
theorem ntt_eq (w : Poly) : ntt w = fwdTo w 7 := by
  show [128, 64, 32, 16, 8, 4, 2].foldl (fun w len => fwd len w) w = _
  simp only [List.foldl, fwdTo, Nat.reducePow, Nat.reduceDiv]
theorem nttInv_eq (w : Poly) : nttInv w = poly fun j => 3303 * (bwdTo w 7)[j]! := by
  show (poly fun j => 3303 * ([2, 4, 8, 16, 32, 64, 128].foldl (fun w len => bwd len w) w)[j]!) = _
  simp only [List.foldl, bwdTo, Nat.reducePow, Nat.reduceMul]
theorem fwdTo_poly (w : Poly) (l : Nat) : ∃ f, fwdTo w (l + 1) = poly f := ⟨_, by rw [fwdTo, fwd]⟩
theorem ntt_poly (w : Poly) : ∃ f, ntt w = poly f := ntt_eq w ▸ fwdTo_poly w 6
theorem nttInv_poly (w : Poly) : ∃ f, nttInv w = poly f := ⟨_, nttInv_eq w⟩
theorem add_poly (f g : Poly) : ∃ h, add f g = poly h := ⟨_, by rw [add]⟩
theorem dot_poly (u v : Nat → Poly) : ∃ h, dot u v = poly h := ⟨_, by rw [dot, add]⟩
theorem sub_poly (f g : Poly) : ∃ h, sub f g = poly h := ⟨_, by rw [sub]⟩
theorem noise_poly (s : Bytes) (b : Nat) : ∃ h, noise s b = poly h := ⟨_, by rw [noise]⟩
theorem sample_poly (s : Bytes) : ∃ h, sampleNTT s = poly h := ⟨_, by rw [sampleNTT]⟩
theorem decompress_poly (d : Nat) (s : Bytes) : ∃ h, decompress d s = poly h := ⟨_, by rw [decompress]⟩

theorem cases7 {l : Nat} (hl : l < 7) : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 := by omega
theorem fwd_shape {l b : Nat} (hl : l < 7) (hb : b < 2 ^ l) :
    2 * (128 / 2 ^ l) * b + 2 * (128 / 2 ^ l) ≤ 256 ∧ 2 ^ l + b < 128 := by
  rcases cases7 hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow, Nat.reduceDiv] at * <;> omega
theorem fwd_all {l : Nat} (hl : l < 7) : 2 * (128 / 2 ^ l) * 2 ^ l = (256 : Nat) := by revert l; decide
theorem fwd_at {l b j : Nat} (hl : l < 7) (hb : b < 2 ^ l) (w : Poly) (h1 : 2 * (128 / 2 ^ l) * b ≤ j)
    (h2 : j < 2 * (128 / 2 ^ l) * b + 128 / 2 ^ l) :
    rd (fwd (128 / 2 ^ l) w) j = (rd w j + zeta (2 ^ l + b) * rd w (j + 128 / 2 ^ l) % 3329) % 3329 ∧
    rd (fwd (128 / 2 ^ l) w) (j + 128 / 2 ^ l) =
      (rd w j + 3329 - zeta (2 ^ l + b) * rd w (j + 128 / 2 ^ l) % 3329) % 3329 := by
  have e : j % (2 * (128 / 2 ^ l)) < 128 / 2 ^ l ∧ ¬ (j + 128 / 2 ^ l) % (2 * (128 / 2 ^ l)) < 128 / 2 ^ l ∧
      128 / (128 / 2 ^ l) + j / (2 * (128 / 2 ^ l)) = 2 ^ l + b ∧
      128 / (128 / 2 ^ l) + (j + 128 / 2 ^ l) / (2 * (128 / 2 ^ l)) = 2 ^ l + b := by
    rcases cases7 hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow, Nat.reduceDiv] at * <;> omega
  have s := (fwd_shape hl hb).1
  rw [fwd, rd_poly _ (by omega), rd_poly _ (by omega)]
  simp only [if_pos e.1, if_neg e.2.1, e.2.2.1, e.2.2.2, Nat.add_sub_cancel, get_eq, q]
  generalize zeta (2 ^ l + b) * rd w (j + 128 / 2 ^ l) = x
  omega

theorem bwd_shape {l b : Nat} (hl : l < 7) (hb : b < 64 / 2 ^ l) :
    2 * (2 * 2 ^ l) * b + 2 * (2 * 2 ^ l) ≤ 256 ∧ b ≤ 128 / 2 ^ l - 1 ∧ 128 / 2 ^ l - 1 - b < 128 := by
  rcases cases7 hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow, Nat.reduceDiv] at * <;> omega
theorem bwd_all {l : Nat} (hl : l < 7) : 2 * (2 * 2 ^ l) * (64 / 2 ^ l) = (256 : Nat) ∧ (1 : Nat) ≤ 128 / 2 ^ l ∧ 2 ^ l ≤ (64 : Nat) := by
  revert l; decide
theorem mul_sub_mod (z v t : Nat) (ht : t < 3329) : z * (v + 3328 * t) % 3329 = z * (v + 3329 - t) % 3329 := by
  rw [Nat.mul_mod, show (v + 3328 * t) % 3329 = (v + 3329 - t) % 3329 by omega, ← Nat.mul_mod]
theorem bwd_at {l b j : Nat} (hl : l < 7) (hb : b < 64 / 2 ^ l) (w : Poly) (hw : rd w j < 3329) (h1 : 2 * (2 * 2 ^ l) * b ≤ j)
    (h2 : j < 2 * (2 * 2 ^ l) * b + 2 * 2 ^ l) :
    rd (bwd (2 * 2 ^ l) w) j = (rd w j + rd w (j + 2 * 2 ^ l)) % 3329 ∧
    rd (bwd (2 * 2 ^ l) w) (j + 2 * 2 ^ l) = zeta (128 / 2 ^ l - 1 - b) * (rd w (j + 2 * 2 ^ l) + 3329 - rd w j) % 3329 := by
  have e : j % (2 * (2 * 2 ^ l)) < 2 * 2 ^ l ∧ ¬ (j + 2 * 2 ^ l) % (2 * (2 * 2 ^ l)) < 2 * 2 ^ l ∧
      256 / (2 * 2 ^ l) - 1 - (j + 2 * 2 ^ l) / (2 * (2 * 2 ^ l)) = 128 / 2 ^ l - 1 - b := by
    rcases cases7 hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow, Nat.reduceDiv] at * <;> omega
  have s := (bwd_shape hl hb).1
  rw [bwd, rd_poly _ (by omega), rd_poly _ (by omega)]
  simp only [if_pos e.1, if_neg e.2.1, e.2.2, Nat.add_sub_cancel, get_eq, q]
  exact ⟨trivial, mul_sub_mod _ _ _ hw⟩

/-- Polynomial i of a vector. -/
def part (v : Vec) (i : Nat) : Poly := slice v (256 * i) 256
def gamma (i : Nat) : Nat := 17 ^ (2 * bitRev7 i + 1)
theorem rd_add (f g : Poly) {j : Nat} (h : j < 256) : rd (add f g) j = (rd f j + rd g j) % 3329 := by
  rw [add, rd_poly _ h, get_eq, get_eq]
theorem mul_even (f g : Poly) {i : Nat} (h : i < 128) :
    rd (mul f g) (2 * i) = (rd f (2 * i) * rd g (2 * i) + rd f (2 * i + 1) * rd g (2 * i + 1) * gamma i) % 3329 := by
  rw [mul, rd_poly _ (by omega), if_pos (by omega), show 2 * i / 2 = i by omega]; simp only [get_eq, gamma]
theorem mul_odd (f g : Poly) {i : Nat} (h : i < 128) :
    rd (mul f g) (2 * i + 1) = (rd f (2 * i) * rd g (2 * i + 1) + rd f (2 * i + 1) * rd g (2 * i)) % 3329 := by
  rw [mul, rd_poly _ (by omega), if_neg (by omega)]; simp only [get_eq, Nat.add_sub_cancel]
theorem rd_part (v : Vec) (i : Nat) {j : Nat} (h : j < 256) : rd (part v i) j = rd v (j + 256 * i) := by
  rw [part, rd_slice_lt h, Nat.add_comm]
theorem dot_even (u v : Vec) {i : Nat} (h : i < 128) : rd (dot (part u) (part v)) (2 * i) =
    (rd u (2 * i) * rd v (2 * i) + rd u (2 * i + 256) * rd v (2 * i + 256) + rd u (2 * i + 512) * rd v (2 * i + 512) + rd u (2 * i + 768) * rd v (2 * i + 768) +
      (rd u (2 * i + 1) * rd v (2 * i + 1) + rd u (2 * i + 257) * rd v (2 * i + 257) + rd u (2 * i + 513) * rd v (2 * i + 513) + rd u (2 * i + 769) * rd v (2 * i + 769)) % 3329 *
        (gamma i % 3329)) % 3329 := by
  have a : 2 * i < 256 := by omega
  have b : 2 * i + 1 < 256 := by omega
  rw [dot, rd_add _ _ a, rd_add _ _ a, rd_add _ _ a, mul_even _ _ h, mul_even _ _ h, mul_even _ _ h, mul_even _ _ h, Nat.add_mod _ (_ % _ * _), ← Nat.mul_mod,
    Nat.add_mul, Nat.add_mul, Nat.add_mul]
  simp only [rd_part _ _ a, rd_part _ _ b, Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.add_assoc, Nat.reduceMul, Nat.reduceAdd]
  omega
theorem dot_odd (u v : Vec) {i : Nat} (h : i < 128) : rd (dot (part u) (part v)) (2 * i + 1) =
    (rd u (2 * i) * rd v (2 * i + 1) + rd u (2 * i + 1) * rd v (2 * i) + rd u (2 * i + 256) * rd v (2 * i + 257) +
      rd u (2 * i + 257) * rd v (2 * i + 256) + rd u (2 * i + 512) * rd v (2 * i + 513) + rd u (2 * i + 513) * rd v (2 * i + 512) + rd u (2 * i + 768) * rd v (2 * i + 769) + rd u (2 * i + 769) * rd v (2 * i + 768)) % 3329 := by
  have a : 2 * i < 256 := by omega
  have b : 2 * i + 1 < 256 := by omega
  rw [dot, rd_add _ _ b, rd_add _ _ b, rd_add _ _ b, mul_odd _ _ h, mul_odd _ _ h, mul_odd _ _ h, mul_odd _ _ h]
  simp only [rd_part _ _ a, rd_part _ _ b, Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.add_assoc, Nat.reduceMul, Nat.reduceAdd]
  omega
theorem dot_congr {u u' v v' : Nat → Poly} (hu : ∀ i, i < 4 → u i = u' i) (hv : ∀ i, i < 4 → v i = v' i) : dot u v = dot u' v' := by
  rw [dot, dot, hu 0 (by decide), hu 1 (by decide), hu 2 (by decide), hv 0 (by decide), hv 1 (by decide), hv 2 (by decide), hu 3 (by decide), hv 3 (by decide)]
theorem of_poly {a : Vec} (h : ∃ f, a = poly f) : a.size = 256 ∧ Bnd a 3329 := by
  obtain ⟨f, rfl⟩ := h; exact ⟨size_poly f, poly_bnd f⟩
end Threshold.Kem
