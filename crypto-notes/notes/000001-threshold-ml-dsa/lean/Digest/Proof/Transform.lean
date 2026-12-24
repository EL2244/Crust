import Digest.Ring
import Fips204.Proof.Ntt

/-!
# The transform over any ring with a root of X^256 + 1

Let ψ^256 = -1 in a commutative ring. The values root i = ψ^(2 BitRev8(i) + 1) are roots of X^256 + 1, so evaluation at
them respects products. blockEval s w i is the value at root i of the block of length s that holds place i. A forward
layer of butterflies halves the blocks and keeps these values, and an inverse layer doubles blocks and values. If 2 is a
unit, the values fix the polynomial.
-/

namespace Digest.Transform

open Finset Fips204.Ntt

variable {S : Type} [CommRing S] (ψ : S)

def root (i : ℕ) : S := ψ ^ (2 * brv i + 1)
def zeta (m : ℕ) : S := ψ ^ brv m
/-- A forward layer. Block b reads zeta (128 / len + b). -/
def fwd (len : ℕ) (w : ℕ → S) (x : ℕ) : S :=
  if x % (2 * len) < len then w x + zeta ψ (128 / len + x / (2 * len)) * w (x + len)
  else w (x - len) - zeta ψ (128 / len + x / (2 * len)) * w x
/-- An inverse layer. Block b reads zeta (256 / len - 1 - b). -/
def inv (len : ℕ) (w : ℕ → S) (x : ℕ) : S :=
  if x % (2 * len) < len then w x + w (x + len)
  else -zeta ψ (256 / len - 1 - x / (2 * len)) * (w (x - len) - w x)
def blockEval (s : ℕ) (w : ℕ → S) (i : ℕ) : S := ∑ j ∈ range s, w (s * (i / s) + j) * root ψ i ^ j

variable {ψ}

theorem blockEval_congr {s : ℕ} (h : s ∈ 256 :: lens) {w w' : ℕ → S} (e : ∀ x < 256, w x = w' x) {i : ℕ}
    (hi : i < 256) : blockEval ψ s w i = blockEval ψ s w' i :=
  sum_congr rfl fun j hj => by rw [e _ (idx_block h i j hi (mem_range.1 hj))]
theorem blockEval_one (w : ℕ → S) (i : ℕ) : blockEval ψ 1 w i = w i := by simp [blockEval]
theorem blockEval_all (w : ℕ → S) (i : Fin 256) : blockEval ψ 256 w i = ∑ u : Fin 256, w u * root ψ i ^ u.val := by
  rw [blockEval, Nat.div_eq_of_lt i.isLt, Nat.mul_zero, Finset.sum_range]
  exact sum_congr rfl fun j _ => by rw [Nat.zero_add]

variable (hψ : ψ ^ 256 = -1)
include hψ

theorem root_pow (i : ℕ) : root ψ i ^ 256 = -1 := by
  rw [root, ← pow_mul, mul_comm, pow_mul, hψ]
  exact Odd.neg_one_pow ⟨brv i, rfl⟩

theorem blockEval_fwd {len : ℕ} (h : len ∈ lens) (w : ℕ → S) {i : ℕ} (hi : i < 256) :
    blockEval ψ len (fwd ψ len w) i = blockEval ψ (2 * len) w i := by
  have h512 : ψ ^ 512 = 1 := by rw [show 512 = 256 * 2 from rfl, pow_mul, hψ]; ring
  have hz : root ψ i ^ len = (if i / len % 2 = 0 then 1 else -1) * zeta ψ (128 / len + i / (2 * len)) := by
    rw [root, ← pow_mul, pow_eq_pow_mod _ h512, brv_root len h i hi, zeta, pow_add]
    split_ifs
    · ring
    · rw [hψ]; ring
  have hs : blockEval ψ (2 * len) w i = ∑ j ∈ range len, (w (2 * len * (i / (2 * len)) + j) * root ψ i ^ j +
      w (2 * len * (i / (2 * len)) + (len + j)) * root ψ i ^ (len + j)) := by
    rw [sum_add_distrib, ← sum_range_add (fun j => w (2 * len * (i / (2 * len)) + j) * root ψ i ^ j), ← two_mul]
    rfl
  rw [hs, blockEval]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [pow_add, hz, fwd]
  by_cases hc : i / len % 2 = 0
  · obtain ⟨a2, a3, a4, a5⟩ := idx_even h i j hi hj hc
    rw [if_pos a2, if_pos hc, a3, a4, a5]
    ring
  · obtain ⟨a2, a3, a4, a5⟩ := idx_odd h i j hi hj hc
    rw [if_neg a2, if_neg hc, a3, a4, a5]
    ring

theorem zeta_pair {len : ℕ} (h : len ∈ lens) (b : ℕ) (hb : b < 128 / len) :
    zeta ψ (128 / len + b) * zeta ψ (256 / len - 1 - b) = -1 := by
  rw [zeta, zeta, ← pow_add, brv_pair len h _ hb, hψ]

/-- A forward layer undoes an inverse layer up to the factor 2. -/
theorem fwd_inv {len : ℕ} (h : len ∈ lens) (w : ℕ → S) {x : ℕ} (hx : x < 256) :
    fwd ψ len (inv ψ len w) x = 2 * w x := by
  rw [fwd]
  by_cases hc : x % (2 * len) < len
  · obtain ⟨_, a2, a3, a4⟩ := idx_lo h x hx hc
    rw [if_pos hc, inv, inv, if_pos hc, if_neg a2, a3, Nat.add_sub_cancel]
    linear_combination (w (x + len) - w x) * zeta_pair hψ h _ a4
  · obtain ⟨a1, a2, _, a4⟩ := idx_hi h x hx hc
    rw [if_neg hc, inv, inv, if_neg hc, if_pos a2, a1]
    linear_combination (w (x - len) - w x) * zeta_pair hψ h _ a4

theorem blockEval_inv {len : ℕ} (h : len ∈ lens) (w : ℕ → S) {i : ℕ} (hi : i < 256) :
    blockEval ψ (2 * len) (inv ψ len w) i = 2 * blockEval ψ len w i := by
  rw [← blockEval_fwd hψ h _ hi, blockEval_congr (List.mem_cons_of_mem _ h) (fun x hx => fwd_inv hψ h w hx) hi]
  simp only [blockEval, mul_sum, mul_assoc]

/-- A forward layer that gives zero took zero, if 2 has an inverse. -/
theorem zero_of_fwd {half : S} (h2 : half * 2 = 1) {len : ℕ} (h : len ∈ lens) {w : ℕ → S}
    (hw : ∀ x < 256, fwd ψ len w x = 0) : ∀ x < 256, w x = 0 := by
  have pair (x : ℕ) (hx : x < 256) (hc : x % (2 * len) < len) : w x = 0 ∧ w (x + len) = 0 := by
    obtain ⟨a1, a2, a3, a4⟩ := idx_lo h x hx hc
    have lo := hw x hx
    have hi := hw _ a1
    rw [fwd, if_pos hc] at lo
    rw [fwd, if_neg a2, a3, Nat.add_sub_cancel] at hi
    have hz := zeta_pair hψ h _ a4
    exact ⟨by linear_combination half * (lo + hi) - w x * h2,
      by linear_combination -half * zeta ψ (256 / len - 1 - x / (2 * len)) * (lo - hi) +
        2 * half * w (x + len) * hz - w (x + len) * h2⟩
  intro x hx
  by_cases hc : x % (2 * len) < len
  · exact (pair x hx hc).1
  · obtain ⟨a1, a2, -⟩ := idx_hi h x hx hc
    exact a1 ▸ (pair _ (by omega) a2).2

/-- A polynomial that vanishes at all 256 roots is zero. -/
theorem zero_of_values {half : S} (h2 : half * 2 = 1) {w : ℕ → S} (hw : ∀ i < 256, blockEval ψ 256 w i = 0) :
    ∀ x < 256, w x = 0 := by
  have step {len : ℕ} (h : len ∈ lens) (ih : ∀ w : ℕ → S, (∀ i < 256, blockEval ψ len w i = 0) → ∀ x < 256, w x = 0)
      (w : ℕ → S) (hw : ∀ i < 256, blockEval ψ (2 * len) w i = 0) : ∀ x < 256, w x = 0 :=
    zero_of_fwd hψ h2 h (ih _ fun i hi => (blockEval_fwd hψ h w hi).trans (hw i hi))
  exact step (len := 128) (by decide) (step (len := 64) (by decide) (step (len := 32) (by decide)
    (step (len := 16) (by decide) (step (len := 8) (by decide) (step (len := 4) (by decide)
    (step (len := 2) (by decide) (step (len := 1) (by decide) fun w h x hx => blockEval_one w x ▸ h x hx))))))) w hw

/-- Two polynomials with the same values at the roots are equal. -/
theorem eq_of_values {half : S} (h2 : half * 2 = 1) {f g : Poly 256 S}
    (h : ∀ i : Fin 256, ∑ u, f u * root ψ i ^ u.val = ∑ u, g u * root ψ i ^ u.val) : f = g := by
  ext u
  have := zero_of_values hψ h2 (w := fun x => if hx : x < 256 then f ⟨x, hx⟩ - g ⟨x, hx⟩ else 0) (fun i hi => by
    rw [blockEval_all _ ⟨i, hi⟩]
    simp only [Fin.is_lt, dite_true, Fin.eta, sub_mul, sum_sub_distrib, h ⟨i, hi⟩, sub_self]) u u.isLt
  simpa [sub_eq_zero] using this

omit hψ in
/-- Evaluation at a root of X^256 + 1 respects products. -/
theorem eval_mul {x : S} (hx : x ^ 256 = -1) (f g : Poly 256 S) :
    ∑ u, (f * g) u * x ^ u.val = (∑ u, f u * x ^ u.val) * ∑ u, g u * x ^ u.val := by
  simp only [Poly.mul_apply, sum_mul]
  rw [sum_comm]
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun m e : Fin 256 => f m * x ^ m.val * (g e * x ^ e.val))]
  refine sum_congr rfl fun e _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight e)]
  refine sum_congr rfl fun m _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  unfold Poly.sign
  have hm := m.isLt
  have he := e.isLt
  by_cases h : m.val + e.val < 256
  · rw [if_pos (by rw [Fin.le_def, Fin.val_add]; omega), show (m + e).val = m.val + e.val by rw [Fin.val_add]; omega]
    ring
  · have h1 : (m + e).val + 256 = m.val + e.val := by rw [Fin.val_add]; omega
    have h2 : x ^ m.val * x ^ e.val = -x ^ (m + e).val := by rw [← pow_add, ← h1, pow_add, hx]; ring
    rw [if_neg (by rw [Fin.le_def]; omega)]
    linear_combination (-f m * g e) * h2

end Digest.Transform
