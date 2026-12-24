import Refine.RimeStamped.Proof.NarrowCos
/-! # narrow.rs: the values at two roots from four sums -/
namespace Rime.Mldsa87.StampedTie.Narrow
open Finset
/-- The differences and the sums of a folded polynomial, and the cosines and sines at the odd number r, at place p below 128. -/
def lo (f : ℕ → ℤ) (p : ℕ) : ℤ := if p = 0 then f 0 else f p - f (256 - p)
def hi (f : ℕ → ℤ) (p : ℕ) : ℤ := if p = 0 then f 128 else f p + f (256 - p)
def wc (r p : ℕ) : ℤ := tab (p * r)
def ws (r p : ℕ) : ℤ := if p = 0 then tab (128 * r + 384) else tab (p * r + 384)
theorem halves (h : ℕ → ℤ) : ∑ p ∈ range 256, h p = ∑ p ∈ range 128, (h p + if p = 0 then h 128 else h (256 - p)) := by
  rw [sum_add_distrib, show 256 = 128 + 128 from rfl, sum_range_add, ← sum_range_reflect (fun p => h (128 + p)), sum_range_succ (n := 127) fun j => h (128 + (128 - 1 - j)),
    sum_range_succ' (n := 127) fun p => if p = 0 then h 128 else h (128 + 128 - p)]
  refine congrArg _ (congrArg₂ (· + ·) (sum_congr rfl fun p hp => ?_) rfl)
  rw [if_neg (by omega)]; exact congrArg h (by have := mem_range.1 hp; omega)
theorem parity (g : ℕ → ℤ) (n : ℕ) : ∑ p ∈ range (2 * n), g p = ∑ b ∈ range n, g (2 * b) + ∑ b ∈ range n, g (2 * b + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [show 2 * (n + 1) = 2 * n + 1 + 1 from rfl, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]; ring
variable (f : ℕ → ℤ) (s : ℕ)
theorem mirror {p : ℕ} (hp : p ≤ 256) : (256 - p) * (2 * s + 1) + p * (2 * s + 1) = 512 * s + 256 := by
  rw [← add_mul, Nat.sub_add_cancel hp]; ring
theorem real_part : ∑ p ∈ range 256, f p * cs (p * (2 * s + 1)) = ∑ p ∈ range 128, lo f p * wc (2 * s + 1) p := by
  simp only [cs_tab]
  rw [halves]
  refine sum_congr rfl fun p hp => ?_
  have := mirror s (p := p) (by have := mem_range.1 hp; omega)
  unfold lo wc
  split
  · rw [tab_zero (a := 128 * (2 * s + 1)) (by omega), ‹p = 0›]; ring
  · rw [tab_odd (a := (256 - p) * (2 * s + 1)) (b := p * (2 * s + 1)) (by omega)]; ring
theorem imaginary_part : ∑ p ∈ range 256, f p * cs (p * (2 * s + 1) + 384) = ∑ p ∈ range 128, hi f p * ws (2 * s + 1) p := by
  simp only [cs_tab]
  rw [halves]
  refine sum_congr rfl fun p hp => ?_
  have := mirror s (p := p) (by have := mem_range.1 hp; omega)
  unfold hi ws
  split
  · rw [‹p = 0›, tab_zero (a := 0 * (2 * s + 1) + 384) (by omega)]; ring
  · rw [tab_even (a := (256 - p) * (2 * s + 1) + 384) (b := p * (2 * s + 1) + 384) (by omega)]; ring
/-- The four sums at the root s. -/
def part (r a : ℕ) : ℤ := ∑ b ∈ range 64, if a < 2 then lo f (2 * b + a) * wc r (2 * b + a) else hi f (2 * b + (a - 2)) * ws r (2 * b + (a - 2))
/-- The value at the root s for the sign 1, and at the root 127 - s for the sign -1. -/
theorem value_at (g : Fin 256 → ℤ) (hg : ∀ p, g p = f p) (z : Fin 128) (σ : ℤ) (hs : s < 64) (hz : σ = 1 ∧ z = s ∨ σ = -1 ∧ z = 127 - s) :
    atRoot z g = (part f (2 * s + 1) 0 + σ * part f (2 * s + 1) 1, σ * part f (2 * s + 1) 2 + part f (2 * s + 1) 3) := by
  simp only [atRoot, hg, Fin.sum_univ_eq_sum_range (fun p => f p * cs (p * (2 * z.val + 1))),
    Fin.sum_univ_eq_sum_range (fun p => f p * cs (p * (2 * z.val + 1) + 384)), real_part, imaginary_part]
  rw [parity _ 64, parity _ 64]
  simp only [part, Nat.ofNat_pos, Nat.one_lt_ofNat, lt_self_iff_false, show ¬ 3 < 2 by decide, if_true, if_false, add_zero, Nat.sub_self,
    show 3 - 2 = 1 from rfl, mul_sum]
  obtain ⟨rfl, e⟩ | ⟨rfl, e⟩ := hz
  · simp only [e, one_mul]
  · have m (p : ℕ) : p * (2 * z.val + 1) + p * (2 * s + 1) = 256 * p := by rw [← mul_add, mul_comm]; congr 1; omega
    refine congrArg₂ Prod.mk (congrArg₂ (· + ·) (sum_congr rfl fun b _ => ?_) (sum_congr rfl fun b _ => ?_))
      (congrArg₂ (· + ·) (sum_congr rfl fun b _ => ?_) (sum_congr rfl fun b _ => ?_))
    · have := m (2 * b); rw [wc, wc, tab_even (b := 2 * b * (2 * s + 1)) (by omega)]
    · have := m (2 * b + 1); rw [wc, wc, tab_odd (b := (2 * b + 1) * (2 * s + 1)) (by omega)]; ring
    · have := m (2 * b); unfold ws; split
      · rw [tab_odd (b := 128 * (2 * s + 1) + 384) (by omega)]; ring
      · rw [tab_odd (b := 2 * b * (2 * s + 1) + 384) (by omega)]; ring
    · have := m (2 * b + 1); rw [ws, ws, if_neg (by omega), if_neg (by omega), tab_even (b := (2 * b + 1) * (2 * s + 1) + 384) (by omega)]
end Rime.Mldsa87.StampedTie.Narrow
