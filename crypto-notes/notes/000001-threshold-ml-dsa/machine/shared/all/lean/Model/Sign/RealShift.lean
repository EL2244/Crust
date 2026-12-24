import Model.Sign.Exp
import Model.Sign.Bounds
namespace Sig.RealForm
open Lean.Grind Sig.Real Sig.Exp
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

noncomputable def bw (a : ℝ) : Nat → ℝ
  | 0 => a + 1
  | n + 1 => bw a n / 2

open Classical in
noncomputable def bl (a : ℝ) : Nat → ℝ
  | 0 => 0
  | n + 1 => if (bl a n + bw a (n + 1)) * (bl a n + bw a (n + 1)) ≤ a then bl a n + bw a (n + 1) else bl a n

section
variable {a : ℝ} (ha : 0 ≤ a)
include ha

theorem bw_facts (n : Nat) : 0 < bw a n ∧ bw a n * ((n : ℝ) + 1) ≤ a + 1 := by
  induction n with
  | zero => rw [Noise.cast_zero]; unfold bw; grind
  | succ n ih =>
    have := Noise.mul_nonneg' (Std.le_of_lt ih.1) (Noise.cast_nonneg n)
    rw [Noise.cast_add, Noise.cast_one]; unfold bw; grind

theorem bl_facts (n : Nat) : bl a n * bl a n ≤ a ∧ a ≤ (bl a n + bw a n) * (bl a n + bw a n) := by
  induction n with
  | zero =>
    have := Noise.mul_nonneg' ha ha
    unfold bl bw; grind
  | succ n ih =>
    have e : bw a (n + 1) + bw a (n + 1) = bw a n := by show bw a n / 2 + bw a n / 2 = _; grind
    unfold bl
    split
    · next h => exact ⟨h, by rw [Semiring.add_assoc, e]; exact ih.2⟩
    · next h => exact ⟨ih.1, by grind⟩

theorem bl_nested (n j : Nat) : bl a n ≤ bl a (n + j) ∧ bl a (n + j) + bw a (n + j) ≤ bl a n + bw a n := by
  induction j with
  | zero => rw [Nat.add_zero]; grind
  | succ j ih =>
    have e : bw a (n + j + 1) + bw a (n + j + 1) = bw a (n + j) := by show bw a (n + j) / 2 + bw a (n + j) / 2 = _; grind
    have p := (bw_facts ha (n + j + 1)).1
    have c : bl a (n + j + 1) = bl a (n + j) + bw a (n + j + 1) ∨ bl a (n + j + 1) = bl a (n + j) := by
      rw [bl]; split
      · exact Or.inl rfl
      · exact Or.inr rfl
    rw [← Nat.add_assoc]
    generalize n + j + 1 = k at *
    generalize n + j = l at *
    grind

theorem bw_small (ε : ℝ) (hε : 0 < ε) : ∃ N, ∀ n, N ≤ n → bw a n ≤ ε := by
  obtain ⟨N, hN⟩ := Real.archimedean ((a + 1) * ε⁻¹)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := (bw_facts ha n).2
  have h2 : (N : ℝ) ≤ (n : ℝ) := Noise.cast_le hn
  have h3 := Noise.mul_le_left (Std.le_of_lt hε) (show (a + 1) * ε⁻¹ ≤ (n : ℝ) + 1 by grind)
  have h4 := Field.mul_inv_cancel (a := ε) (by grind)
  rw [show ε * ((a + 1) * ε⁻¹) = (a + 1) * (ε * ε⁻¹) by grind, h4] at h3
  apply le_of_mul_succ n; grind

theorem bl_between {N n : Nat} (h : N ≤ n) : bl a N ≤ bl a n ∧ bl a n + bw a n ≤ bl a N + bw a N := by
  have := bl_nested ha N (n - N)
  rwa [show N + (n - N) = n by omega] at this

theorem exists_sqrt : ∃ r : ℝ, 0 ≤ r ∧ r * r = a := by
  obtain ⟨y, hy⟩ := Real.complete (bl a) (fun ε hε => by
    obtain ⟨N, hN⟩ := bw_small ha ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have := hN N (Nat.le_refl N)
    have := bl_between ha hm
    have := bl_between ha hn
    have := (bw_facts ha m).1
    grind)
  have hl : IsLim (bl a) y := hy
  have hu : IsLim (fun n => bl a n + bw a n) y := fun ε hε => by
    obtain ⟨N, hN⟩ := bw_small ha (ε / 2) (by grind)
    obtain ⟨M, hM⟩ := hy (ε / 2) (by grind)
    refine ⟨N + M, fun n hn => ?_⟩
    have := hN n (by omega)
    have := hM n (by omega)
    have := (bw_facts ha n).1
    show bl a n + bw a n - y ≤ ε ∧ y - (bl a n + bw a n) ≤ ε
    grind
  refine ⟨y, hl.ge 0 (fun n hn => (bl_between ha hn).1), Std.le_antisymm ?_ ?_⟩
  · exact (hl.mul hl).le 0 (fun n _ => (bl_facts ha n).1)
  · exact (hu.mul hu).ge 0 (fun n _ => (bl_facts ha n).2)

end

open Classical in
noncomputable def sqrt (a : ℝ) : ℝ := if h : 0 ≤ a then Classical.choose (exists_sqrt h) else 0

theorem sqrt_spec {a : ℝ} (h : 0 ≤ a) : 0 ≤ sqrt a ∧ sqrt a * sqrt a = a := by
  unfold sqrt; rw [dif_pos h]; exact Classical.choose_spec (exists_sqrt h)

theorem le_of_sq_le {x y : ℝ} (hy : 0 ≤ y) (h : x * x ≤ y * y) : x ≤ y := by
  apply LinearOrder.le_of_not_lt; intro hl
  have := Noise.mul_pos' (a := x - y) (b := x + y) (by grind) (by grind)
  grind

theorem sqrt_le {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) (h : a ≤ y * y) : sqrt a ≤ y :=
  le_of_sq_le hy (by rw [(sqrt_spec ha).2]; exact h)

end Sig.RealForm
