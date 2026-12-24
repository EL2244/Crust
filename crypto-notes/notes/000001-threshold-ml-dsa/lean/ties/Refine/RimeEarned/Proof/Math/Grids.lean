import Refine.RimeEarned.Proof.Math.Rows
/-! # The ranges of coarse and fine points -/
namespace Refine.RimeEarned.Grids
open Fips204
variable {ρ : Row}

/-- A coarse point and its noise stay in range. -/
theorem coarse_range {r : RimeCapped.Row} (hL : r.L ∈ [16, 22, 24, 31, 32]) (hh : r.hA ≤ 9) {u : ℕ} {k : ℤ} (hu : u < q)
    (hk : (min (u / r.coarse.D) (r.coarse.N - 1) : ℕ) - (r.coarse.h : ℤ) < k ∧
      k ≤ (min (u / r.coarse.D) (r.coarse.N - 1) : ℕ) + (r.coarse.h : ℤ)) :
    (-(r.hA : ℤ) ≤ k ∧ k < 16 * r.L + r.hA) ∧ |r.gA k - u| ≤ (r.hA * r.dA + 1 : ℕ) := by
  change u < 8380417 at hu
  rw [abs_le]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with e | e | e | e | e <;>
    simp only [RimeCapped.Row.coarse, RimeCapped.Row.gA, RimeCapped.Row.dA, G, e, Nat.reduceMul, Nat.reduceDiv, Nat.reduceSub,
      Nat.cast_ofNat] at hk ⊢ <;> omega
/-- The ranges of one scored place. -/
structure Place (ρ : Row) (k n : ℤ) : Prop where
  (point : -(ρ.hA : ℤ) ≤ k ∧ k < 16 * ρ.L + ρ.hA) (noise : |n| ≤ (ρ.hA * ρ.dA + 1 : ℕ)) (image : 0 ≤ ρ.gA k - n ∧ ρ.gA k - n < q)
theorem values : ∀ ρ ∈ rows, (ρ.L, ρ.L', ρ.L'', ρ.hA, ρ.hB, ρ.bA, ρ.bB) ∈
    [(24, 4, 58, 7, 12, 6185, 22439), (31, 3, 58, 8, 11, 8103, 27020), (22, 3, 44, 8, 10, 4363, 17453), (32, 4, 85, 7, 12, 10596, 46729),
     (32, 4, 85, 7, 11, 10596, 51778), (31, 3, 52, 7, 10, 9899, 32412), (31, 3, 56, 8, 10, 8934, 32412), (32, 4, 84, 7, 12, 10596, 38619),
     (32, 4, 81, 7, 12, 10596, 38619)] := by decide +kernel
set_option maxHeartbeats 800000 in
theorem fine_range (hρ : ρ ∈ rows) {k n o k' : ℤ} {a : ℕ} (h : Place ρ k n)
    (ho : o = if ρ.bB * (ρ.gA k - n) + ρ.bA * n < 0 then -1 else if ρ.bB * q ≤ ρ.bB * (ρ.gA k - n) + ρ.bA * n then 1 else 0)
    (ha : a = ρ.bB * (ρ.gA k - n) + ρ.bA * n - o * ρ.bB * q)
    (hk : (min (a / ρ.fine.D) (ρ.fine.N - 1) : ℕ) - (ρ.fine.h : ℤ) < k' ∧ k' ≤ (min (a / ρ.fine.D) (ρ.fine.N - 1) : ℕ) + (ρ.fine.h : ℤ)) :
    let z := k' + 16 * ρ.L * ρ.L' * o
    (-(16 * ρ.L * ρ.L' : ℤ) ≤ z ∧ z < 2 * (16 * ρ.L * ρ.L')) ∧ |z - ρ.L' * k| ≤ (2 * ρ.L'' : ℕ) ∧ |ρ.gB z - (ρ.gA k - n)| ≤ (2 ^ 20 : ℕ) := by
  obtain ⟨h1, h2, h3⟩ := h
  have q0 : (q : ℤ) = 8380417 := rfl
  rw [abs_le] at h2
  rw [q0] at h3 ho ha
  simp only [abs_le]
  have := values ρ hρ
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
  rcases this with e | e | e | e | e | e | e | e | e <;> obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e <;>
    simp only [RimeCapped.Row.fine, RimeCapped.Row.gA, RimeCapped.Row.gB, RimeCapped.Row.dA, RimeCapped.Row.dB, G, e1, e2, e3, e4, e5,
      e6, e7, Nat.reduceMul, Nat.reduceDiv, Nat.reduceSub, Nat.cast_ofNat, Int.reduceMul] at h1 h2 h3 ho ha hk ⊢ <;>
    split_ifs at ho <;> subst ho <;> omega
theorem steps : ∀ ρ ∈ rows, ρ.dA ≤ 2 ^ 15 ∧ ρ.dB ≤ 2 ^ 15 ∧ 16 * ρ.L * ρ.L' ≤ 2 ^ 12 ∧ ρ.hA * ρ.dA + 1 ≤ 2 ^ 20 ∧
    ρ.wide.hA * ρ.wide.dA + 1 ≤ 2 ^ 20 := by decide +kernel
theorem noise_small (hρ : ρ ∈ rows) (p : ℕ) : (ρ.grid p).hA * (ρ.grid p).dA + 1 ≤ 2 ^ 20 := by
  unfold RimeCappedLevers.Row.grid; split
  exacts [(steps ρ hρ).2.2.2.2, (steps ρ hρ).2.2.2.1]
end Refine.RimeEarned.Grids
