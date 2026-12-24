import Common.Hops.Proof.Tools
import Common.Tools.Prog
import MoulinUnaided.Proof.Signer.G.SpecLaw
noncomputable section
namespace MoulinUnaided.Box
open Common Finset Real
set_option exponentiation.threshold 6000
theorem collide_le_of {n d h j k : ℕ} {P C r e : ℝ} (hk : k = 1 ∨ k = 2) (hp : ((d : ℝ) + h) * (n + h) ≤ P) (hc : (n : ℝ) + h ≤ C)
    (hj : j ≤ 2 ^ 110) (r0 : 0 ≤ r) (hr : 18 * P ≤ r ^ 2)
    (he : 1.002 * ((2 * r + 2 ^ 110) ^ 2 * ((3 * C + 2 ^ 110) * (1 / 2 ^ 512))) ≤ e) :
    1.002 * (Gains.quantum n d h).collide k j (1 / 2 ^ 512) ≤ e := by
  have hj : (j : ℝ) ≤ 2 ^ 110 := by exact_mod_cast hj
  have n0 : (0 : ℝ) ≤ n := by positivity
  have d0 : (0 : ℝ) ≤ d := by positivity
  have h0 : (0 : ℝ) ≤ h := by positivity
  obtain ⟨i0, i, k'⟩ : 0 ≤ max (2 * (k : ℝ) - 1) 0 ∧ max (2 * (k : ℝ) - 1) 0 ≤ 3 ∧ (k : ℝ) ≤ 3 := by
    rcases hk with rfl | rfl <;> norm_num
  have k0 : (0 : ℝ) ≤ k := by positivity
  simp only [Gains.quantum]
  generalize max (2 * (k : ℝ) - 1) 0 = x at *
  have a : x * d + k * h ≤ 3 * (d + h) := by nlinarith
  have c : x * n + k * h ≤ 3 * (n + h) := by nlinarith
  have s : √(2 * (x * d + k * h) * (x * n + k * h)) ≤ r := sqrt_le_iff.2 ⟨r0, by
    have := mul_le_mul a c (by positivity) (by positivity)
    nlinarith⟩
  refine le_trans ?_ he
  have c' : x * n + k * h ≤ 3 * C := by linarith
  gcongr
abbrev mixed (n d h : ℕ) (c : ℕ → ℕ → ℝ → ℝ) : Gains := { Gains.quantum n d h with collide := c }
theorem ranged_gains (T : Hop.Tools) {I Q α : Type} {R : Q → Type} {o : Q → Bool} {A : Quantum.Attacker I Q R α} {n d h : ℕ} {e : ℝ}
    (caps : A.Caps o 1 n d h) (r : Ranged o A.shadow n d h e) : ∃ c, (mixed n d h c).Bounds o A.shadow ∧
      ∀ k j, k = 1 ∨ k = 2 → j ≤ 2 ^ 110 → 0 ≤ c k j (1 / 2 ^ 512) ∧ 1.002 * c k j (1 / 2 ^ 512) ≤ e := by
  have q := (T.meets _ _ _ _ _).2 A n d h caps
  have z (k j : ℕ) : 0 ≤ (Gains.quantum n d h).collide k j (1 / 2 ^ 512) := by simp only [Gains.quantum]; positivity
  rcases r with ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩
  · exact ⟨_, q, fun k j hk hj => ⟨z k j, collide_le_of (P := 2 ^ 128 * 2 ^ 128) (C := 2 ^ 128) (r := 4.243 * 2 ^ 128) hk
      (by exact_mod_cast Nat.mul_le_mul b a) (by exact_mod_cast a) hj (by positivity) (by norm_num) (by norm_num)⟩⟩
  · have c : n + h ≤ 2 ^ 182 + 2 ^ 40 := by omega
    exact ⟨_, q, fun k j hk hj => ⟨z k j, collide_le_of (P := 2 ^ 40 * (2 ^ 182 + 2 ^ 40)) (C := 2 ^ 182 + 2 ^ 40) (r := 4.244 * 2 ^ 111) hk
      (by exact_mod_cast Nat.mul_le_mul b c) (by exact_mod_cast c) hj (by positivity) (by norm_num) (by norm_num)⟩⟩
  · exact ⟨_, q, fun k j hk hj => ⟨z k j, collide_le_of (P := 2 ^ 249) (C := 2 ^ 182) (r := 6 * 2 ^ 124) hk
      (by exact_mod_cast b) (by exact_mod_cast a) hj (by positivity) (by norm_num) (by norm_num)⟩⟩
  · have p := (T.meets _ _ _ _ _).1 A.shadow _ a
    refine ⟨(Gains.counted (2 ^ 194)).collide, fun k m => ⟨fun μ u => ⟨((q k m).1 μ u).1, ((q k m).1 μ u).2.1, ((p k m).1 μ u).2.2.1,
      ((q k m).1 μ u).2.2.2⟩, (q k m).2⟩, fun k j hk hj => ?_⟩
    have hj : (j : ℝ) ≤ 2 ^ 110 := by exact_mod_cast hj
    have j0 : (0 : ℝ) ≤ j := by positivity
    obtain ⟨k1, k2⟩ : (1 : ℝ) ≤ k ∧ (k : ℝ) ≤ 2 := by rcases hk with rfl | rfl <;> norm_num
    simp only [Gains.counted]
    rw [Nat.cast_pow, Nat.cast_ofNat]
    generalize hx : (k : ℝ) * 2 ^ 194 + j = x
    have x1 : 1 ≤ x := by nlinarith
    have x2 : x ≤ 2 ^ 196 := by nlinarith
    have := mul_le_mul x2 (show x - 1 ≤ 2 ^ 196 by linarith) (by linarith) (by positivity)
    exact ⟨by have := mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ x - 1 by linarith); positivity, by linarith⟩
end MoulinUnaided.Box
