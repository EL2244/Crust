import Aggregate.Inner.Statement.Unpack

open Finset Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Iop.Decode

theorem bit_range (b : Bool) : 0 ≤ bit b ∧ bit b ≤ 1 := by cases b <;> simp [bit]

theorem plane_range (L : ℕ → W) (π u : ℕ) : 0 ≤ plane L π u ∧ plane L π u ≤ 1 := bit_range _

theorem bits_range (L : ℕ → W) (π n u : ℕ) : 0 ≤ bits L π n u ∧ bits L π n u ≤ 2 ^ n - 1 := by
  induction n with
  | zero => simp [bits]
  | succ n ih =>
    have h := plane_range L (π + n) u
    have hp : (0 : ℤ) < 2 ^ n := by positivity
    unfold bits at ih ⊢
    rw [sum_range_succ, pow_succ]
    constructor <;> nlinarith [ih.1, ih.2, h.1, h.2]

theorem bits_add (L : ℕ → W) (π a b u : ℕ) :
    bits L π (a + b) u = bits L π a u + 2 ^ a * bits L (π + a) b u := by
  unfold bits
  rw [sum_range_add, mul_sum]
  congr 1
  exact sum_congr rfl fun e _ => by rw [pow_add, add_assoc]; ring

theorem plane_shown {L clear : ℕ → W} (h : Shows L clear) {π u : ℕ} (hu : u < 256)
    (hπ : (28 ≤ π ∧ π < 60) ∨ (80 ≤ π ∧ π < 100)) : plane L π u = plane clear π u := by
  unfold plane
  rw [h _ (by simp only [mem_union, mem_Icc]; omega)]

theorem bits_shown {L clear : ℕ → W} (h : Shows L clear) {π n u : ℕ} (hu : u < 256)
    (hπ : (28 ≤ π ∧ π + n ≤ 60) ∨ (80 ≤ π ∧ π + n ≤ 100)) : bits L π n u = bits clear π n u :=
  sum_congr rfl fun e he => by rw [plane_shown h hu (by have := mem_range.1 he; omega)]

theorem Z_range (L : ℕ → W) (m u : ℕ) : 0 ≤ Z L m u ∧ Z L m u ≤ 1048182 := by
  have h1 := bits_range L (20 * m) 19 u
  have h2 := plane_range L (20 * m + 19) u
  unfold Z; constructor <;> omega

theorem loD_range (L : ℕ → W) (m u : ℕ) : 0 ≤ loD L m u ∧ loD L m u ≤ 1654 := by
  have h1 := bits_range L (20 * m) 10 u
  have h2 := plane_range L (20 * m + 19) u
  unfold loD; constructor <;> omega

theorem hiD_range (L : ℕ → W) (m u : ℕ) : 0 ≤ hiD L m u ∧ hiD L m u ≤ 1022 := by
  have h1 := bits_range L (20 * m + 10) 9 u
  have h2 := plane_range L (20 * m + 19) u
  unfold hiD; constructor <;> omega

theorem hc_range (L : ℕ → W) (u : ℕ) : 0 ≤ hc L u ∧ hc L u ≤ 255 := by
  have h0 := plane_range L (122 + 24 * 0) u
  have h1 := plane_range L (122 + 24 * 1) u
  have h2 := plane_range L (122 + 24 * 2) u
  have h3 := plane_range L (122 + 24 * 3) u
  have h4 := plane_range L (122 + 24 * 4) u
  have h5 := plane_range L (122 + 24 * 5) u
  have h6 := plane_range L 250 u
  have h7 := plane_range L 251 u
  unfold hc
  simp only [sum_range_succ, range_zero, sum_empty]
  constructor <;> omega

theorem lo_add_hi (L : ℕ → W) (m u : ℕ) : loD L m u + 1024 * hiD L m u = Z L m u := by
  unfold loD hiD Z
  rw [show 19 = 10 + 9 from rfl, bits_add]
  ring

theorem e1_range (L : ℕ → W) (u : ℕ) : 0 ≤ e1 L u ∧ e1 L u ≤ 25590 := by
  have h1 := loD_range L 0 u
  have h2 := bits_range L 20 8 u
  have h3 := plane_range L 39 u
  unfold e1; constructor <;> omega

theorem e2_range (L : ℕ → W) (u : ℕ) : 0 ≤ e2 L u ∧ e2 L u ≤ 67084670 := by
  have h1 := hiD_range L 0 u
  have h2 := Z_range L 3 u
  unfold e2; constructor <;> omega

theorem digits_ofParts (L : ℕ → W) : Digits (ofParts (digit L)) := by
  intro x _
  unfold ofParts digit bound
  beta_reduce
  split_ifs
  · exact loD_range _ _ _
  · exact hiD_range _ _ _
  · exact hc_range _ _
  · exact ⟨le_rfl, le_rfl⟩

theorem dec_split : DecSplitStmt := by
  intro L clear h u hu
  have z2 : Z L 2 u = Z clear 2 u := by
    unfold Z; rw [bits_shown h hu (by omega), plane_shown h hu (by omega)]
  have z4 : Z L 4 u = Z clear 4 u := by
    unfold Z; rw [bits_shown h hu (by omega), plane_shown h hu (by omega)]
  have y1 : Y1 L u = Y1 clear u := by
    unfold Y1; rw [bits_shown h hu (by omega), plane_shown h hu (by omega)]
  refine ⟨?_, (e1_range L u).1, (e1_range L u).2, ?_, (e2_range L u).1, (e2_range L u).2⟩
  · rw [← z2, ← y1]
    have := bits_add L 20 8 11 u
    unfold c1 Y1 e1
    rw [show Z L 1 u = bits L 20 (8 + 11) u + 523895 * plane L 39 u from rfl, this]
    ring
  · rw [← z4]; unfold c2 e2; ring

end Aggregate.Iop.Decode
