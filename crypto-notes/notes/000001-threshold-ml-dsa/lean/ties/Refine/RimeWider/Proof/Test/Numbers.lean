import Refine.RimeWider.Proof.Rows
/-! # The numbers of the two tests at the rows -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)

/-- At a row with a matched table. -/
theorem matched_row {ρ : Row} (h : ρ ∈ rows) {b d m : ℕ} {tab : List ℕ} (e : ρ.test = .matched b d m tab) :
    1 ≤ b ∧ b < 2 ^ 9 ∧ 1 ≤ d ∧ d ≤ 10000 ∧ (m = 10 ∨ m = 20) ∧ tab.length = 20 * m + 2 ∧ 1 ≤ ρ.D ∧ ρ.D < 2 ^ 22 ∧
      2798978 < ρ.V ∧ ρ.V < 2 ^ 26 := by
  obtain ⟨ρ, h9, z₀, rfl⟩ := rows_cases h
  simp only [nine, List.mem_cons, List.not_mem_nil, or_false] at h9
  rcases h9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases z₀ <;> simp only [ramp, grouped, Test.matched.injEq, reduceCtorEq] at e
  all_goals obtain ⟨rfl, rfl, rfl, rfl⟩ := e; decide +kernel
/-- At a row with Rime's own test. -/
theorem own_row {ρ : Row} (h : ρ ∈ rows) {z nom tilt nb : ℕ} {off : ℤ} (e : ρ.test = .own z nom tilt off nb) :
    nb ≤ 13 ∧ 0 < nom ∧ nom < 2 ^ 63 ∧ 4352 * 4 ^ nb * (2 ^ 88 / nom) ≤ 2 ^ 91 ∧ tilt ≤ 64 ∧ off.natAbs ≤ 2 ^ 40 ∧ z < 2 ^ 45 ∧
      1 ≤ ρ.D ∧ ρ.D ≤ 60 := by
  obtain ⟨ρ, h9, z₀, rfl⟩ := rows_cases h
  simp only [nine, List.mem_cons, List.not_mem_nil, or_false] at h9
  rcases h9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases z₀ <;> simp only [ramp, grouped, Test.own.injEq, reduceCtorEq] at e
  all_goals obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e; decide +kernel
end Refine.RimeWider
