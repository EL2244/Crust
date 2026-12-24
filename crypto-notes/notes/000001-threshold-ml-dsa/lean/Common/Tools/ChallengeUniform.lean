import Common.Tools.ChallengeCountAll
import Common.Tools.ChallengeMoment
/-! # SampleInBall is uniform on B_49 where the stream suffices, and its moment bound -/

open Finset
open scoped Classical

namespace Common.Challenge

attribute [local irreducible] ball
set_option linter.constructorNameAsVariable false

/-- The number of B-byte streams with property P. -/
noncomputable def streamCount (B : ℕ) (P : List Byte → Prop) : ℕ :=
  #{f : Fin B → Byte | P (List.ofFn f)}

/-- How often each element of B_49 is produced. -/
def hits (L : ℕ) : ℕ := okCount L (List.range' 207 49) * (2 ^ 15 * Nat.factorial 49)

theorem streamCount_law (L : ℕ) (Q : Option (Fin 256 → ℤ) → Prop) :
    streamCount (8 + L) (fun s => Q (sampleInBall s)) =
      hits L * (∑ c ∈ ball 49, if Q (some c) then 1 else 0) +
        256 ^ 8 * failCount L (List.range' 207 49) * if Q none then 1 else 0 := by
  rw [streamCount, card_filter]
  exact sum_sampleInBall (fun o => if Q o then 1 else 0) L

theorem count_some (L : ℕ) {c : Fin 256 → ℤ} (hc : c ∈ ball 49) :
    streamCount (8 + L) (fun s => sampleInBall s = some c) = hits L := by
  rw [streamCount_law L fun o => o = some c, if_neg (by simp), mul_zero, add_zero, sum_eq_single_of_mem c hc,
    if_pos rfl, mul_one]
  intro c' _ hne
  exact if_neg fun e => hne (Option.some.inj e)

theorem count_success (L : ℕ) :
    streamCount (8 + L) (fun s => sampleInBall s ≠ none) = hits L * #(ball 49) := by
  rw [streamCount_law L fun o => o ≠ none, if_neg (by simp), mul_zero, add_zero, card_eq_sum_ones]
  congr 1
  exact sum_congr rfl fun c _ => if_pos (Option.some_ne_none c)

theorem count_fail (L : ℕ) :
    streamCount (8 + L) (fun s => sampleInBall s = none) = 256 ^ 8 * failCount L (List.range' 207 49) := by
  rw [streamCount_law L fun o => o = none, if_pos rfl, mul_one, sum_eq_zero, mul_zero, zero_add]
  intro c _
  exact if_neg (Option.some_ne_none c)

/-! ## The moment bound -/

/-- For `c` uniform among ternary polynomials of weight `w`, each root `ζ` of `X^256 + 1` and `0 ≤ x < 1/w`:
`E exp(x |c(ζ)|²) ≤ 1/(1 - w x)`. -/
theorem moment_uniform {ζ : ℂ} (hζ : ζ ^ 256 = -1) {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1 / 49) :
    (∑ c ∈ ball 49, Real.exp (x * spec c ζ)) / #(ball 49) ≤ 1 / (1 - 49 * x) := by
  have := mgf_ball 49 (by norm_num) ζ hζ x hx0 (by push_cast; linarith)
  simpa using this

/-- The bound for the algorithm itself: given that a uniform stream of 8 + L bytes suffices, the output c of
SampleInBall has E exp(x|c(ζ)|²) ≤ 1/(1 - 49 x). -/
theorem moment_stream (L : ℕ) {ζ : ℂ} (hζ : ζ ^ 256 = -1) {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1 / 49) :
    ∑ f : Fin (8 + L) → Byte, (sampleInBall (List.ofFn f)).elim 0 (fun c => Real.exp (x * spec c ζ)) ≤
      streamCount (8 + L) (fun s => sampleInBall s ≠ none) * (1 / (1 - 49 * x)) := by
  have hpos : (0 : ℝ) < #(ball 49) := by exact_mod_cast (ball_nonempty (w := 49) (by norm_num)).card_pos
  have h1 : ∀ f : Fin (8 + L) → Byte,
      (sampleInBall (List.ofFn f)).elim 0 (fun c => Real.exp (x * spec c ζ)) =
        ∑ c ∈ ball 49, if sampleInBall (List.ofFn f) = some c then Real.exp (x * spec c ζ) else 0 := by
    intro f
    cases e : sampleInBall (List.ofFn f) with
    | none => simp
    | some c0 =>
      simp only [Option.elim_some, Option.some.injEq]
      rw [sum_ite_eq (ball 49) c0 fun c => Real.exp (x * spec c ζ), if_pos (sampleInBall_mem e)]
  have h2 : ∀ c ∈ ball 49,
      (∑ f : Fin (8 + L) → Byte,
        if sampleInBall (List.ofFn f) = some c then Real.exp (x * spec c ζ) else 0) =
        hits L * Real.exp (x * spec c ζ) := by
    intro c hc
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← count_some L hc, streamCount]
    congr!
  rw [sum_congr rfl fun f _ => h1 f, sum_comm, sum_congr rfl h2, ← mul_sum, count_success]
  have h3 := moment_uniform hζ hx0 hx
  rw [div_le_iff₀ hpos] at h3
  push_cast
  calc (hits L : ℝ) * ∑ c ∈ ball 49, Real.exp (x * spec c ζ)
      ≤ hits L * (1 / (1 - 49 * x) * #(ball 49)) := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    _ = hits L * #(ball 49) * (1 / (1 - 49 * x)) := by ring

end Common.Challenge
