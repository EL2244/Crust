import ExactSeeds.Proof.WideLaws
import ExactSeeds.Proof.WideMix
/-! # The distance is under the bound for each matrix

An event is split into its views that show few places and the others. The others are seldom in the middle run, and so also
in the real run, since the two runs give nearly the same mass to the views that show few places. -/
noncomputable section
namespace ExactSeeds.Proof.Wide
open Classical Finset Common
open scoped BigOperators
attribute [local irreducible] finer shownW shownY

theorem realMean_mono (A : Mat) (D : Sets) {S T : Finer → ℝ} (h : ∀ v, S v ≤ T v) : realMean A D S ≤ realMean A D T :=
  expect_le_expect fun _ _ => expect_le_expect fun _ _ => h _
theorem realMean_add (A : Mat) (D : Sets) (S T : Finer → ℝ) :
    realMean A D (fun v => S v + T v) = realMean A D S + realMean A D T := by
  simp only [realMean, expect_add_distrib]
theorem realMean_const (A : Mat) (D : Sets) (c : ℝ) : realMean A D (fun _ => c) = c := by
  simp only [realMean, Fintype.expect_const]

/-- The middle run gives an event at most the bound more than the real run. -/
theorem event_le (h : Gap) (A : Mat) {D : Sets} (hD : Small D) (p : Finer → Prop) [DecidablePred p] :
    midMean D (fun v => if p v then 1 else 0) ≤ realMean A D (fun v => if p v then 1 else 0) + bound A := by
  have g := h A D hD (fun v => if p v ∧ Kept v then 1 else 0) (fun v => by split_ifs <;> simp)
    fun v hv => by_contra fun n => hv (if_neg fun e => n e.2)
  have a : midMean D (fun v => if p v then 1 else 0) ≤
      midMean D (fun v => if p v ∧ Kept v then 1 else 0) + midMean D (fun v => if Kept v then 0 else 1) := by
    rw [← midMean_add]
    refine midMean_mono D fun v => ?_
    by_cases h1 : p v <;> by_cases h2 : Kept v <;> simp [h1, h2]
  have b : realMean A D (fun v => if p v ∧ Kept v then 1 else 0) ≤ realMean A D (fun v => if p v then 1 else 0) := by
    refine realMean_mono A D fun v => ?_
    by_cases h1 : p v <;> by_cases h2 : Kept v <;> simp [h1, h2]
  have t := tail D hD
  have := neg_abs_le (realMean A D (fun v => if p v ∧ Kept v then 1 else 0) -
    midMean D (fun v => if p v ∧ Kept v then 1 else 0))
  unfold bound
  linarith

theorem mid_compl (D : Sets) (p : Finer → Prop) [DecidablePred p] :
    midMean D (fun v => if p v then 1 else 0) + midMean D (fun v => if ¬ p v then 1 else 0) = 1 := by
  rw [← midMean_add]
  exact (congrArg _ (funext fun v => by by_cases h : p v <;> simp [h])).trans (midMean_const D 1)
theorem real_compl (A : Mat) (D : Sets) (p : Finer → Prop) [DecidablePred p] :
    realMean A D (fun v => if p v then 1 else 0) + realMean A D (fun v => if ¬ p v then 1 else 0) = 1 := by
  rw [← realMean_add]
  exact (congrArg _ (funext fun v => by by_cases h : p v <;> simp [h])).trans (realMean_const A D 1)

theorem abs_event_le (h : Gap) (A : Mat) {D : Sets} (hD : Small D) (p : Finer → Prop) [DecidablePred p] :
    |realMean A D (fun v => if p v then 1 else 0) - midMean D (fun v => if p v then 1 else 0)| ≤ bound A := by
  have a := event_le h A hD p
  have b := event_le h A hD fun v => ¬ p v
  have c := mid_compl D p
  have d := real_compl A D p
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- In the real run a view seldom shows many places. -/
theorem real_tail (h : Gap) (A : Mat) {D : Sets} (hD : Small D) :
    realMean A D (fun v => if ¬ Kept v then 1 else 0) ≤ bound A := by
  have g := h A D hD (fun v => if Kept v then 1 else 0) (fun v => by split_ifs <;> simp)
    fun v hv => by_contra fun n => hv (if_neg n)
  have t : midMean D (fun v => if ¬ Kept v then 1 else 0) ≤ 1 / 2 ^ 221 := by
    simpa only [ite_not] using tail D hD
  have c := mid_compl D Kept
  have d := real_compl A D Kept
  have := neg_abs_le (realMean A D (fun v => if Kept v then 1 else 0) - midMean D (fun v => if Kept v then 1 else 0))
  unfold bound
  linarith

instance nonempty_sets (B : ℕ) : Nonempty {D : Tops → Vec 6 (Finset ℤ) // ∀ a k, #(D a k) ≤ B} :=
  ⟨⟨fun _ _ => ∅, fun _ _ => Nat.zero_le B⟩⟩

theorem near_of (h : Gap) : Near := by
  intro B hB A
  refine ciSup_le ?_
  rintro ⟨D, hD⟩
  have small : Small D := fun a k => (hD a k).trans hB
  refine max_le (ciSup_le fun E => ?_) ?_
  · rw [(laws A D E).1, (laws A D E).2]
    exact abs_event_le h A small (· ∈ E)
  · rw [(laws A D _).1]
    refine (realMean_mono A D fun v => ?_).trans (real_tail h A small)
    by_cases h2 : Kept v
    · rw [if_neg (not_not.2 h2), if_neg fun h1 => ?_]
      refine absurd h2.2 (not_le.2 ?_)
      unfold shownW
      exact h1
    · rw [if_pos h2]
      split_ifs <;> norm_num
end ExactSeeds.Proof.Wide
