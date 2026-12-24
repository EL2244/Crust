import Glaze.Game.Quantum.At228.Proof.Seeded.Top
import Glaze.Game.Quantum.Proof.Whole.SeedsLoop
/-! # The dealer's loop, for a chance that is bounded by a line at hidden points -/
namespace Glaze.Game.At228.Quantum.Whole.Unseed
export Glaze.Game.Quantum.Whole.Unseed (above above_update mean_pair pair_le run_above)
end Glaze.Game.At228.Quantum.Whole.Unseed
namespace Glaze.Game.At228.Seeding
export Glaze.Game.Seeding (Hidden Lacks Names Rest calls_dealing first handed_mix hit mean_dealing mean_mix near table)
end Glaze.Game.At228.Seeding
noncomputable section
namespace Glaze.Game.At228.Quantum.Whole.Unseed
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Classical Function Seeding
open Finset hiding image
open scoped ENNReal

variable {Γ : Setting} {oneKey : Bool} {C : Finset (Party Γ.ρ)} {Ω : Type}
/-- A chance of winning after the set-up that reads the seeds of C alone. If each point has another entry in a drawn table than in a fixed one with
chance at most ε, the mean over the drawn tables lies under a line in the value at the fixed table. -/
structure Dim (C : Finset (Party Γ.ρ)) (ε a c : ℝ≥0∞) (F : Begin Γ → (Party Γ.ρ → SeedList Γ.ρ) → Tab (Ora₄.Ans (ρ := Γ.ρ)) → ℝ≥0∞) : Prop where
  one : ∀ x s T, F x s T ≤ 1
  near : ∀ x s {Ω : Type} (μ : PMF Ω) (T : Ω → Tab Ora₄.Ans) T', (∀ z, mean μ (fun t => ind (T t z ≠ T' z)) ≤ ε) →
    mean μ (fun t => F x s (T t)) ≤ a * F x s T' + c
  sees : ∀ x s s', (∀ i ∈ C, s i = s' i) → F x s = F x s'
variable {F : Begin Γ → (Party Γ.ρ → SeedList Γ.ρ) → Tab (Ora₄.Ans (ρ := Γ.ρ)) → ℝ≥0∞} {k j : ℕ} {a c : ℝ≥0∞}
  (h : Dim C (k * (2 ^ 256)⁻¹) a c F) {μ : PMF Ω} {T : Ω → Tab (Ora₄.Ans (ρ := Γ.ρ))}
include h
theorem ending_le (r T) : ending F oneKey r T ≤ 1 := mean_le_one _ fun _ => h.one ..
theorem looping_le (D T) : looping F oneKey D T ≤ 1 := mean_le_one _ fun _ => ending_le h ..
theorem passed (l : Lacks C) (le : j + 1 ≤ k) (few : ∀ z, mean μ (fun t => ind (T t z ≠ none)) ≤ j * (2 ^ 256)⁻¹)
    (free : ∀ t rho, T t (.matrix rho) = none) (d : Deal Γ.ρ) : mean (Common.unif (Rest Γ.ρ)) (fun r => mean (Common.unif (Names Γ.ρ)) fun b =>
      mean μ fun t => ending F oneKey (some (d, b.2.1, b.2.2.1, r)) (above (table oneKey d r b) (T t))) ≤ a * made F oneKey C d + c := by
  rw [made, ← mean_mul, ← mean_add_const]
  refine mean_mono _ fun r _ => ?_
  have e (b : Names Γ.ρ) (t) : ending F oneKey (some (d, b.2.1, b.2.2.1, r)) (above (table oneKey d r b) (T t)) = mean (Common.unif Mat) fun A =>
      F (begin d (r.1, A) r.2) (handed oneKey b.2.1) (above (update (table oneKey d r b) (.matrix r.1) (some A)) (T t)) := by
    rw [ending, ro_none _ (by exact free t _), mean_map]; simp only [above_update]; rfl
  simp only [e, mean_comm μ]
  rw [mean_comm, ← mean_mul, ← mean_add_const]
  refine mean_mono _ fun A _ => ?_
  rw [mean_mix C, ← mean_mul, ← mean_add_const]
  refine mean_mono _ fun b _ => ?_
  simp only [h.sees _ _ _ fun i m => handed_mix m b _]
  refine (mean_pair _ μ fun y => F _ _ (above (update (table oneKey d r (Seeding.mix C b y.1)) (.matrix r.1) (some A)) (T y.2))).symm.trans_le
    (h.near _ _ _ _ _ fun z => (pair_le (fun b' t u => ?_) (near (oneKey := oneKey) (d := d) (r := r) l A
      (held := fun i => if i ∈ C then d.heldBy i else ⟨0, 0⟩) (fun i m => if_pos m) b z) (few z)).trans ?_)
  · by_contra! n
    exact u (by rw [above, n.2, Option.or_none, n.1])
  · rw [add_comm, ← add_one_mul]; gcongr; exact_mod_cast le
/-- The loop, from a drawn table that j earlier deals have left. -/
theorem loop_le (l : Lacks C) (l' : Lacks (∅ : Finset (Party Γ.ρ))) (D : ℕ) : ∀ {j : ℕ} {Ω : Type} {μ : PMF Ω} {T : Ω → Tab Ora₄.Ans}, j + D ≤ k →
    (∀ z, mean μ (fun t => ind (T t z ≠ none)) ≤ j * (2 ^ 256)⁻¹) → (∀ t rho, T t (.matrix rho) = none) →
    mean μ (fun t => looping F oneKey D (T t)) ≤ a * mean (given (deal Γ.ρ) Γ.Δ.pass) (made F oneKey C) + c +
      (D * (2 ^ (Γ.ρ.N + 2) : ℕ) * (k * (2 ^ 256)⁻¹) + (deal Γ.ρ).toOuterMeasure {d | ¬ Γ.Δ.pass d} ^ D) := by
  induction D with
  | zero => exact fun _ _ _ => (mean_le_one _ fun _ => looping_le h ..).trans (by rw [pow_zero, ← add_assoc]; exact le_add_self)
  | succ D ih =>
    intro j Ω μ T le few free
    set G := mean (given (deal Γ.ρ) Γ.Δ.pass) (made F oneKey C) with hG
    set p := (deal Γ.ρ).toOuterMeasure {d | Γ.Δ.pass d} with hp
    set p' := (deal Γ.ρ).toOuterMeasure {d | ¬ Γ.Δ.pass d} with hp'
    set e : ℝ≥0∞ := (2 ^ (Γ.ρ.N + 2) : ℕ) * (k * (2 ^ 256)⁻¹) with he
    have sum : p + p' = 1 := by rw [hp, hp', ← mean_ind, ← mean_ind, mean_ind_add_not]
    let φ (r : (Deal Γ.ρ × Expanded Γ.ρ) × Tab (Ora₄.Ans (ρ := Γ.ρ))) := if Γ.Δ.pass r.1.1 then ending F oneKey (some r.1) r.2 else looping F oneKey D r.2
    have first (S) : looping F oneKey (D + 1) S = mean (lawWith (ro Ora₄.law) (dealing Γ.ρ oneKey) (above (fun _ => none) S)) φ := by
      rw [looping, firstSome_succ, mean_lawWith_seq, mean_lawWith_map]
      refine congrArg _ (funext fun r => ?_)
      simp only [φ]; split
      · simp only [Option.elim_some, mean_lawWith_pure]
      · rfl
    have step : mean μ (fun t => looping F oneKey (D + 1) (T t)) ≤ mean (deal Γ.ρ) (fun d =>
        a * (if Γ.Δ.pass d then made F oneKey C d else 0) + ind (¬ Γ.Δ.pass d) * (a * G + p' ^ D) + (c + D * e)) + e := by
      simp only [first]
      refine (run_above calls_dealing.law μ few (fun r => ?_) _).trans (add_le_add ?_ (by rw [he]; gcongr; omega))
      · simp only [φ]; split
        exacts [ending_le h .., looping_le h ..]
      rw [mean_dealing]
      refine mean_mono _ fun d _ => ?_
      by_cases u : Γ.Δ.pass d
      · simp only [φ, if_pos u]
        exact (passed h l (by omega) few free d).trans (add_le_add le_self_add le_self_add)
      · simp only [φ, if_neg u, ind_pos u, one_mul, mul_zero, zero_add]
        refine mean_le _ fun r _ => ?_
        refine ((mean_pair _ μ fun y => looping F oneKey D (above (table oneKey d r y.1) (T y.2))).symm.trans_le
          (ih (j := j + 1) (by omega) (fun z => (pair_le (x := (2 ^ 256)⁻¹) (E₁ := fun b => table oneKey d r b z ≠ none) (fun b t u => ?_) ?_ (few z)).trans_eq ?_)
            fun t rho => free ..)).trans_eq ?_
        · by_contra! n
          exact u (by rw [above, n.1, n.2]; rfl)
        · rw [mean_mix ∅]
          exact mean_le _ fun b _ => hit l' b (by cases z <;> simp [Hidden])
        · rw [add_comm, Nat.cast_succ, add_one_mul]
        · rw [mul_assoc]; ring
    refine step.trans ?_
    rw [mean_add_const, mean_add, mean_mul, ← mul_mean_given, mean_mul_const, mean_ind, ← hG, ← hp, ← hp', mul_assoc (_ : ℝ≥0∞) _ (_ * _), ← he]
    refine le_of_eq ?_
    calc a * (p * G) + p' * (a * G + p' ^ D) + (c + D * e) + e = (p + p') * (a * G) + c + ((D + 1) * e + p' ^ (D + 1)) := by ring
      _ = _ := by rw [sum, one_mul, Nat.cast_succ]

end Glaze.Game.At228.Quantum.Whole.Unseed
