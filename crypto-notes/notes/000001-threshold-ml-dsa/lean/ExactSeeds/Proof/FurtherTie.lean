import ExactSeeds.Proof.FurtherTieStep
import ExactSeeds.Proof.DetachRun
/-! # The tie between the game and the steps on true values -/
noncomputable section
namespace ExactSeeds.Proof.NoLie
open Classical Online Further Detach
open Common hiding law
open LowerBounds.Exact (law Plain fixedHash law_bind law_pure law_map law_sample cAt)
open scoped ENNReal
variable (H : Bytes → Out) (S : Setting) (a : Rho × Mat) (s : Pair) (msg : Bytes)

theorem mean_played {α : Type} (P : Asker α) (φ : α → ℝ≥0∞) : mean (played H S a s P) φ =
    mean (lawWith (step S (real (fixedHash H) S a s)) P ⟨[], []⟩) fun r => φ r.1 := by
  rw [played, law_map, mean_map, law_serve]; rfl
theorem hands_iff (y : Vec 5 ℤ) :
    Hands H S s (muOf H a s msg) (viewOf a.2 y) ↔ S.carry ∧ (result H S a s msg y).2 = true := by
  have e (w : Vec 6 Fq) : (fun i => (lowView w i).1) = tops w := rfl
  simp only [result_free, Hands, viewOf, leakOf_lowView, LowClear, taken, cAt, LowerBounds.Exact.ctAt, e]

variable {S s} {nm : Vec 6 ℤ} (k2 : size s.2 ≤ 4) (hn : ∀ k, 0 ≤ nm k ∧ nm k ≤ S.f * 1023)
include hn in
/-- One attempt in the true game. -/
theorem mean_real {st : State Truth} {old : Option ℕ} {o : Option Truth} (hc : Carries S st old o)
    (φ : (Option Sig × Bool) × State Truth → ℝ≥0∞) :
    mean (lawWith (step S (real (fixedHash H) S a s)) (attemptOn nm st.attempts.length old msg) st) φ =
      mean ((o.map fun h => keptOf h.y).elim (nonce 3) .pure) fun k => mean (nonce 2) fun f =>
        φ (result H S a s msg (join k f), after H S a s msg st old (join k f)) := by
  have := mean_attemptOn H a s msg (real (fixedHash H) S a s).make hn hc φ
  rw [← real_eq, law_real_make, made, mean_bind] at this
  simp only [mean_map] at this
  rw [this]; cases o <;> rfl

include k2 hn in
/-- A run on one message, from any state. -/
theorem mean_signOn (φ : Option Sig → ℝ≥0∞) (n : ℕ) {st : State Truth} {old : Option ℕ} {o : Option Truth}
    (hc : Carries S st old o) :
    (mean (lawWith (step S (real (fixedHash H) S a s)) (signOn S nm msg n st.attempts.length old) st) fun r => φ r.1) =
      runMean H S a.2 s (muOf H a s msg) nm φ n (o.map fun h => keptOf h.y) := by
  induction n generalizing st old o with
  | zero => exact (mean_lawWith_pure _ _ _ _).trans ((congrArg (mean · φ) (law_pure _)).trans (mean_pure _ _)).symm
  | succ n ih =>
    rw [signOn, mean_lawWith_seq, mean_real H a msg hn hc, runMean_succ]
    refine congrArg _ (funext fun k => congrArg _ (funext fun f => ?_))
    generalize join k f = y
    simp only [onDraw, honest_result H a s msg k2 y (gate_range hn _), law_pure, mean_pure, mean_const, hands_iff]
    rcases e : (result H S a s msg y).1 with _ | σ
    · rw [Option.elim_none, Option.elim_none, ← after_length H a s msg st old y]
      split_ifs with c
      · obtain ⟨g, m, x⟩ := after_last H a s msg st old c.2
        exact ih (o := some (taken H a s msg y)) ⟨c.1, g, m, x⟩
      · exact ih (o := none) trivial
    · exact mean_lawWith_pure _ _ _ _
end ExactSeeds.Proof.NoLie

namespace ExactSeeds.Proof
open Online Further Detach NoLie
open Common hiding law
open LowerBounds.Exact (law fixedHash law_bind law_pure law_sample prog_pure_bind)
/-- **The tie.** -/
theorem tie : Tie := by
  intro H S a s msg nm n k2 hn
  dsimp only
  rw [digest_fixed, prog_pure_bind, prog_pure_bind]
  refine ⟨ext_mean fun φ => ?_, ext_mean fun φ => ?_⟩
  · rw [mean_played, mean_lawWith_map]
    refine (mean_real H a msg hn (st := ⟨[], []⟩) (old := none) (o := none) trivial _).trans ?_
    simp only [single, law_bind, law_sample, mean_bind, honest_result H a s msg k2 _ (gate_range hn _), law_pure, mean_pure,
      mean_const]
    exact (mean_nonce_join fun y => φ (result H S a s msg y).1).symm
  · exact (mean_played H S a s _ φ).trans (mean_signOn H a msg k2 hn φ n (st := ⟨[], []⟩) (old := none) (o := none) trivial)
end ExactSeeds.Proof
