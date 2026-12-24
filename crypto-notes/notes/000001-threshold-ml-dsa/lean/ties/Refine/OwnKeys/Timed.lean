import Refine.OwnKeys.Statement.Timed
import Refine.OwnKeys.Secrecy
import Seed.OwnKeys.Timed.Proof
/-! # The bound on secrecy until the certificate, on the code -/
noncomputable section
namespace Refine.OwnKeys.OnBytes.Timed
open Aeneas Aeneas.Std Rust Classical Finset own_key_timelock
open Seed.OwnKeys.Timed (Agree step_passed not_opened closed_eq)
variable {N : ℕ} (hN : N ≤ 128) (k : MlKem) (cx : Long)

theorem agree [Ext] (f : ℕ) (β : Bool) (H : Oracles N) (z : Secrets N) :
    Agree f (step f) Call.step (refused f) (answer hN cx β H z) (Seed.OwnKeys.Timed.Inv f) where
  passed c s h e := by
    cases c with
    | corrupt j => exact step_passed (Sd := Long) (.corrupt j : ModelCall N) s h e
    | fix tb t =>
      simp only [step, Call.step]
      rw [step_passed (Sd := Long) (.fix tb t : ModelCall N) s h e]
    | _ => rfl
  keeps c s h := by
    cases c with
    | corrupt j => exact Seed.OwnKeys.Timed.step_keeps (.corrupt j : ModelCall N) s h
    | fix tb t =>
      simp only [step]; split_ifs
      exacts [Seed.OwnKeys.Timed.step_keeps (.fix tb t : ModelCall N) s h, ⟨h, Subset.refl _⟩]
    | keys a => exact Seed.OwnKeys.Timed.step_keeps (.keys a : ModelCall N) s h
    | challenge l a b =>
      simp only [step, Call.step]; split_ifs
      exacts [Seed.OwnKeys.Timed.step_keeps (.challenge l a b : ModelCall N) s h, ⟨h, Subset.refl _⟩]
    | _ => exact ⟨h, Subset.refl _⟩
  few _ h := h.1
  kept c s a h e := by
    cases c with
    | corrupt j =>
      have hj : ¬ #(insert j s.opened) ≤ f := fun hj => by simp [refused, hj] at e
      obtain rfl : none = a := by simpa [refused, hj] using e
      exact ⟨if_neg hj, if_neg (not_opened h hj)⟩
    | fix tb t =>
      have ht : ¬ f < t := fun ht => by simp [refused, ht] at e
      refine ⟨?_, rfl⟩
      simp only [step]; split_ifs
      exacts [if_neg fun h => ht h.1, rfl]
    | _ => cases e

theorem guess_eq (h0 : 0 < N) (X : Oracles N → Secrets N → Ext) (u : ℕ) (𝒜 : Adversary N) (β : Bool) :
    guess hN cx X u 𝒜 β = OnBytes.guess hN cx X
      (Seed.OwnKeys.Timed.reduction (N - (N - 1) / 3) u Call.step (refused ((N - 1) / 3)) 𝒜) β := by
  unfold guess OnBytes.guess
  exact closed_eq (Ω := Oracles N × Secrets N) (step := step ((N - 1) / 3)) (inner := Call.step)
    (own := refused ((N - 1) / 3)) (answer := fun d => @answer N hN cx (X d.1 d.2) β d.1 d.2) u _
    (I := Seed.OwnKeys.Timed.Inv ((N - 1) / 3)) (by omega) ⟨Nat.zero_le _, by rintro _ ⟨⟩⟩
    (fun d => @agree N hN cx (X d.1 d.2) _ β d.1 d.2) 𝒜
theorem late_secrecy_code : HiddenUntil hN k cx := by
  intro h0 X hX u 𝒜 q hq
  dsimp only
  rw [guess_eq hN cx h0, guess_eq hN cx h0]
  exact secrecy_code hN k cx X hX _ q (Seed.OwnKeys.Timed.calls_reduction 𝒜 (by convert hq using 3 with c))
end Refine.OwnKeys.OnBytes.Timed
