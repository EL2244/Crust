import Ml87.Nilas.Proof.UHandsOpen
import Ml87.Nilas.Proof.UHandsAnswer
import Ml87.Nilas.Proof.UHandsFinish
-- A copy of `Nilas.Proof.UHandsOnStep` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Step D: the moves of run `u` -/
noncomputable section
namespace Nilas.U.Hands
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {W : Widths} {γ : (z : All P I) → All.Ans P I z} {n u : ℕ}

theorem plain_pure {x : Move P I} {d : Desk P I U} {rp : x.Reply} (h : boxHost P I U x d.s = pure (rp, d.s)) (J) :
    plain P I J x d = pure (rp, d.after d.s d.b) := by
  rw [plain, h]; rfl
section
variable {d : Desk P I U} (h : d.s.2.runs u = none) (J : Set (Handle P U)) (pick start : ℕ)
include h
theorem not_inGroup : ¬ d.InGroup u := fun ⟨_, e, _⟩ => by rw [h] at e; cases e
theorem open_unmade (S ds salt sum terms) :
    host P I J pick start (.open u S ds salt sum terms) d = pure (.error .state, d.after d.s d.b) := by
  simp only [host, h]
  exact plain_pure (by simp only [boxHost, h]) J
theorem reveal_unmade (k salt ds sum ctx M) :
    host P I J pick start (.reveal u k salt ds sum ctx M) d = pure (.error .state, d.after d.s d.b) := by
  simp only [host, h]
  exact plain_pure (by simp only [boxHost, h]) J
theorem finish_unmade (ops) : host P I J pick start (.finish u ops) d = pure (.error .state, d.after d.s d.b) := by
  simp only [host]
  rw [plain_pure (x := .finish u ops) (rp := Except.error .state) (by
    simp only [boxHost]
    rw [Steps.plain, Plan.step, Nilas.host, onRun_off fun r e => by rw [h] at e; cases e]; rfl) J]
  rw [map_pure, raise_not fun c => not_inGroup h c.2.1]
theorem answer_unmade (k ops) : host P I J pick start (.answer u k ops) d = pure (.error .state, d.after d.s d.b) := by
  simp only [host]
  rw [plain_pure (x := .answer u k ops) (rp := Except.error .state) (by
    simp only [boxHost]
    rw [Steps.plain, Plan.step, Nilas.host, onRun_off fun r e => by rw [h] at e; cases e]; rfl) J]
  exact if_neg fun c => not_inGroup h c.2.1
end
/-- A move on run `u` before run `u` is made. -/
theorem follows_refused {x : Move P I} {eL eR : Desk P I U × Signers P} (R : Same n u γ eL.1 eR.1 eL.2 eR.2) {rp : x.Reply}
    (h : ∀ d : Desk P I U, d.s.2.runs u = none → ∀ J pick start, host P I J pick start x d = pure (rp, d.after d.s d.b))
    (hL : eL.1.s.2.runs u = none) :
    Follows n u γ (fixed γ (stepAt P I U W (ofRun P U u) u (u + 1) (u + 1) x eL)) (fixed γ (stepAtL P I U W ∅ u u (u + 1) x eR)) := by
  have hR : eR.1.s.2.runs u = none := by have := R.runU; rw [hL] at this; exact Option.map_eq_none_iff.1 this
  rw [stepAt_eq, stepAtL_eq, h _ hL, h _ hR, runAt_pure, runAt_pure, PMF.pure_map, PMF.pure_map]
  exact follows_unmade R rp
/-- **The moves of run `u`** keep the relation, lose the left game or win the right one. -/
theorem onStep : OnStep P I U := by
  intro W n u γ x eL eR R hx
  cases x with
  | point x => exact (hx trivial).elim
  | other p ctx M => exact (hx trivial).elim
  | offer p L i => exact onStep_offer n u p L i eL eR R (not_not.1 hx)
  | corrupt p => exact onStep_corrupt n u p eL eR R hx
  | commit ℓ => obtain rfl : ℓ = u := not_not.1 hx; exact onStep_commit n ℓ eL eR R
  | «open» ℓ S ds salt sum terms =>
    obtain rfl : ℓ = u := not_not.1 hx
    cases hL : eL.1.s.2.runs ℓ with
    | none => exact follows_refused R (fun _ h J p s => open_unmade h J p s ..) hL
    | some r => exact onStep_open n ℓ S ds salt sum terms eL eR R hL
  | finish ℓ ops =>
    obtain rfl : ℓ = u := not_not.1 hx
    cases hL : eL.1.s.2.runs ℓ with
    | none => exact follows_refused R (fun _ h J p s => finish_unmade h J p s ..) hL
    | some r => exact onStep_finish n ℓ ops eL eR R hL
  | reveal ℓ k salt ds sum ctx M =>
    obtain rfl : ℓ = u := not_not.1 hx
    cases hL : eL.1.s.2.runs ℓ with
    | none => exact follows_refused R (fun _ h J p s => reveal_unmade h J p s ..) hL
    | some r => exact onStep_reveal n ℓ k salt ds sum ctx M eL eR R hL
  | answer ℓ k ops =>
    obtain rfl : ℓ = u := not_not.1 hx
    cases hL : eL.1.s.2.runs ℓ with
    | none => exact follows_refused R (fun _ h J p s => answer_unmade h J p s ..) hL
    | some r => exact onStep_answer n ℓ k ops eL eR R hL
end Nilas.U.Hands
