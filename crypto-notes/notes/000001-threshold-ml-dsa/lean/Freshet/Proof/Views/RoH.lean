import Freshet.Proof.Views.NotarizeT
/-! # Two locks: calls of H on the merged table

A program that calls `H` alone runs on the merged table of both oracles as it runs on the table of `H` (`ro_h`), and a
program that calls no point of a set leaves the table there as it was (`ro_keeps`). -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}

/-- The merged table with its part for `H` replaced. -/
def withH (T : PTab St) (TH : HTab) : PTab St := fun | .h x => TH x | .g z => T (.g z)

/-- **Calls of `H` on the merged table.** -/
theorem ro_h {β : Type} (q : Prg β) (T : PTab St) :
    lawWith (ro Point.law) (q.via fun x => (call (Point.h x) : O St Out)) T =
      (lawWith (ro fun _ : Bytes => unif Out) q (fun x => T (.h x))).map fun r => (r.1, withH T r.2) := by
  have hT : T = withH T (fun x => T (.h x)) := by funext z; cases z <;> rfl
  induction q using Prog.induction_do generalizing T with
  | hp b => simp only [via_pure, lawWith_pure, PMF.pure_map]; rw [← hT]
  | hs γ l k ih =>
    simp only [via_bind, via_sample, lawWith_sample_seq, PMF.map_bind]
    exact congrArg l.bind (funext fun c => ih c T hT)
  | hc x k ih =>
    simp only [via_bind, via_call, lawWith_call_seq, PMF.map_bind]
    rcases h : T (.h x) with _ | o
    · have h' : (fun y => T (.h y)) x = none := h
      simp only [ro_none Point.law h, ro_none (fun _ : Bytes => unif Out) (z := x) (T := fun y => T (Point.h y)) h', PMF.bind_map]
      refine congrArg _ (funext fun o => ?_)
      simp only [Function.comp_apply]
      have e : (fun y => update T (.h x) (some o) (.h y)) = update (fun y => T (.h y)) x (some o) := by
        funext y; by_cases hy : y = x
        · subst hy; simp
        · simp [hy]
      rw [ih o (update T (.h x) (some o)) (by funext z; cases z <;> rfl), e]
      congr 1
      · funext r; congr 1; funext z; cases z with
        | h y => rfl
        | g w => simp [withH]
      · congr 1; funext y; by_cases hy : y = x
        · subst hy; simp
        · simp [hy]
    · have h' : (fun y => T (.h y)) x = some o := h
      simp only [ro_some Point.law h, ro_some (fun _ : Bytes => unif Out) (z := x) (T := fun y => T (Point.h y)) h', PMF.pure_bind]
      exact ih o T hT

/-- **A program that calls no point of `S` leaves the table there as it was.** -/
theorem ro_keeps (S : Set (Point St)) {β : Type} (p : O St β) (hp : p.Calls (fun z => decide (z ∈ S)) 0) (T : PTab St) :
    ∀ r ∈ (lawWith (ro Point.law) p T).support, ∀ z ∈ S, r.2 z = T z := by
  intro r hr
  obtain ⟨m, -, hm⟩ := lawWith_inv_calls (h := ro Point.law) (o := fun z => decide (z ∈ S)) (α := β)
    (Inv := fun m (T' : PTab St) => m = 0 ∧ ∀ z ∈ S, T' z = T z) (fun x T' m hx hT y hy => by
      obtain ⟨rfl, hT⟩ := hT
      have hxS : x ∉ S := by simpa using hx
      refine ⟨by simp [hxS], fun z hz => ?_⟩
      rw [(mem_ro Point.law hy).1]
      have : z ≠ x := fun e => hxS (e ▸ hz)
      rw [update_of_ne this]; exact hT z hz) (Prog.Calls.law hp) ⟨rfl, fun _ _ => rfl⟩ r hr
  exact hm
end Freshet.Views
