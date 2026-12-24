import Gyre.Async.Proof.Model.DealingWit
import Gyre.Async.Witness.Control.EndsBase

namespace Gyre.Async

namespace Wit

def hs2E (σ : St) : Sd := ⟨⟨0, .reshare, committee2, 6, 2, [some 0, some 1, some 2]⟩, (blankE σ).chain⟩

def alonePhases : List (St → List Ac) :=
  [fun σ => reading (.opn (hs2E σ)) ++ each fun a => [.loc a (.join (hs2E σ))]] ++
  dealing hs2E ++ giving hs2E 3 ++ deciding hs2E .fix (fun σ => .fix (hs2E σ) (acksOf σ (hs2E σ))) ++
  opening hs2E .coms ++ opening hs2E .rho ++ opening hs2E .pub ++ showing hs2E committee2

def teesB (σ : St) : Bool :=
  decide ((hsE σ).fromBlank = true ∧ (hs2E σ).fromBlank = true ∧ (hsE σ).origin = (hs2E σ).origin ∧ keygenS1 ≠ 0) &&
    σ.procs.any fun x => (x.openedAt (hsE σ) .pub).any fun xs => (x.openedAt (hs2E σ) .pub).any fun xs' =>
      decide (xs'.headD 0 - xs.headD 0 = keygenS1)

theorem alone_run : playK (ctxE false plan0) (Faults.only .rhoNotAlone) (keygenPhasesE ++ resharePhasesE ++ alonePhases)
    State.init (fun σ => noLuckIn (ctxE false plan0) σ && (teesB σ && twoKeysB σ)) = true := by
  rw [BoxD.playK_steps]; decide +kernel

theorem opened_of_openedAt {σ : St} {x : Proc ℕ Z} (hx : x ∈ σ.procs) {s : Sd} {st : Step} {xs : List Z}
    (h : x.openedAt s st = some xs) : σ.Had (.opened s st xs) := by
  obtain ⟨y, hy, e⟩ := List.exists_of_findSome?_eq_some h
  cases y
  case opened s' st' xs' =>
    simp only at e
    split_ifs at e with hc
    obtain ⟨rfl, rfl⟩ := hc
    cases e
    exact ⟨x, hx, hy⟩
  all_goals simp at e

theorem not_oneKey_tees {σ : St} (h : teesB σ = true) : ¬ (ctxE false plan0).OneKey σ := by
  simp only [teesB, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, Option.any_eq_true] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, x, hx, xs, e1, xs', e2, e3⟩ := h
  intro hO
  have e := (hO bitsOkE).1 _ _ .pub xs xs' h1 h2 h3 (.inr rfl) (opened_of_openedAt hx e1) (opened_of_openedAt hx e2)
  subst e
  exact h4 (by rw [← e3, sub_self])

theorem oneKey_needs_alone : (ctxE false plan0).Fails (Faults.only .rhoNotAlone) (ctxE false plan0).OneKey :=
  fails_of_run goodE preFreeE alone_run fun _ h => not_oneKey_tees (Bool.and_eq_true_iff.1 h).1

end Wit

end Gyre.Async
