import Gyre.Async.Witness.Control.EndsBase

namespace Gyre.Async

namespace Wit

def hs1E (σ : St) : Sd := reshareE (blankE σ) committee1

def degreePhases : List (St → List Ac) :=
  [fun σ => (each fun a => [.approve a (.committee committee1), .approve a (.task .reshare 6 (some (blankE σ)) committee2 committee1)]) ++
      reading (.opn (hs1E σ)) ++ each fun a => [.loc a (.join (hs1E σ))]] ++
  dealing hs1E ++ giving hs1E 4 ++
  deciding hs1E .fix (fun σ => .fix (hs1E σ) ((acksOf σ (hs1E σ)).take 2 ++ [(4, 0, [(0, 0)])])) ++
  opening hs1E .coms

def giveFrom (σ : St) (s : Sd) (j pid : ℕ) : Z :=
  (σ.net.findSome? fun y => match y.x.2 with
    | .give s' j' v => if s' = s ∧ j' = j ∧ y.pid = pid then some (v.headD (0, 0)).1 else none
    | _ => none).getD 0

def degreeLeak (σ : St) : Bool :=
  (σ.procs[0]?).any fun x => (x.openedAt (hs1E σ) .coms).any fun cs =>
    decide (4 * cs.getD 8 0 - 3 * (2 * giveFrom σ (hs1E σ) 4 0 - giveFrom σ (hs1E σ) 4 1) = keygenS1)

def degreeTest (σ : St) : Bool :=
  badGiveB (ctxE false plan0) σ (hs1E σ) && originB σ (hs1E σ) && degreeLeak σ

theorem degree_run : playK (ctxE false plan0) (Faults.only .shareDegreeF) (keygenPhasesE ++ degreePhases) State.init
    (fun σ => noLuckIn (ctxE false plan0) σ && degreeTest σ) = true := by
  decide +kernel

theorem keyHidden_needs_degree : (ctxE false plan0).Fails (Faults.only .shareDegreeF) (fun σ =>
    (ctxE false plan0).KeyHidden Faults.none σ) := by
  refine fails_of_run goodE preFreeE degree_run fun σ h => ?_
  simp only [degreeTest, Bool.and_eq_true] at h
  exact not_keyHidden_of (.inl (offForm_of_badGive (fun η => by
    cases hk : (hs1E σ).hd.kind <;> simp [ctxE, circE, hk]) h.1.1)) h.1.2

end Wit

end Gyre.Async
