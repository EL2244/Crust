import Gyre.Async.Witness.Control.EndsBase

namespace Gyre.Async

namespace Wit

def hs7E (σ : St) : Sd := reshareE (blankE σ) committee7

def sevenPhases : List (St → List Ac) :=
  [fun σ => (each fun a => [.approve a (.committee committee7), .approve a (.task .reshare 6 (some (blankE σ)) committee2 committee7)]) ++
      [.start 4 0, .approve 3 (.committee committee2), .approve 3 (.committee committee7),
        .approve 3 (.task .reshare 6 (some (blankE σ)) committee2 committee7), .read 3 0 (.opn (hs7E σ))] ++
      reading (.opn (hs7E σ)) ++ each fun a => [.loc a (.join (hs7E σ))]] ++
  dealing hs7E ++ giving hs7E 7 ++
  [fun σ => [.loc 3 (.out (.decode (hs7E σ) [1, 2, 3])), .loc 3 (.out (.ack (hs7E σ)))]] ++
  deciding hs7E .fix (fun σ => .fix (hs7E σ) (acksOf σ (hs7E σ) ++ [(5, 0, [(0, 0)]), (6, 0, [(0, 0)]), (7, 0, [(0, 0)])])) ++
  opening hs7E .coms ++ opening hs7E .rho ++ opening hs7E .pub ++ showing hs7E committee2

def out7E (σ : St) : Out ℕ Z := (madeOut σ (hs7E σ)).getD ⟨hs7E σ, ⟨committee7, none, [], []⟩⟩

def fromSevenE (σ : St) : Sd := ⟨⟨0, .reshare, committee2, 10, 1, [some 0, some 1, some 2, some 3, some 20, some 21, some 22]⟩,
  (out7E σ).chain⟩

def targetPhases : List (St → List Ac) :=
  [fun σ => [.approve 0 (.task .reshare 10 (some (out7E σ)) committee7 committee2), .read 0 0 (.opn (fromSevenE σ)),
    .loc 0 (.join (fromSevenE σ)), .inject 0 3 (.give (fromSevenE σ) 1 [(0, 0)]),
    .inject 0 5 (.give (fromSevenE σ) 1 [(0, 0)]), .inject 0 6 (.give (fromSevenE σ) 1 [(0, 0)]),
    .loc 0 (.out (.decode (fromSevenE σ) [5, 6, 7])), .loc 0 (.out (.ack (fromSevenE σ)))]]

theorem target_run : playK (ctxE false plan0) (Faults.only .decodeTargetF) (keygenPhasesE ++ sevenPhases ++ targetPhases)
    State.init (fun σ => noLuckIn (ctxE false plan0) σ && ackedB (ctxE false plan0) σ (fromSevenE σ) 1) = true := by
  decide +kernel

theorem sharesCounted_needs_sessionF : (ctxE false plan0).Fails (Faults.only .decodeTargetF)
    ((ctxE false plan0).SharesCounted Faults.none) :=
  fails_of_run goodE preFreeE target_run fun _ h => not_sharesCounted_ack h

end Wit

end Gyre.Async
