import Gyre.Async.Witness.Control.SecondBase

namespace Gyre.Async

namespace Fallback

open Gyre.Async.Wit

def ctxOn (md : Mode) : Ctx Z Z ℕ := { ctx with circ := { circ with mode := fun _ _ _ => md } }

theorem goodOn {md : Mode} (h : md ≠ .mul) : (ctxOn md).Good :=
  { good with
    chkComplete := fun _ _ _ _ _ _ _ e => absurd e h
    mulComplete := fun _ _ _ _ _ _ _ e => absurd e h
    mulFresh := fun _ _ _ _ u _ hu _ => by cases u <;> exact absurd hu.1.2.1 h
    oneUse := fun s η V => by
      obtain ⟨role, h1, h2, h3⟩ := good.oneUse s η V
      refine ⟨role, h1, fun k hk hr => ?_, h3⟩
      have hf : s.f = 1 := (of_decide_eq_true hr).2.1
      have k2 := h2 k hk hr
      rw [if_pos (show ctx.circ.mode s η k = .mul by simp only [ctx, circ, hf, if_true])] at k2
      rw [if_neg (show ¬ (ctxOn md).circ.mode s η k = .mul from h)]
      obtain ⟨ρ, hρ, hx, -⟩ := k2.2 _ (List.mem_singleton.2 rfl)
      intro φ hφ
      obtain rfl := List.mem_singleton.1 hφ
      exact ⟨ρ, hρ, hx⟩ }

abbrev ctxS : Ctx Z Z ℕ := ctxOn .shw

abbrev ctxO : Ctx Z Z ℕ := ctxOn .opn

def showSplit (xs : List Z) (js : List ℕ) (m : ℕ) (ks : List ℕ) : List (St → List Ac) :=
  upToOne ++ [fun _ => each fun a => [ar a (.showPts late (.pre 0))],
    fun _ => [fromFour 0 (.shown (.pre 0) xs), ar 0 (.showDec late (.pre 0) js m), ar 1 (.showDec late (.pre 0) ks 1)]]

theorem shortShow_run : playK ctxS (Faults.only .decodeShort) (showSplit [7] [1, 4] 1 [1, 2]) State.init
    (fun σ => noLuckIn ctxS σ && twoValues σ late (.pre 0) 0 1) = true := by
  decide +kernel

theorem oneOutcome_needs_senders : ctxS.Fails (Faults.only .decodeShort) State.OneOutcome :=
  fails_of_run (goodOn (by decide)) preFree shortShow_run fun _ => not_oneOutcome

theorem degreeShow_run : playK ctxS (Faults.only .decodeAnyDegree) (showSplit [7] [4, 1, 2] 1 [1, 2, 3]) State.init
    (fun σ => noLuckIn ctxS σ && twoValues σ late (.pre 0) 0 1) = true := by
  decide +kernel

theorem oneOutcome_needs_degree : ctxS.Fails (Faults.only .decodeAnyDegree) State.OneOutcome :=
  fails_of_run (goodOn (by decide)) preFree degreeShow_run fun _ => not_oneOutcome

theorem repeatShow_run : playK ctxS (Faults.only .decodeRepeats) (showSplit [7] [1, 4, 4] 1 [1, 2, 3]) State.init
    (fun σ => noLuckIn ctxS σ && twoValues σ late (.pre 0) 0 1) = true := by
  decide +kernel

theorem oneOutcome_needs_positions : ctxS.Fails (Faults.only .decodeRepeats) State.OneOutcome :=
  fails_of_run (goodOn (by decide)) preFree repeatShow_run fun _ => not_oneOutcome

theorem lengthShow_run : playK ctxS (fun g => Faults.only .decodeAnyLength g || Faults.only .decodeOffPlan g)
    (showSplit [] [1, 2, 4] 0 [1, 2, 3]) State.init
    (fun σ => noLuckIn ctxS σ && twoValues σ late (.pre 0) 0 1) = true := by
  decide +kernel

theorem oneOutcome_needs_oneLength :
    ctxS.Fails (fun g => Faults.only .decodeAnyLength g || Faults.only .decodeOffPlan g) State.OneOutcome :=
  fails_of_run (goodOn (by decide)) preFree lengthShow_run fun _ => not_oneOutcome

def toKingsAll : List (St → List Ac) := upToOne ++ [fun _ => each fun a => [ar a (.toKings late (.pre 0))]]

theorem shortOpenKing_run : playK ctxO (Faults.only .decodeShort) (toKingsAll ++
    [fun _ => [fromFour 0 (.toKing (.pre 0) [7]), ar 0 (.king late (.pre 0) [1, 4] 1)]]) State.init
    (fun σ => noLuckIn ctxO σ && offTest ctxO (isFrame 11 1 2) σ) = true := by
  decide +kernel

theorem pointsTrue_needs_kingDecodes : ctxO.Fails (Faults.only .decodeShort) (ctxO.PointsTrue Faults.none) :=
  fails_of_run (goodOn (by decide)) preFree shortOpenKing_run fun _ h => (off_fails (c := ctxO) preFree h).1

end Fallback

end Gyre.Async
