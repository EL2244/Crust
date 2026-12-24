import Gyre.Async.Witness.Control.SecondBase

namespace Gyre.Async

namespace Fallback

open Gyre.Async.Wit

def bothRuns : List (St → List Ac) :=
  upToOne ++ (kingPhases (fun _ => late) (.pre 0) 0).take 4 ++ fallAll ++ dealLate 2 ++ sendAll

def fromBoth (σ : St) (j : ℕ) : Z := 34 * (4 * seenHead σ 22 j - seenHead σ 12 j)

theorem sharedZeros_run : playK ctx (Faults.only .runsShareZeros) bothRuns State.init (fun σ =>
    noLuckIn ctx σ && (offTest ctx (isFrame 12 1 4) σ && readsTop ctx σ (fromBoth σ))) = true := by
  decide +kernel

theorem pointsTrue_needs_runsApart : ctx.Fails (Faults.only .runsShareZeros) (ctx.PointsTrue Faults.none) :=
  fails_of_run good preFree sharedZeros_run fun _ h => (off_fails preFree (Bool.and_eq_true_iff.1 h).1).1

theorem keyHidden_needs_runsApart : ctx.Fails (Faults.only .runsShareZeros) (ctx.KeyHidden Faults.none) :=
  fails_of_run good preFree sharedZeros_run fun _ h => (off_fails preFree (Bool.and_eq_true_iff.1 h).1).2

theorem openProducts_run : playK ctx (Faults.only .openProducts)
    (upToOne ++ [fun _ => each fun a => [ar a (.toKings late (.pre 0))]]) State.init (fun σ =>
    noLuckIn ctx σ && (offTest ctx (isFrame 10 1 4) σ && readsTop ctx σ (seenHead σ 10))) = true := by
  decide +kernel

theorem pointsTrue_needs_noOpen : ctx.Fails (Faults.only .openProducts) (ctx.PointsTrue Faults.none) :=
  fails_of_run good preFree openProducts_run fun _ h => (off_fails preFree (Bool.and_eq_true_iff.1 h).1).1

theorem keyHidden_needs_noOpen : ctx.Fails (Faults.only .openProducts) (ctx.KeyHidden Faults.none) :=
  fails_of_run good preFree openProducts_run fun _ h => (off_fails preFree (Bool.and_eq_true_iff.1 h).1).2

theorem showProducts_run : playK ctx (Faults.only .showProducts)
    (upToOne ++ [fun _ => each fun a => [ar a (.showPts late (.pre 0))]]) State.init (fun σ =>
    noLuckIn ctx σ && (offTest ctx (isFrame 16 1 4) σ && readsTop ctx σ (seenHead σ 16))) = true := by
  decide +kernel

theorem pointsTrue_needs_noShow : ctx.Fails (Faults.only .showProducts) (ctx.PointsTrue Faults.none) :=
  fails_of_run good preFree showProducts_run fun _ h => (off_fails preFree (Bool.and_eq_true_iff.1 h).1).1

theorem keyHidden_needs_noShow : ctx.Fails (Faults.only .showProducts) (ctx.KeyHidden Faults.none) :=
  fails_of_run good preFree showProducts_run fun _ h => (off_fails preFree (Bool.and_eq_true_iff.1 h).1).2

end Fallback

end Gyre.Async
