import Gyre.Async.Witness.Control.SecondBase

namespace Gyre.Async

namespace Fallback

open Gyre.Async.Wit

theorem noMasks_run : playK ctx (Faults.only .mulNoMasks) (upToTwo ++ sendAll) State.init (fun σ =>
    noLuckIn ctx σ && (offTest ctx (isFrame 12 1 4) σ && readsTop ctx σ (seenHead σ 13))) = true := by
  decide +kernel

theorem pointsTrue_needs_masks : ctx.Fails (Faults.only .mulNoMasks) (ctx.PointsTrue Faults.none) :=
  fails_of_run good preFree noMasks_run fun _ h => (off_fails preFree (Bool.and_eq_true_iff.1 h).1).1

theorem keyHidden_needs_masks : ctx.Fails (Faults.only .mulNoMasks) (ctx.KeyHidden Faults.none) :=
  fails_of_run good preFree noMasks_run fun _ h => (off_fails preFree (Bool.and_eq_true_iff.1 h).1).2

theorem sharedMasks_run : playK ctx (Faults.only .masksShared) (upToTwo ++ sendAll) State.init (fun σ =>
    noLuckIn ctx σ && (offTest ctx (isFrame 12 2 4) σ && readsTop ctx σ (seenHead σ 13))) = true := by
  decide +kernel

theorem pointsTrue_needs_ownMasks : ctx.Fails (Faults.only .masksShared) (ctx.PointsTrue Faults.none) :=
  fails_of_run good preFree sharedMasks_run fun _ h => (off_fails preFree (Bool.and_eq_true_iff.1 h).1).1

theorem keyHidden_needs_ownMasks : ctx.Fails (Faults.only .masksShared) (ctx.KeyHidden Faults.none) :=
  fails_of_run good preFree sharedMasks_run fun _ h => (off_fails preFree (Bool.and_eq_true_iff.1 h).1).2

theorem noSecond_run : playK ctx (Faults.only .mulDealsShort) (upToOne ++ fallAll ++ sendAll) State.init (fun σ =>
    noLuckIn ctx σ && (offTest ctx (isFrame 12 1 4) σ &&
      (readsTop ctx σ (seenHead σ 12) && readsTop ctx σ (seenHead σ 13)))) = true := by
  decide +kernel

theorem pointsTrue_needs_dealTwo : ctx.Fails (Faults.only .mulDealsShort) (ctx.PointsTrue Faults.none) :=
  fails_of_run good preFree noSecond_run fun _ h => (off_fails preFree (Bool.and_eq_true_iff.1 h).1).1

theorem keyHidden_needs_dealTwo : ctx.Fails (Faults.only .mulDealsShort) (ctx.KeyHidden Faults.none) :=
  fails_of_run good preFree noSecond_run fun _ h => (off_fails preFree (Bool.and_eq_true_iff.1 h).1).2

theorem twice_run : playK ctx (Faults.only .proveTwice) (upToTwo ++
    [fun _ => [ar 0 (.mulSend late (.pre 0) [1, 5, 9, 13]), ar 0 (.mulSend late (.pre 0) [2, 6, 10, 14])]])
    State.init (fun σ => noLuckIn ctx σ && (twiceTest 1 σ && (seen σ 13 1).isSome)) = true := by
  decide +kernel

theorem pointsTrue_needs_oneProof : ctx.Fails (Faults.only .proveTwice) (ctx.PointsTrue Faults.none) :=
  fails_of_run good preFree twice_run fun _ h => (twice_fails (Bool.and_eq_true_iff.1 h).1).1

theorem keyHidden_needs_oneProof : ctx.Fails (Faults.only .proveTwice) (ctx.KeyHidden Faults.none) :=
  fails_of_run good preFree twice_run fun _ h => (twice_fails (Bool.and_eq_true_iff.1 h).1).2

end Fallback

end Gyre.Async
