import Gyre.Async.Proof.Model.BasicClaims
import Gyre.Async.Proof.Model.DealingClaims
import Gyre.Async.Proof.Model.OpeningPlan
import Gyre.Async.Proof.Model.OpeningTurns
import Gyre.Async.Proof.Model.OutputSeeds
import Gyre.Async.Proof.Model.OutputShown
import Gyre.Async.Proof.Model.Secret

namespace Gyre.Async.Top

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P] (c : Ctx K A P)

theorem oneProcess : c.Always State.OneProcess := c.always_oneProcess
theorem oneEcho : c.Always State.OneEcho := c.always_oneEcho
theorem ownApproval : c.Always State.OwnApproval := c.always_ownApproval
theorem oneDecision : c.Always State.OneDecision := c.always_oneDecision
theorem oneDealing : c.Always State.OneDealing := c.always_oneDealing
theorem afterHold : c.Always State.AfterHold := c.always_afterHold
theorem echoedFirst : c.Always c.EchoedFirst := c.always_echoedFirst
theorem usedCounted : c.Always (c.UsedCounted Faults.none) := c.always_usedCounted
theorem heldCounts : c.Always (Ctx.HeldCounts Faults.none) := c.always_heldCounts
theorem fixCounted : c.Always Ctx.FixCounted := c.always_fixCounted
theorem joinedOk : c.Always c.JoinedOk := c.always_joinedOk
theorem oneDigest : c.Always State.OneDigest := c.always_oneDigest (oneProcess c) (joinedOk c)
theorem oneProof : c.Always State.OneProof := c.always_oneProof (oneProcess c) (joinedOk c)
theorem countedGood : c.Always (c.CountedGood Faults.none) := c.always_countedGood
theorem keysBound : c.Always c.KeysBound := c.always_keysBound
theorem pointsOnHeld : c.Always (c.PointsOnHeld Faults.none) := c.always_pointsOnHeld
theorem neverFails : c.Always c.NeverFails := c.always_neverFails (oneDecision c)
theorem neverNamed : c.Always (c.NeverNamed Faults.none) := c.always_neverNamed
theorem dealingsHidden : c.Always (c.DealingsHidden Faults.none) := c.always_dealingsHidden (oneDecision c)
theorem planUse : c.Always (c.PlanUse Faults.none) :=
  c.always_planUse (oneProcess c) (oneDecision c) (afterHold c) (usedCounted c) (joinedOk c)
theorem heldShown : c.Always c.HeldShown := c.always_heldShown (joinedOk c)
theorem acksEncrypted : c.Always c.AcksEncrypted := c.always_acksEncrypted

theorem oneFamily : c.AlwaysNoLuck (c.OneFamily Faults.none) := c.noLuck_oneFamily (oneDecision c)
theorem openingRows : Opening.Rows c :=
  ⟨oneProcess c, oneDecision c, oneProof c, joinedOk c, oneFamily c, keysBound c, pointsOnHeld c⟩
theorem usedPrescribed : c.AlwaysNoLuck (c.UsedPrescribed Faults.none) := Ctx.noLuck_usedPrescribed (openingRows c)
theorem givesTrue : c.AlwaysNoLuck (c.GivesTrue Faults.none) := c.noLuck_givesTrue (usedPrescribed c) (oneFamily c)
theorem sharesDecoded : c.AlwaysNoLuck (c.SharesDecoded Faults.none) :=
  c.noLuck_sharesDecoded (joinedOk c) (oneDecision c) (usedPrescribed c) (oneFamily c)
theorem pointsTrue : c.AlwaysNoLuck (c.PointsTrue Faults.none) :=
  Ctx.noLuck_pointsTrue (openingRows c) (oneDigest c) (givesTrue c)
theorem decodedTrue : c.AlwaysNoLuck (c.DecodedTrue Faults.none) :=
  Ctx.noLuck_decodedTrue (openingRows c) (sharesDecoded c)
theorem takenTrue : c.AlwaysNoLuck (c.TakenTrue Faults.none) := Ctx.noLuck_takenTrue (openingRows c)
theorem oneChallenge : c.AlwaysNoLuck State.OneChallenge := Ctx.noLuck_oneChallenge (openingRows c)
theorem oneOutcome : c.AlwaysNoLuck State.OneOutcome := Ctx.noLuck_oneOutcome (openingRows c)
theorem oneSignature : c.AlwaysNoLuck State.OneSignature := Ctx.noLuck_oneSignature (openingRows c)
theorem oneSignedAttempt : c.AlwaysNoLuck (c.OneSignedAttempt Faults.none) := Ctx.noLuck_oneSignedAttempt (openingRows c)
theorem attemptsInTurn : c.AlwaysNoLuck (c.AttemptsInTurn Faults.none) := Ctx.noLuck_attemptsInTurn (openingRows c)
theorem oneTrueValue (hR : c.ReadsNamed) {s : Sid P A} {D : Stmts P A} {ms : List ℕ} {st : Step} {xs xs' : List A}
    (h : c.TrueInTurn Faults.none s D ms st xs) (h' : c.TrueInTurn Faults.none s D ms st xs') : xs = xs' :=
  Opening.trueInTurn_unique hR h h'
theorem oneTrueValue_prefix (hR : c.ReadsNamed) {s : Sid P A} {D : Stmts P A} {ms ms' : List ℕ} {st : Step}
    {xs xs' : List A} (hp : ms <+: ms') (h : c.TrueInTurn Faults.none s D ms st xs)
    (h' : c.TrueInTurn Faults.none s D ms' st xs') : xs = xs' :=
  Opening.trueInTurn_unique_prefix hR hp h h'
theorem oneOutput : c.AlwaysNoLuck State.OneOutput := c.noLuck_oneOutput (oneDecision c) (oneOutcome c)
theorem outputsTrue : c.AlwaysNoLuck (c.OutputsTrue Faults.none) :=
  c.noLuck_outputsTrue (heldShown c) (joinedOk c) (oneDecision c) (oneFamily c) (decodedTrue c)
theorem valuesTrue : c.AlwaysNoLuck (c.ValuesTrue Faults.none) :=
  c.noLuck_valuesTrue (heldShown c) (joinedOk c) (oneDecision c) (oneFamily c) (decodedTrue c)
theorem oneKey : c.AlwaysNoLuck c.OneKey :=
  c.noLuck_oneKey (heldShown c) (joinedOk c) (oneDecision c) (oneFamily c) (decodedTrue c)
theorem seedsFixKey : c.AlwaysNoLuck (c.SeedsFixKey Faults.none) :=
  c.noLuck_seedsFixKey (heldShown c) (joinedOk c) (oneDecision c) (oneFamily c) (decodedTrue c)
theorem secretHyps : c.SecretHyps :=
  ⟨dealingsHidden c, pointsTrue c, usedCounted c, joinedOk c, afterHold c, fixCounted c, heldShown c, oneDecision c,
    decodedTrue c, acksEncrypted c⟩
theorem pairsHidden : c.AlwaysNoLuck (c.PairsHidden Faults.none) := Ctx.noLuck_pairsHidden (secretHyps c)
theorem sharesCounted : c.AlwaysNoLuck (c.SharesCounted Faults.none) := Ctx.noLuck_sharesCounted (secretHyps c)
theorem sharesTotal : c.AlwaysNoLuck (c.SharesTotal Faults.none) := Ctx.noLuck_sharesTotal (secretHyps c)
theorem keyHidden : c.AlwaysNoLuck (c.KeyHidden Faults.none) := Ctx.noLuck_keyHidden (secretHyps c)

theorem plain : c.TheoremPlain := fun hG σ hR =>
  ⟨oneProcess c hG σ hR, oneEcho c hG σ hR, ownApproval c hG σ hR, oneDecision c hG σ hR, oneDigest c hG σ hR,
    oneProof c hG σ hR, oneDealing c hG σ hR, afterHold c hG σ hR, countedGood c hG σ hR, echoedFirst c hG σ hR, planUse c hG σ hR,
    heldShown c hG σ hR, dealingsHidden c hG σ hR, neverFails c hG σ hR, joinedOk c hG σ hR⟩

theorem noLuck : c.TheoremNoLuck := fun hG σ hR hL =>
  ⟨oneFamily c hG σ hR hL, pointsTrue c hG σ hR hL, decodedTrue c hG σ hR hL, takenTrue c hG σ hR hL,
    oneChallenge c hG σ hR hL, attemptsInTurn c hG σ hR hL, oneOutcome c hG σ hR hL, oneSignature c hG σ hR hL,
    oneSignedAttempt c hG σ hR hL, oneOutput c hG σ hR hL, outputsTrue c hG σ hR hL, valuesTrue c hG σ hR hL,
    oneKey c hG σ hR hL, seedsFixKey c hG σ hR hL, pairsHidden c hG σ hR hL, sharesCounted c hG σ hR hL,
    sharesTotal c hG σ hR hL, keyHidden c hG σ hR hL⟩

theorem asked : c.Asked :=
  ⟨fun hG σ hR => ⟨neverFails c hG σ hR, oneDecision c hG σ hR, oneDealing c hG σ hR, echoedFirst c hG σ hR,
    planUse c hG σ hR, dealingsHidden c hG σ hR, heldShown c hG σ hR, afterHold c hG σ hR, joinedOk c hG σ hR⟩,
  fun hG σ hR hL => ⟨oneFamily c hG σ hR hL, oneChallenge c hG σ hR hL, attemptsInTurn c hG σ hR hL,
    oneOutcome c hG σ hR hL, pointsTrue c hG σ hR hL, oneSignature c hG σ hR hL, oneSignedAttempt c hG σ hR hL,
    pairsHidden c hG σ hR hL, keyHidden c hG σ hR hL, sharesCounted c hG σ hR hL, sharesTotal c hG σ hR hL,
    outputsTrue c hG σ hR hL, valuesTrue c hG σ hR hL, oneKey c hG σ hR hL, seedsFixKey c hG σ hR hL⟩⟩

end Gyre.Async.Top
