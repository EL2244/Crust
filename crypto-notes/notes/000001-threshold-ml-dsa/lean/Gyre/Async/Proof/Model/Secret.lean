import Gyre.Async.Proof.Model.SecretPairs

set_option linter.unusedSectionVars false

namespace Gyre.Async.Ctx

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P] (c : Ctx K A P)

structure SecretHyps : Prop where
  dealings : c.Always (c.DealingsHidden Faults.none)
  points : c.AlwaysNoLuck (c.PointsTrue Faults.none)
  used : c.Always (c.UsedCounted Faults.none)
  joined : c.Always c.JoinedOk
  after : c.Always State.AfterHold
  fix : c.Always Ctx.FixCounted
  shown : c.Always c.HeldShown
  oneDec : c.Always State.OneDecision
  decoded : c.AlwaysNoLuck (c.DecodedTrue Faults.none)
  acks : c.Always c.AcksEncrypted

variable {c}

theorem SecretHyps.facts (H : c.SecretHyps) (hG : c.Good) {σ : State P A} (hR : c.Reachable Faults.none σ)
    (hL : c.NoLuck σ) : Secret.ShareFacts c σ :=
  ⟨H.dealings hG σ hR, H.points hG σ hR hL, H.used hG σ hR, H.joined hG σ hR, H.after hG σ hR, H.fix hG σ hR,
    H.shown hG σ hR, H.oneDec hG σ hR, H.decoded hG σ hR hL, H.acks hG σ hR⟩

theorem noLuck_pairsHidden (H : c.SecretHyps) : c.AlwaysNoLuck (c.PairsHidden Faults.none) := by
  intro hG σ hR hL s hs
  have R := H.facts hG hR hL
  have hr := (R.joined s hs).1
  refine ⟨fun l hl => ⟨fun h => ?_, fun st h => ?_, fun st i hi h => Secret.knows_hidden R h hr hi hl⟩,
    fun h => Secret.knows_hidden R h hr, fun h => Secret.knows_hidden R h hr⟩
  all_goals
    have hk := Secret.knows_hidden R h hr
    rw [hl] at hk
    cases hk

theorem noLuck_sharesCounted (H : c.SecretHyps) : c.AlwaysNoLuck (c.SharesCounted Faults.none) :=
  fun hG _ hR hL _ _ hs hk hj h => Secret.knows_hidden (H.facts hG hR hL) h hs hk hj

theorem noLuck_sharesTotal (H : c.SecretHyps) : c.AlwaysNoLuck (c.SharesTotal Faults.none) :=
  fun hG _ hR hL _ _ hs hk hset h =>
    Secret.shares_le (H.facts hG hR hL) hs hk hset fun j hj => Secret.knows_hidden (H.facts hG hR hL) (h j hj)

theorem noLuck_keyHidden (H : c.SecretHyps) : c.AlwaysNoLuck (c.KeyHidden Faults.none) :=
  fun hG _ hR hL _ _ _ =>
    have R := H.facts hG hR hL
    ⟨fun h => Secret.knows_hidden R h, fun h => Secret.knows_hidden R h, fun h => Secret.knows_hidden R h,
      fun h => Secret.knows_hidden R h⟩

end Gyre.Async.Ctx
