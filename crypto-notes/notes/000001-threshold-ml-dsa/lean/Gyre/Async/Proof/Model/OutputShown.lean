import Gyre.Async.Proof.Model.Iface
import Gyre.Async.Proof.Model.OutputFacts
import Gyre.Async.Proof.Model.OutputInv
import Gyre.Async.Statement.Model.Claims

set_option linter.unusedSectionVars false

namespace Gyre.Async

namespace Ctx

open Gyre.Async.Output

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

theorem always_acksEncrypted (c : Ctx K A P) : c.Always c.AcksEncrypted :=
  fun _ _ hR _ _ _ _ h => sig_ack (inv_reach c hR) h

theorem always_heldShown (c : Ctx K A P) (hJ : c.Always c.JoinedOk) : c.Always c.HeldShown := by
  intro hG σ hR o ho
  have hI := inv_reach c hR
  obtain ⟨pid, z, hz, hm⟩ := had_get ho
  obtain ⟨p, hp, hs⟩ := hI.facts pid z hz _ hm
  obtain ⟨x, hx, rfl, ⟨j, sh, hj⟩, acks, cs, rho, pb, h1, h2, h3, h4⟩ := sig_out hI hs
  have hjo : σ.Joined o.sid := ⟨j, sh, x, hx, hj⟩
  have hb : o.body = (c.mkOut Faults.none o.sid acks cs rho pb).body := congrArg Out.body h4
  have hk : o.sid.hd.kind ≠ .sign := (held_log hI ⟨x, hx, h1⟩).2.1
  refine ⟨hjo, by rw [hb]; rfl, by rw [hb]; exact mkOut_isSome (hJ hG σ hR _ hjo).2.2.1 hk .., fun y hy => ?_,
    x, hx, hp, hs, ⟨j, sh, hj⟩, acks, cs, rho, pb, h1, h2, h3, h4⟩
  rw [hb, mkOut_key, fromBlank_of_key hy]
  exact hy

theorem noLuck_oneOutput (c : Ctx K A P) (hD : c.Always State.OneDecision) (hO : c.AlwaysNoLuck State.OneOutcome) :
    c.AlwaysNoLuck State.OneOutput := by
  intro hG σ hR hL p p' o o' hs hs' hsid
  have hI := inv_reach c hR
  have hO' := hO hG σ hR hL
  obtain ⟨x, hx, -, -, acks, cs, rho, pb, h1, h2, h3, h4⟩ := sig_out hI hs
  obtain ⟨x', hx', -, -, acks', cs', rho', pb', h1', h2', h3', h4'⟩ := sig_out hI hs'
  rw [hsid] at h1 h2 h3 h4
  have e1 : acks = acks' := (Entry.fix.inj (hD hG σ hR _ _ ⟨x, hx, h1⟩ ⟨x', hx', h1'⟩ rfl)).2
  have e2 : cs = cs' := hO' _ _ _ _ ⟨x, hx, h2⟩ ⟨x', hx', h2'⟩
  rw [h4, e1, e2, mkOut_congr fun e => ⟨hO' _ _ _ _ ⟨x, hx, (h3 e).1⟩ ⟨x', hx', (h3' e).1⟩,
    hO' _ _ _ _ ⟨x, hx, (h3 e).2⟩ ⟨x', hx', (h3' e).2⟩⟩]
  exact h4'.symm

end Ctx

end Gyre.Async
