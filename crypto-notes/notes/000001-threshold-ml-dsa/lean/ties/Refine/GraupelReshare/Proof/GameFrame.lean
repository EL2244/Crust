import Refine.GraupelReshare.Proof.GameRel
/-! # A run of resharing survives the steps of other runs -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Common.Threshold Rust _root_.Graupel Graupel.Reshare Refine.Graupel
  Refine.GraupelFhe Finset Function
namespace Deployment
variable {C : Setting} {c c' : Core C.E C.L} {g g' : Reshare.Ring C.M.kem} {r : ℕ}
/-- What a run reads of its machine and key store is the same in c', g' as in c, g. A new party's run reads no stored
key. -/
structure Frame (C : Setting) (c c' : Core C.E C.L) (g g' : Reshare.Ring C.M.kem) (r : ℕ) : Prop where
  seat : c'.seat = c.seat
  runs : c'.runs r = c.runs r
  dk : g'.dk = g.dk
  hk : g'.hk = g.hk
  sent : g'.sent r = g.sent r
  made : g'.made r = g.made r
  held : c.held.isSome → g'.held = g.held ∧ c'.held.isSome ∧
    c'.held.elim 0 (·.secrets.share) = c.held.elim 0 (·.secrets.share)
namespace Frame
variable (f : Frame C c c' g g' r) {o : Role C.L}
include f
theorem coin (h : c.held.isSome ∨ 128 ≤ o.me.val) : C.coin c' g' o.me = C.coin c g o.me := by
  unfold Setting.coin
  split
  · rcases h with h | h
    · rw [(f.held h).1, f.seat]
    · omega
  · exact f.hk
theorem holdsRun {x} (h : c.held.isSome ∨ 128 ≤ o.me.val) (hx : C.HoldsRun c g x o) : C.HoldsRun c' g' x o := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hx
  refine ⟨a1, a2, a3, a4, a5, f.seat ▸ a6, a7, a8, f.coin h ▸ a9, a10, a11, fun k hk hne hn => ?_⟩
  rcases h with h | h
  · rw [(f.held h).1]; exact a12 k hk hne hn
  · exact (hn ⟨hne, ((mem_filter.1 hk).2.imp (⟨·, h⟩) id).symm⟩).elim
theorem greeted {x host sent secrets tid nonce} (h : c.held.isSome ∨ 128 ≤ o.me.val)
    (hx : C.Greeted c g r x host sent secrets o tid nonce) : C.Greeted c' g' r x host sent secrets o tid nonce := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hx
  exact ⟨f.holdsRun h a1, a2, f.coin h ▸ a3, f.dk ▸ a4, f.sent ▸ a5⟩
theorem joined {x rid} (h : c.held.isSome ∨ 128 ≤ o.me.val) (hx : C.Joined c g r x o rid) : C.Joined c' g' r x o rid :=
  ⟨f.holdsRun h hx.1, hx.2.1, f.made ▸ hx.2.2⟩
theorem deals {x} (h : c.held.isSome) (hx : C.Deals c x o) : C.Deals c' x o := ⟨hx.1, (f.held h).2.2 ▸ hx.2⟩
theorem role : C.role c' r = C.role c r := by unfold Setting.role; rw [f.runs]
end Frame

theorem RunRel.frame {k : Kept} {y : Option (Reshare.Request C.L × Number × Round)} (h : RunRel C c g r k y)
    (f : Frame C c c' g g' r) : RunRel C c' g' r k y := by
  rcases k with _ | x | x | x | x | x | x | x <;> rcases y with _ | ⟨q, me, _ | _ | _ | _ | _ | _⟩ <;>
    simp only [RunRel] at h ⊢ <;> rw [f.role, f.seat]
  · obtain ⟨⟨o, tid, nonce, a, b, d⟩, e1, e2, e3, e4⟩ := h
    exact ⟨⟨o, tid, nonce, f.runs ▸ a, f.greeted (.inl e4) b, f.deals e4 d⟩, e1, e2, e3, (f.held e4).2.1⟩
  · obtain ⟨⟨o, rid, a, b, d⟩, e1, e2, e3, e4⟩ := h
    exact ⟨⟨o, rid, f.runs ▸ a, f.joined (.inl e4) b, f.deals e4 d⟩, e1, e2, e3, (f.held e4).2.1⟩
  · obtain ⟨⟨o, tid, nonce, a, b, d⟩, e⟩ := h
    exact ⟨⟨o, tid, nonce, f.runs ▸ a, f.greeted (.inr d.1) b, d⟩, e⟩
  · obtain ⟨⟨o, rid, a, b, d⟩, e⟩ := h
    exact ⟨⟨o, rid, f.runs ▸ a, f.joined (.inr d.1) b, d⟩, e⟩
  · obtain ⟨⟨o, rid, p, u, a, b, d, d', d''⟩, e⟩ := h
    exact ⟨⟨o, rid, p, u, f.runs ▸ a, f.joined (.inr d.1) b, d, d', f.coin (.inr d.1) ▸ d''⟩, e⟩
  · obtain ⟨⟨o, rid, v, p, u, a, b, d, d'⟩, e⟩ := h
    exact ⟨⟨o, rid, v, p, u, f.runs ▸ a, f.joined (.inr d.1) b, d, d'⟩, e⟩
  · obtain ⟨⟨o, rid, v, p, u, a, b, d, d'⟩, e⟩ := h
    exact ⟨⟨o, rid, v, p, u, f.runs ▸ a, f.joined (.inr d.1) b, d, d'⟩, e⟩
end Deployment
end Refine.GraupelReshare
