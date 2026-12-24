import Refine.MoulinMajorityFull.Proof.ClaimKeepsReplyRespond
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {β : Type}

theorem stop_post {k : Kit G} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {c : ℕ}
    {d d' : Hosts G} {b b' : Lower k last} {l l' : List Point} {r : ByteMove.Reply (G := G) (.abort c)}
    (h : GateRun k last X (.inl (.inr (.abort c))) (d, b, l) r (d', b', l')) :
    d' = d ∧ ((∃ τ ∈ d.traces[c]?, τ.live = true) → LowerAct k last X (.abort c) (b, l) r (b', l')) ∧
      (¬ (∃ τ ∈ d.traces[c]?, τ.live = true) → r = none ∧ b' = b ∧ l' = l) := by
  have hw : WpL k last X (Approvals.answer k (.inr (.abort c))) d (b, l) (fun r' d₁ z₁ =>
      d₁ = d ∧ ((∃ τ ∈ d.traces[c]?, τ.live = true) → LowerAct k last X (.abort c) (b, l) r' z₁) ∧
        (¬ (∃ τ ∈ d.traces[c]?, τ.live = true) → r' = none ∧ z₁ = (b, l))) := by
    show WpL k last X (Approvals.act k (.abort c)) d (b, l) _
    unfold Approvals.act
    rw [wpL_bind, wpL_get]
    simp only
    rw [wpL_bind, wpL_need]
    refine ⟨fun hl => ?_, fun hl => ⟨rfl, fun u => absurd u hl, fun _ => ⟨rfl, rfl⟩⟩⟩
    simp only
    rw [wpL_pass]
    intro y z' hact
    exact ⟨rfl, fun _ => hact, fun u => absurd hl u⟩
  obtain ⟨e1, e2, e3⟩ := hw r d' (b', l') h
  refine ⟨e1, e2, fun u => ?_⟩
  obtain ⟨e4, e5⟩ := e3 u
  obtain ⟨e6, e7⟩ := Prod.mk.inj e5
  exact ⟨e4, e6, e7⟩
end Refine.MoulinMajorityFull
