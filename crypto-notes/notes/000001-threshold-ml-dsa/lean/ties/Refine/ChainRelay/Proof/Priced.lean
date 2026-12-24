import Refine.ChainRelay.Proof.TallyRun
/-! Bills, cycles and credit. -/
namespace Refine.ChainRelay.Spec
variable {C : Conf}

theorem priced (f : C.Fits) {events : List Event} (h : ∀ e ∈ events, e.Small) : Priced C events (run C events).2 := by
  have g := Tally.good_run f events h
  have e : (run C events).2 ++ (run C events).1.actions = (run C events).2 := by rw [Tally.run_actions, List.append_nil]
  refine ⟨e ▸ g.sent, g.fair, g.cycles.1, fun share len p a b => ?_⟩
  obtain ⟨c, d⟩ := g.credit share len a b
  rw [e] at d
  exact ((Nat.le_add_right ..).trans (c p)).trans
    (Nat.add_le_add_left ((Tally.mark_le (inv_run f h).1 p).trans d) _)

end Refine.ChainRelay.Spec
