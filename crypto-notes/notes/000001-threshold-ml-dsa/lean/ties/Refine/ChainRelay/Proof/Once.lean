import Refine.ChainRelay.Proof.TallyRun
/-! One answer for each announcement and peer, and one ask for each announcement heard. -/
namespace Refine.ChainRelay.Spec
variable {C : Conf}

theorem once (f : C.Fits) {events : List Event} (h : ∀ e ∈ events, e.Small) : Once C events (run C events).2 := by
  have g := Tally.good_run f events h
  have e : (run C events).2 ++ (run C events).1.actions = (run C events).2 := by rw [Tally.run_actions, List.append_nil]
  refine ⟨fun p d hd => ?_, fun p => (Nat.le_add_right ..).trans (g.asks p), fun p => ?_, fun m hm p a ha => ?_⟩
  · exact ((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans (e ▸ g.fills p d hd)
  · exact (Nat.le_add_right ..).trans (e ▸ g.replies p)
  · exact g.short m hm p a (List.mem_append_left _ ha)

end Refine.ChainRelay.Spec
