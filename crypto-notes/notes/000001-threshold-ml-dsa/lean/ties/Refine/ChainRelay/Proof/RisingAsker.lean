import Refine.ChainRelay.Proof.Rising
/-! The steps of rules 3, 8 and 9 keep the wanted slots rising. -/
namespace Refine.ChainRelay.Spec
variable {C : Conf} {s : State}

theorem Rising.onWant (h : Rising s) (w : ℕ) {f : Want → Want} (hf : ∀ x, (f x).slot = x.slot) : Rising (s.onWant w f) :=
  h.of (modify_map_same fun _ _ => hf _)
theorem Rising.join (h : Rising s) (x : Slot) : Rising (join s x).2 := by
  unfold Spec.join
  split
  · exact h
  next e =>
    exact List.pairwise_map.2 (rising_insertBy Want.slot _ _ (List.pairwise_map.1 h) fun y hy => by
      simpa using List.findIdx?_eq_none_iff.1 e y hy)
theorem hear_slot (x : Want) (o : Offer) (due : ℕ) : (x.hear o due).slot = x.slot := by
  unfold Want.hear; split <;> rfl
theorem Rising.withdraw (h : Rising s) (p : ℕ) (x : Slot) : Rising (withdraw s p x) := by
  unfold Spec.withdraw
  dsimp only
  split
  · exact h
  · split
    · refine foldl_keeps (P := Rising) (f := fun (t : State) (g : ℕ × ℕ) => t.mark g.1 (max s.step 1))
        (fun _ _ _ ht => ht) _ ?_
      exact List.Pairwise.sublist ((List.eraseIdx_sublist ..).map _) h
    · exact Rising.onWant (s := s.onPeer p _) h _ fun _ => rfl

end Refine.ChainRelay.Spec
