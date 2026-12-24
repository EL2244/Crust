import ExactSeeds.Robust.Proof.StepPlainMild
/-! Calls of the oracle, the choice of known streams, and offers. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Outer
open Classical Finset Function Common Engine Setup
variable {X : Setup} {μ : X.G.Streams}

theorem at_hash (z) : StepAt X μ (.inl (.inr z)) := stepAt_of fun m y L T x st W h => by
  show Coupled _ 1 0 (((ro X.G.uniform z T).map _).bind _) (((ro X.G.uniform z T).map _).bind _)
  rw [PMF.bind_map, PMF.bind_map]
  refine coupled_same _ fun r hr => ?_
  obtain ⟨v, T'⟩ := r
  obtain ⟨rfl, k⟩ : T' = update T z (some v) ∧ ∀ w, T z = some w → v = w := mem_ro _ hr
  refine good_pure (z := .inl (.inr z)) fun n => ?_
  exact inv_aside h (.call h.order.tidy k fun e c => n (.inl ⟨z, v, e, update_self z (some v) T, c⟩)) h.order.books rfl rfl
    (fun _ _ _ => ⟨rfl, fun _ => rfl⟩) (fun _ _ => ⟨⟨rfl, rfl⟩, fun _ _ _ _ => rfl⟩) (safe_of n)
theorem at_fix (known key) : StepAt X μ (.inr (.fix known key)) := stepAt_of fun m y L T x st W h => by
  simp only [leftFront, rightFront, front]
  split_ifs with e
  · have o := h.order
    have g := (o.known e).2
    refine good_pure (z := .inr (.fix known key)) fun n => ?_
    exact inv_aside h (.same o.tidy rfl rfl fun _ _ => id) (o.books.fix known key) rfl rfl
      (fun b _ k => (g b ((o.going b).1 fun e => by cases k.symm.trans e)).elim)
      (fun b k => (g b (o.reach.batches.passed ((o.passed b).1 k))).elim) (safe_of n)
  · exact at_refused h
theorem at_offer (z) : StepAt X μ (.inr (.offer z)) := stepAt_of fun m y L T x st W h => by
  simp only [leftFront, rightFront, front]
  split_ifs with e
  · exact at_refused h
  · have o := h.order
    refine coupled_same (unif X.G.Dg) fun g _ => good_pure (z := .inr (.offer z)) fun n => ?_
    have c : ¬ X.ClashDraw m T g := fun c => n (.inr (.inl ⟨g, rfl, c⟩))
    refine inv_aside h (.offer o.tidy c z) (o.books.offer g z) rfl rfl (fun b t k => ?_)
      (fun b k => ⟨⟨rfl, rfl⟩, fun _ _ _ _ => rfl⟩) (safe_of n)
    have ne : ¬ (t.1 = g ∧ ¬ m.shown g) := fun q => c (.inl ⟨b, q.1 ▸ k⟩)
    exact ⟨(if_neg ne).symm, fun _ => (if_neg ne).symm⟩
end ExactSeeds.Robust.Proof.Outer
