import ExactSeeds.SlotRuns.Proof.StepPlainMild
/-! Calls of the oracle, the choice of known streams, and offers. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Outer
open Classical Finset Function Common Engine Setup
open ExactSeeds.Proof (Going Passed)
variable {X : Setup} {μ : X.G.Streams} {m m' : X.Mem} {st₀ st : X.St} {L : BoxLog X.G} {T T' : X.Tb} {x : X.G.Log}
  {W : VaultLog X.G}

/-- A step that leaves the ideal engine, the requests, the digests and the runs alone. -/
theorem inv_aside (h : Inv μ none ((m, st₀), L, T) ((m, x), (st, W), T)) (table : ∀ z y, T z = some y → T' z = some y)
    (digest : m'.digest = m.digest) (reqs : m'.reqs = m.reqs) (passed : m'.passed = m.passed) (runs : m'.runs = m.runs)
    (tidy : X.Tidy m' T')
    (masks : ∀ b (y : X.G.Tag), m.digest b = some y.1 → m.streams.mask y = m'.streams.mask y ∧ m.streams.blind y = m'.streams.blind y)
    (pads : ∀ b, m.passed b → (m.streams.pad = m'.streams.pad ∧ m.streams.verdict = m'.streams.verdict ∧ m.streams.cover = m'.streams.cover) ∧
      ∀ c w, Wire.batch c w = none ∨ Wire.batch c w = some b → ∀ l, m.named l c w = m'.named l c w)
    (known : m'.known = none → (∀ g, m'.offers g = none) ∧ ∀ b, ¬ Going st b) (safe : X.Safe m' T' (X.vals μ m' st₀)) :
    Inv μ none ((m', st₀), L, T') ((m', x), (st, W), T') := by
  have e : st₀ = { st with errors := st₀.errors, seen := st₀.seen } := h.tied.same
  rw [e] at safe ⊢
  exact inv_step h (.inl rfl) (fun _ _ => agree_refl _ _) rfl h.tied.filled (fun _ _ => id) (fun i => runs ▸ .refl _ _) table
    (fun _ _ k => digest ▸ k) tidy masks pads (reqs.trans h.order.reqs) (digest ▸ h.order.going) (passed ▸ h.order.passed) known safe _ _

theorem table_update {z v} (h : ∀ w, T z = some w → v = w) : ∀ z' y, T z' = some y → update T z (some v) z' = some y := fun z' y e => by
  by_cases k : z' = z
  · subst k; rw [update_self, h y e]
  · rwa [update_of_ne k]
theorem tidy_update {z v} (t : X.Tidy m T) (h : ∀ w, T z = some w → v = w) (n : T z = none → ¬ X.ClashCall T z v) :
    X.Tidy m (update T z (some v)) := by
  refine ⟨?_, t.batches, t.offers⟩
  rcases e : T z with _ | w
  · intro z₁ z₂ y₁ y₂ a b k
    by_cases k₁ : z₁ = z <;> by_cases k₂ : z₂ = z
    · exact k₁.trans k₂.symm
    · subst k₁; rw [update_self] at a; rw [update_of_ne k₂] at b; cases a
      exact (n e (.inl ⟨_, _, b, k.symm⟩)).elim
    · subst k₂; rw [update_self] at b; rw [update_of_ne k₁] at a; cases b
      exact (n e (.inl ⟨_, _, a, k⟩)).elim
    · rw [update_of_ne k₁] at a; rw [update_of_ne k₂] at b; exact t.calls _ _ _ _ a b k
  · rw [h w e, ← e, update_eq_self]; exact t.calls
theorem at_hash (z) : StepAt X μ (.inl (.inr z)) := stepAt_of fun m st₀ L T x st W h => by
  show Coupled _ 1 0 (((ro X.G.uniform z T).map _).bind _) (((ro X.G.uniform z T).map _).bind _)
  rw [PMF.bind_map, PMF.bind_map]
  refine coupled_same _ fun r hr => ?_
  obtain ⟨v, T'⟩ := r
  obtain ⟨rfl, k⟩ : T' = update T z (some v) ∧ ∀ w, T z = some w → v = w := mem_ro _ hr
  refine good_pure (z := .inl (.inr z)) fun n => ?_
  exact inv_aside h (table_update k) rfl rfl rfl rfl (tidy_update h.order.tidy k fun e c => n (.inl ⟨z, v, e, update_self z (some v) T, c⟩))
    (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨⟨rfl, rfl, rfl⟩, fun _ _ _ _ => rfl⟩) h.order.known (safe_of n)

theorem at_refused {z : X.G.Ask X.ρ} (h : Inv μ none ((m, st₀), L, T) ((m, x), (st, W), T)) :
    Coupled (Good μ (.inr z) ((m, st₀), L, T)) 1 0 (PMF.pure ((.refused, m, st₀), L, T)) (PMF.pure ((.refused, m, x), (st, W), T)) :=
  good_pure (z := .inr z) fun _ => h
theorem at_fix (known key) : StepAt X μ (.inr (.fix known key)) := stepAt_of fun m st₀ L T x st W h => by
  simp only [leftFront, rightFront, front]
  split_ifs with e
  · have o := h.order
    have g := (o.known e).2
    refine good_pure (z := .inr (.fix known key)) fun n => ?_
    exact inv_aside h (fun _ _ => id) rfl rfl rfl rfl ⟨o.tidy.calls, o.tidy.batches, o.tidy.offers⟩
      (fun b _ k => (g b ((o.going b).1 fun e => by cases k.symm.trans e)).elim)
      (fun b k => (g b (o.reach.batches.passed ((o.passed b).1 k))).elim) (fun k => by cases k) (safe_of n)
  · exact at_refused h
theorem at_offer (y) : StepAt X μ (.inr (.offer y)) := stepAt_of fun m st₀ L T x st W h => by
  simp only [leftFront, rightFront, front]
  split_ifs with e
  · exact at_refused h
  · have o := h.order
    refine coupled_same (unif X.G.Dg) fun g _ => good_pure (z := .inr (.offer y)) fun n => ?_
    have fresh (b g') (k : m.digest b = some g') : g' ≠ g := fun e => n (.inr (.inl ⟨g, rfl, .inl ⟨b, e ▸ k⟩⟩))
    refine inv_aside h (fun _ _ => id) rfl rfl rfl rfl ⟨o.tidy.calls, o.tidy.batches, fun b g' y' k l => ?_⟩ (fun b t k => ?_)
      (fun b k => ⟨⟨rfl, rfl, rfl⟩, fun _ _ _ _ => rfl⟩) (fun k => by cases k) (safe_of n)
    · exact o.tidy.offers b g' y' k (show m.offers g' = some y' by simpa [Mem.offer, fresh b g' k] using l)
    · exact ⟨(if_neg (fresh b _ k)).symm, (if_neg (fresh b _ k)).symm⟩
end ExactSeeds.SlotRuns.Proof.Outer
