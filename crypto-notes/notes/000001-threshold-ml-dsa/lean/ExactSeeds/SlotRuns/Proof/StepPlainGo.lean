import ExactSeeds.SlotRuns.Proof.StepPlainCalls
/-! A batch goes on under an offer. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Outer
open Classical Finset Function Common Engine Setup
open ExactSeeds.Proof (Going Passed reqOf reqOf_eq leaves_then leaves_bind)
variable {X : Setup} {μ : X.G.Streams}

theorem slot_hot {n : ℕ} (σ : Sorting n) (w y j ζ o) : ∃ l < 32, (slotOf σ w y j ζ o).B = unit (some l) := by
  simp only [slotOf]
  split
  · exact ⟨_, Nat.mod_lt _ (by decide), rfl⟩
  split
  · exact ⟨_, Nat.mod_lt _ (by decide), rfl⟩
  split <;> exact ⟨_, Nat.mod_lt _ (by decide), rfl⟩
/-- The draws of batch `b` set values under its own names only. -/
def Drawn (b : ℕ) (r : BatchReq X.Γ.N) (h h' : Held X.ρ) : Prop := (∀ y : Name, y.1 ≠ b → Agree h h' y) ∧
  ∀ y : Name, y.1 = b → h'.parts y = r.attempts.getD y.2 default ∧ ∀ P j, ∃ l < 32, (h'.slot y P j).B = unit (some l)
theorem go_drawn (b r z named h) : Leaves (Drawn b r h)
    ((trueValues (Q := Empty) (R := fun _ => Unit) X.Γ.N X.ρ X.Γ.σ X.A X.s).go b r z named h) := by
  refine leaves_then fun k => leaves_then fun f => leaves_then fun g => leaves_then fun ω => leaves_then fun ζ => ?_
  refine ⟨fun y e => ⟨if_neg e, if_neg e, if_neg e, if_neg e, if_neg e⟩, fun y e => ⟨if_pos e, fun P j => ?_⟩⟩
  simp only [if_pos e]
  cases P <;> exact slot_hot ..

theorem at_go (g) : StepAt X μ (.inr (.go g)) := stepAt_of fun m st₀ L T x st W h => by
  have o := h.order
  have same : st₀ = { st with errors := st₀.errors, seen := st₀.seen } := h.tied.same
  simp only [leftFront, rightFront, front]
  split
  swap
  · exact at_refused h
  rename_i y offer
  have k : ∀ r ∈ (X.engine (.go y.b y.z y.named) st).support, r = (.refused, st) ∨ ∃ B z, st.batches[y.b]? = some B ∧
      B.going = false ∧ Drawn y.b B.req st.values z ∧ r = (.done, { st with
        batches := st.batches.set y.b { B with going := true }, count := st.count + B.req.attempts.length
        owner := fun x => if x ∈ Protocol.partsOf B.req .kept then some (y.b, (Protocol.partsOf B.req .kept).idxOf x) else st.owner x
        values := z }) := by
    refine engine_leaves ?_
    simp only [Protocol.host]; split
    · split_ifs with c
      · exact leaves_bind (go_drawn _ _ _ _ _) fun z d => .inr ⟨_, z, ‹_›, c.1, d, rfl⟩
      · exact .inl rfl
    · exact .inl rfl
  refine rules_coupled (y := .go y.b y.z y.named) trivial same fun r hr => ?_
  have next := engine_next r hr
  rcases k r hr with rfl | ⟨B, z, e, idle, d, rfl⟩
  · rw [← same]; exact at_refused h
  refine good_pure (z := .inr (.go g)) fun n => ?_
  have ne (b) (k : Going st b) : b ≠ y.b := by
    rintro rfl
    obtain ⟨D, a, c⟩ := k
    cases e.symm.trans a
    cases idle.symm.trans c
  have ne' (b g') (k : m.digest b = some g') : b ≠ y.b := ne b ((o.going b).1 fun c => by cases k.symm.trans c)
  have going (b) := set_iff (B' := { B with going := true }) e (·.going = true) b
  refine inv_step (m' := { m with digest := update m.digest y.b (some g) }) h next
    (fun a k => d.1 a (ne _ k)) rfl ⟨fun a r k q => ?_, fun a P j k => ?_⟩ (fun _ _ => id)
    (fun _ => .refl _ _) (fun _ _ => id) (fun b g' k => (update_of_ne (ne' b g' k) _ _).trans k)
    ⟨o.tidy.calls, fun b b' g' k k' => ?_, fun b g' y' k q => ?_⟩ (fun _ _ _ => ⟨rfl, rfl⟩)
    (fun _ _ => ⟨⟨rfl, rfl, rfl⟩, fun _ _ _ _ => rfl⟩) (o.reqs.trans (map_set_same e _ (by rfl)).symm) (fun b => ?_)
    (fun b => (o.passed b).trans (set_same e _ (by rfl) b).symm) (fun k => ?_) (safe_of n) _ _
  · by_cases c : a.1 = y.b
    · have := (Moves.keeps next).req (reqOf_eq e)
      rw [c, this] at q; cases q
      exact (d.2 a c).1
    · have k := (going a.1).1 k
      rw [if_neg c] at k
      obtain ⟨D, s, t⟩ := k
      have := (Moves.keeps next).req (reqOf_eq s)
      rw [q] at this; cases this
      exact (d.1 a c).2.2.2.1.trans (h.tied.filled.parts a _ ⟨D, s, t⟩ (reqOf_eq s))
  · by_cases c : a.1 = y.b
    · exact (d.2 a c).2 P j
    · have k := (going a.1).1 k
      rw [if_neg c] at k
      exact (d.1 a c).2.2.2.2 ▸ h.tied.filled.hot a P j k
  · have one (b) (c : b ≠ y.b) (k : update m.digest y.b (some g) b = some g) : False :=
      c (o.tidy.offers b g y ((update_of_ne c _ _).symm.trans k) offer).symm
    change update m.digest y.b (some g) _ = _ at k k'
    by_cases c : b = y.b <;> by_cases c' : b' = y.b
    · exact c.trans c'.symm
    · rw [c, update_self] at k; cases k; exact (one b' c' k').elim
    · rw [c', update_self] at k'; cases k'; exact (one b c k).elim
    · rw [update_of_ne c] at k; rw [update_of_ne c'] at k'; exact o.tidy.batches b b' g' k k'
  · change update m.digest y.b (some g) _ = _ at k
    by_cases c : b = y.b
    · rw [c, update_self] at k; cases k; cases offer.symm.trans q; exact c.symm
    · rw [update_of_ne c] at k; exact o.tidy.offers b g' y' k q
  · refine Iff.trans ?_ (going b).symm
    show update m.digest y.b (some g) b ≠ none ↔ _
    split_ifs with c
    · simp [c]
    · rw [update_of_ne c]; exact o.going b
  · cases offer.symm.trans ((o.known k).1 g)
end ExactSeeds.SlotRuns.Proof.Outer
