import ExactSeeds.Robust.Proof.StepPlainMild
/-! A batch goes on under an offer. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Outer
open Classical Finset Function Common Engine Setup
open ExactSeeds.Proof (leaves_then leaves_bind)
variable {X : Setup} {μ : X.G.Streams}

theorem slot_hot {n : ℕ} (σ : Sorting n) (w y j ζ o) : ∃ l < 32, (slotOf σ w y j ζ o).B = unit (some l) := by
  simp only [slotOf]
  split
  · exact ⟨_, Nat.mod_lt _ (by decide), rfl⟩
  split
  · exact ⟨_, Nat.mod_lt _ (by decide), rfl⟩
  split <;> exact ⟨_, Nat.mod_lt _ (by decide), rfl⟩
/-- The draws of batch `b` set values under its own names only. -/
def Drawn (b : ℕ) (r : BatchReq X.Γ.N) (h h' : Held X.ρ) : Prop := (∀ y : Name, y.1 ≠ b → Stays h h' y) ∧
  ∀ y : Name, y.1 = b → h'.parts y = r.attempts.getD y.2 default ∧ ∀ P j, ∃ l < 32, (h'.slot y P j).B = unit (some l)
theorem go_drawn (b r z named h) : Leaves (Drawn b r h)
    ((trueValues (Q := Empty) (R := fun _ => Unit) X.Γ.N X.ρ X.Γ.σ X.A X.s).go b r z named h) := by
  refine leaves_then fun k => leaves_then fun f => leaves_then fun g => leaves_then fun ω => leaves_then fun ζ => ?_
  refine ⟨fun y e => ⟨if_neg e, if_neg e, if_neg e, if_neg e, if_neg e⟩, fun y e => ⟨if_pos e, fun P j => ?_⟩⟩
  simp only [if_pos e]
  cases P <;> exact slot_hot ..

theorem at_go (g) : StepAt X μ (.inr (.go g)) := stepAt_of fun m q L T x st W h => by
  have o := h.order
  have same : q.1.1 = { st with errors := q.1.1.errors, seen := q.1.1.seen } := h.tied.same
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
    simp only [host]; split
    · split_ifs with c
      · exact leaves_bind (go_drawn _ _ _ _ _) fun z d => .inr ⟨_, z, ‹_›, c.1, d, rfl⟩
      · exact .inl rfl
    · exact .inl rfl
  refine rules_coupled (z := .go y.b y.z y.named) trivial same fun r hr => ?_
  have next := engine_next r hr
  rcases k r hr with rfl | ⟨B, z, e, idle, d, rfl⟩
  · rw [← same]; exact at_refused h
  refine good_pure (z := .inr (.go g)) fun n => ?_
  have ne (b) (k : Going st b) : b ≠ y.b := by
    rintro rfl
    obtain ⟨D, a, c⟩ := k
    cases e.symm.trans a
    cases idle.symm.trans c
  have old (b) (c : b ≠ y.b) (k : ∃ D, (st.batches.set y.b { B with going := true })[b]? = some D ∧ D.going = true) : Going st b := by
    rwa [List.getElem?_set_ne c.symm] at k
  refine inv_step (m' := { m with digest := update m.digest y.b (some g) }) h next
    (fun a k => d.1 a (ne _ k)) rfl ⟨fun a r k s => ?_, fun a P j k => ?_⟩ (.same rfl rfl fun _ => rfl)
    (.go o.tidy offer (not_not.1 fun c => ne _ ((o.going _).1 c) rfl)) (o.books.go offer e rfl) (fun _ _ _ => ⟨rfl, fun _ => rfl⟩)
    (fun _ _ => ⟨⟨rfl, rfl⟩, fun _ _ _ _ => rfl⟩) (safe_of n) _ _
  · by_cases c : a.1 = y.b
    · have := (Moves.keeps next).req (reqOf_eq e)
      rw [c, this] at s; cases s
      exact (d.2 a c).1
    · obtain ⟨D, s', t⟩ := old _ c k
      have := (Moves.keeps next).req (reqOf_eq s')
      rw [s] at this; cases this
      exact (d.1 a c).2.2.2.1.trans (h.tied.filled.parts a _ ⟨D, s', t⟩ (reqOf_eq s'))
  · by_cases c : a.1 = y.b
    · exact (d.2 a c).2 P j
    · exact (d.1 a c).2.2.2.2 ▸ h.tied.filled.hot a P j (old _ c k)
end ExactSeeds.Robust.Proof.Outer
