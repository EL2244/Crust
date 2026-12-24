import Refine.StatelessKeygen.Proof.Coord.CircuitWindows
/-! # Opening a round, and the certificate -/
noncomputable section
namespace Refine.StatelessKeygen.Coord
open Aeneas Aeneas.Std Result ControlFlow Common Rust Classical nunatak_stateless keygen.coordinator Aeneas.Std.WP
open Refine.Stateless (Words64)

variable [Outside] {C : Calls} {S : Certs} {B : ℕ} {o c : Coordinator}

theorem good_nil : GoodVector (alloc.vec.Vec.new U32) := ⟨by simp [Low], by simp⟩
theorem vec_ne_returns (a b : alloc.vec.Vec U32) : alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU32 a b ⦃ _ => True ⦄ := by
  simp
theorem drop_round_chosen (c : Coordinator) (r : Usize) (hr : r.val < 2) :
    circuit.Coordinator.drop_round c r ⦃ c' => c'.chosen = c.chosen ⦄ := by
  unfold circuit.Coordinator.drop_round
  step as ⟨_⟩
  step as ⟨v, back, ev, eb⟩
  step as ⟨a1, e1⟩
  step as ⟨_⟩
  step as ⟨a2, back1, e2, eb1⟩
  step as ⟨a4, e4⟩
  step as ⟨a5, _⟩
  step with check_default as ⟨k, hk⟩
  exact spec_mono (cap_levels_spec _ _) fun _ e => by rw [e]
theorem spec_both {α : Type} {m : Result α} {P Q : α → Prop} (h : m ⦃ P ⦄) (g : m ⦃ Q ⦄) : m ⦃ x => P x ∧ Q x ⦄ := by
  obtain ⟨x, e, p⟩ := spec_imp_exists h
  rw [e] at g ⊢
  exact (spec_ok _).2 ⟨p, (spec_ok _).1 g⟩
theorem certify_goes (law : Laws C) (h : Goes S B o c) (ne : c.chosen.list.val ≠ []) :
    circuit.Coordinator.certify c ⦃ x => Goes S B o x.2 ∧ x.2.chosen.list = c.chosen.list ⦄ := by
  unfold circuit.Coordinator.certify
  dsimp only
  split
  · rename_i nc
    split
    · exact (spec_ok _).2 ⟨h, rfl⟩
    · rename_i nb
      rw [quorum, bind_tc_ok]
      step with first_signatures_spec _ _ h.shape.chosen.signed.1 as ⟨acc, hacc⟩
      have hk : c.key.deref.val.length = 1952 := by simpa using h.shape.key
      step with certificate_make_spec (E := ⟨C, [], bytes c.pi.val⟩) law as ⟨y, hy⟩
      cases y with
      | Err e => exact (spec_ok _).2 ⟨h, rfl⟩
      | Ok x =>
        have fits : (toCertificate x).Fits := by
          revert hy
          generalize Option.elim _ _ _ = z
          cases z <;> simp only [Stateless.Gives, false_implies]
          rintro ⟨e1, e2, _, e4⟩
          exact ⟨by simpa [toCertificate, e1] using hacc, by simp [toCertificate, e2, h.shape.key], by simpa [toCertificate] using e4⟩
        have nk : ¬ Kept c := fun k => absurd k.1 (by simpa [nb] using nc)
        exact (spec_ok _).2 ⟨h.next ⟨{ h.shape with
          chosen := { h.shape.chosen with certificate := fun y hy => by cases hy; exact fits } }, ⟨id, .of_eq rfl⟩,
          fun k => absurd k nk, fun _ _ => .inr (.inr ⟨nk, .inl rfl, ne⟩)⟩, rfl⟩
  · exact (spec_ok _).2 ⟨h, rfl⟩
/-- The part of open_round after its tests. -/
theorem open_rest (h : Goes S B o c) (r : Usize) (hr : r.val < 2) : (do
      let v ← Array.index_usize c.circuit.windows r
      let s := alloc.vec.Vec.deref v
      let a ← Array.index_usize c.circuit.points r
      let opened ← open_all s a
      let v1 ← Array.index_usize c.circuit.opened r
      let other ← alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU32 opened v1
      let a1 ←
        if other then
          do
          let v2 ← Array.index_usize c.circuit.opened r
          let b1 ← alloc.vec.Vec.is_empty Global v2
          if b1 then ok c.open
          else
            let a2 := Array.repeat 16#usize false
            ok (Array.repeat 4#usize a2)
        else ok c.open
      let self1 ←
        if other then
          if r = 0#usize then
            do
            let self2 ← circuit.Coordinator.drop_round { c with «open» := a1 } 1#usize
            massert (1#usize < 2#usize)
            let (v2, index_mut_back) ← Array.index_mut_usize self2.circuit.opened 1#usize
            let a2 := index_mut_back v2
            let a3 ← Array.update a2 1#usize (alloc.vec.Vec.new Std.U32)
            Coordinator.cap_levels { self2 with circuit := { self2.circuit with opened := a3 } } ACCEPTED
          else ok { c with «open» := a1 }
        else ok { c with «open» := a1 }
      massert (r < 2#usize)
      let (v2, index_mut_back) ← Array.index_mut_usize self1.circuit.opened r
      let a2 := index_mut_back v2
      let a3 ← Array.update a2 r opened
      let a4 ← Array.update self1.circuit.stands r true
      ok { self1 with chosen := { self1.chosen with shown := true }, circuit := { self1.circuit with opened := a3, stands := a4 } })
    ⦃ c' => Goes S B o c' ∧ c'.chosen.list = c.chosen.list ⦄ := by
  step as ⟨v, ev⟩
  step as ⟨a, ea⟩
  have hv : Cut v.deref.val := by rw [deref_val]; exact h.shape.circuit.windows v (ev ▸ List.getElem_mem _)
  have ha : ∀ j < 4, ∀ x ∈ a.val[j]!, GoodPoints x.val ∧ Shaped v.deref.val j x.val := fun j hj x hx => by
    have := h.shape.circuit.points r hr j hj x (by rwa [getElem!_pos c.circuit.points.val _ (by simpa using hr), ← ea])
    rwa [getElem!_pos c.circuit.windows.val _ (by simpa using hr), ← ev, ← deref_val v] at this
  step as ⟨opened, ho⟩
  step as ⟨v1, _⟩
  refine spec_bind (vec_ne_returns _ _) fun other _ => ?_
  refine spec_bind (Pₘ := fun _ => True) (by split <;> step*) fun a1 _ => ?_
  have g0 : Goes S B o { c with «open» := a1 } := h.of { h.shape with }
  refine spec_bind (Pₘ := fun x => Goes S B o x ∧ x.chosen = c.chosen) ?_ fun c1 ⟨g, ec⟩ => ?_
  · split
    · split
      · refine spec_bind (spec_both (drop_round_goes g0 _ (by simp)) (drop_round_chosen _ _ (by simp))) fun c2 ⟨⟨g2, _⟩, e2⟩ => ?_
        step as ⟨_⟩
        step as ⟨v2, back, _, eb⟩
        step as ⟨a3, e3⟩
        subst eb
        rw [set_twice] at e3
        refine spec_mono (spec_both (cap_levels_goes (S := S) (B := B) (o := o) ?_ _) (cap_levels_spec _ _))
          fun _ x => ⟨x.1.1, by rw [x.2]; exact e2⟩
        exact g2.of { g2.shape with circuit := { g2.shape.circuit with
          opened := ⟨e3 ▸ all_set g2.shape.circuit.opened.1 good_nil _, g2.shape.circuit.opened.2⟩ } }
      · exact (spec_ok _).2 ⟨g0, rfl⟩
    · exact (spec_ok _).2 ⟨g0, rfl⟩
  step as ⟨_⟩
  step as ⟨v2, back, _, eb⟩
  step as ⟨a3, e3⟩
  step as ⟨a4, _⟩
  subst eb
  rw [set_twice] at e3
  exact ⟨g.of { g.shape with
    chosen := { g.shape.chosen with }
    circuit := { g.shape.circuit with opened := ⟨e3 ▸ all_set g.shape.circuit.opened.1 ho _, g.shape.circuit.opened.2⟩ } }, by rw [← ec]⟩

theorem open_round_goes (law : Laws C) (h : Goes S B o c) (ne : c.chosen.list.val ≠ []) (r : Usize) (hr : r.val < 2) :
    circuit.Coordinator.open_round c r ⦃ c' => Goes S B o c' ∧ c'.chosen.list = c.chosen.list ⦄ := by
  unfold circuit.Coordinator.open_round
  step as ⟨b, _⟩
  refine spec_bind (Pₘ := fun _ => True) (by split <;> step*) fun ready _ => ?_
  refine spec_bind (Pₘ := fun _ => True) ?_ fun ready1 _ => ?_
  · unfold circuit.Coordinator.open_round_loop
    refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp [parties]) trivial ?_ ?_
    · intro i it it' x hi e _
      rw [parties] at hi
      simp only [circuit.Coordinator.open_round_loop.body, e, bind_tc_ok]
      split
      · step with points_due_returns as ⟨b⟩
        exact ⟨_, rfl⟩
      · exact (spec_ok _).2 ⟨_, rfl, trivial⟩
    · intro it it' x e _
      simp only [circuit.Coordinator.open_round_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, trivial⟩
  split
  · split
    · step as ⟨b1, _⟩
      split
      · refine spec_bind (certify_goes law h ne) fun ⟨b2, c1⟩ ⟨g, e⟩ => ?_
        cases b2
        · exact (spec_ok _).2 ⟨g, e⟩
        · exact spec_mono (open_rest g r hr) fun _ x => ⟨x.1, x.2.trans e⟩
      · exact (spec_ok _).2 ⟨h, rfl⟩
    · refine spec_bind (certify_goes law h ne) fun ⟨b2, c1⟩ ⟨g, e⟩ => ?_
      cases b2
      · exact (spec_ok _).2 ⟨g, e⟩
      · exact spec_mono (open_rest g r hr) fun _ x => ⟨x.1, x.2.trans e⟩
  · exact (spec_ok _).2 ⟨h, rfl⟩

end Refine.StatelessKeygen.Coord
