import Refine.StatelessKeygen.Proof.Coord.EndingDeliver
import Refine.StatelessKeygen.Proof.Coord.Reads3
import Refine.StatelessKeygen.Proof.Coord.ListsItems
/-! # Replies to pairing -/
noncomputable section
namespace Refine.StatelessKeygen.Coord
open Aeneas Aeneas.Std Result ControlFlow Common Rust Classical nunatak_stateless keygen.coordinator Aeneas.Std.WP
open Refine.Stateless (Words64)

variable [Outside] {C : Calls} {S : Certs} {B : ℕ} {o c : Coordinator}

/-- The fields of a state, as the translated loop hands them on. -/
@[reducible] def spread (x : Coordinator) :=
  (x.ids, x.pi, x.key, x.secret, x.coordinators, x.stage, x.paused, x.asked, x.sent, x.sent_whole, x.replies, x.shown,
    x.shown_version, x.marks_due, x.took_over, x.marks, x.named, x.open, x.whole, x.misses, x.fails, x.level, x.best, x.moved,
    x.idle, x.lambda, x.dealt, x.chosen, x.circuit, x.ending, x.rounds, x.refusals, x.stamps, x.counts)
@[reducible] def spreadWith (x : Coordinator) (it : Span) :=
  (x.ids, x.pi, x.key, x.secret, x.coordinators, x.stage, x.paused, x.asked, x.sent, x.sent_whole, x.replies, x.shown,
    x.shown_version, x.marks_due, x.took_over, x.marks, x.named, x.open, x.whole, x.misses, x.fails, x.level, x.best, x.moved,
    x.idle, x.lambda, x.dealt, x.chosen, x.circuit, x.ending, x.rounds, x.refusals, x.stamps, x.counts, it)

theorem after_pairs_turn (law : Laws C) (w : Words64) (h : Goes S B o c) (hB : B + 12 < 2 ^ 32) (l j : Usize) (hl : l.val < 4)
    (hj : j.val < 4) (it it') (e : nextOf it = ok (some j, it')) : ending.Coordinator.after_pairs_loop.body l it c ⦃ r =>
      ∃ x, r = cont (it', x) ∧ Goes S (B + 12) o x ⦄ := by
  simp only [ending.Coordinator.after_pairs_loop.body, e, bind_tc_ok]
  step as ⟨y, back, ey, eb⟩
  obtain ⟨g, -, good⟩ := h.taken j (by simpa using hj)
  rw [← ey] at good
  subst eb
  have up := g.mono (Nat.le_add_right B 12)
  refine spec_bind (Pₘ := fun z => ∃ x, Goes S (B + 12) o x ∧ z = spreadWith x it') ?_ ?_
  · cases y with
    | none => exact (spec_ok _).2 ⟨_, up, rfl⟩
    | some r =>
      cases r
      case Final s given =>
        refine spec_bind (final_holds_spec law _ j _ g.shape.circuit) fun b3 _ => ?_
        refine spec_bind (Pₘ := fun z => ∃ x, Goes S (B + 12) o x ∧ z = spread x) ?_ ?_
        · split
          · step as ⟨a35, back1, _, _⟩
            step as ⟨a36, _⟩
            have g1 : Goes S B o { c with replies := c.replies.set j none, dealt := { c.dealt with unseen := back1 a36 } } :=
              g.of { g.shape with dealt := { g.shape.dealt with } }
            refine spec_bind (keep_all_given_spec law w g1.shape hB j _ hj (by simpa [alloc.vec.Vec.deref] using (good _ rfl).2)) ?_
            rintro c1 ⟨e1, s1⟩
            have g2 := g1.of s1 (by rw [e1]) (by rw [e1]) (by rw [e1]) (by rw [e1]) (by rw [e1])
              (by rw [e1]) (by rw [e1])
            step as ⟨a38, back2, _, _⟩
            step as ⟨a39, _⟩
            exact ⟨{ c1 with ending := { c1.ending with short := back2 a39 } },
              g2.of { g2.shape with ending := { g2.shape.ending with } }, by simp⟩
          · exact (spec_ok _).2 ⟨_, up, rfl⟩
        · rintro _ ⟨x, gx, rfl⟩
          exact (spec_ok _).2 ⟨x, gx, rfl⟩
      all_goals exact (spec_ok _).2 ⟨_, up, rfl⟩
  rintro _ ⟨x, gx, rfl⟩
  simp only [uncurry_apply_pair]
  split
  · step as ⟨o4, _⟩
    cases o4 with
    | none => exact (spec_ok _).2 ⟨x, rfl, gx⟩
    | some _ =>
      simp only [core.option.Option.is_some, Option.isSome_some, if_true]
      step as ⟨a17, _⟩
      step as ⟨b4, _⟩
      split
      · exact (spec_ok _).2 ⟨x, rfl, gx⟩
      · exact spec_bind (make_due_goes gx j hj) fun _ g' => (spec_ok _).2 ⟨_, rfl, g'⟩
  · exact (spec_ok _).2 ⟨x, rfl, gx⟩

theorem after_pairs_goes (law : Laws C) (w : Words64) (h : Goes S B o c) (hB : B + 52 < 2 ^ 32) :
    ending.Coordinator.after_pairs c ⦃ c' => Goes S (B + 52) o c' ⦄ := by
  unfold ending.Coordinator.after_pairs
  split
  · exact (spec_ok _).2 (h.mono (by omega))
  rename_i l el
  have hl := h.shape.ending.repairing l el
  refine spec_bind (Pₘ := Goes S (B + 52) o) ?_ fun c1 g => spec_bind (make_due_goes g l hl) fun c2 g2 => ?_
  · unfold ending.Coordinator.after_pairs_loop
    refine spec_mono (party_loop 12 (fun D x => Goes S D o x) _ params.PARTIES h ?_ ?_) fun _ x =>
      Goes.mono x (by simp [parties])
    · intro i it it' x D hi e hD g
      rw [parties] at hi hD
      exact after_pairs_turn law w g (by omega) l i hl hi it it' e
    · intro it it' x e
      simp only [ending.Coordinator.after_pairs_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 rfl
  refine spec_mono (after_delivery_goes (S := S) (B := B + 52) (o := o) ?_) fun _ x => x.1
  exact g2.of { g2.shape with ending := { g2.shape.ending with repairing := by simp } }

end Refine.StatelessKeygen.Coord
