import Refine.StatelessKeygen.Proof.Coord.EndingDeliver
import Refine.StatelessKeygen.Proof.Coord.Weigh
/-! # The repair of a party -/
noncomputable section
namespace Refine.StatelessKeygen.Coord
open Aeneas Aeneas.Std Result ControlFlow Common Rust Classical nunatak_stateless keygen.coordinator Aeneas.Std.WP
open Refine.Stateless (Words64)

variable [Outside] {C : Calls} {S : Certs} {B : ℕ} {o c : Coordinator}

theorem repair_goes (h : Goes S B o c) (j : Usize) : ending.Coordinator.repair c j ⦃ _ c' =>
    Goes S B o c' ∧ Leaves c c' ⦄ := by
  unfold ending.Coordinator.repair
  split
  · exact (spec_ok _).2 ⟨h, .same⟩
  have hj : j.val < 4 := by have := parties; scalar_tac
  refine spec_bind (Pₘ := fun _ => True) ?_ fun b _ => ?_
  · cases c.stage <;>
      simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, Stage.Insts.CoreCmpPartialEqStage.eq]
  split
  · exact (spec_ok _).2 ⟨h, .same⟩
  step as ⟨b1, _⟩
  split
  · exact (spec_ok _).2 ⟨h, .same⟩
  step as ⟨b2, _⟩
  split
  · exact (spec_ok _).2 ⟨h, .same⟩
  refine spec_bind (drop_given_by_spec c j h.shape.ending.given) ?_
  rintro x ⟨ex, gx⟩
  have s := h.shape.given le_rfl ex gx
  generalize x.ending.given = v at ex
  subst ex
  step as ⟨a, back, _, _⟩
  step as ⟨a1, _⟩
  step as ⟨a2, _⟩
  refine ⟨?_, .clear rfl⟩
  exact h.of { s with
    asked := all_repeat (by simp)
    dealt := { s.dealt with }
    ending := { s.ending with repairing := fun l hl => by cases hl; exact hj, rounds := by simp }
    counts := ⟨by simp, s.counts.2⟩ }

theorem end_repair_goes (h : Goes S B o c) : ending.Coordinator.end_repair c ⦃ c' => Goes S B o c' ⦄ :=
  (spec_ok _).2 (h.of { h.shape with ending := { h.shape.ending with repairing := by simp } })

theorem after_repair_hello_goes (law : Laws C) (w : Words64) (h : Goes S B o c) (hB : B + 64 < 2 ^ 32) :
    ending.Coordinator.after_repair_hello c ⦃ c' => Goes S (B + 64) o c' ⦄ := by
  unfold ending.Coordinator.after_repair_hello
  refine spec_bind (Pₘ := fun x => Goes S (B + 64) o x.1) ?_ ?_
  · unfold ending.Coordinator.after_repair_hello_loop0
    refine index_loop _ (fun t (x : Coordinator × Bool) => Goes S (B + 16 * t) o x.1) _ _ _ _ (by simp [parties]) h ?_ ?_
    · rintro i it it' ⟨x, p⟩ hi e g
      rw [parties] at hi
      simp only [ending.Coordinator.after_repair_hello_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      step as ⟨y, back, ey, eb⟩
      obtain ⟨g1, hs, good⟩ := g.taken i (by simpa using hi)
      subst eb ey
      refine spec_bind (weigh_goes law w g1 (by omega) i .Hello _ hi trivial good hs) ?_
      rintro ⟨t, x1⟩ g2
      replace g2 : Goes S (B + 16 * (i.val + 1)) o x1 := by rw [Nat.mul_succ, ← Nat.add_assoc]; exact g2
      simp only [uncurry_apply_pair]
      split
      · exact (spec_ok _).2 ⟨_, rfl, g2⟩
      split
      · exact spec_bind (Pₘ := fun _ => True) (by simp) fun _ _ => (spec_ok _).2 ⟨_, rfl, g2⟩
      · exact (spec_ok _).2 ⟨_, rfl, g2⟩
    · rintro it it' ⟨x, p⟩ e g
      simp only [ending.Coordinator.after_repair_hello_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [parties] using g⟩
  rintro ⟨c1, p⟩ g
  simp only [uncurry_apply_pair]
  split
  · refine spec_bind (Pₘ := fun x => ∃ u, x = (c1, u)) ?_ ?_
    · unfold ending.Coordinator.after_repair_hello_loop1
      refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp [parties]) trivial ?_ ?_
      · intro i it it' x hi e _
        rw [parties] at hi
        simp only [ending.Coordinator.after_repair_hello_loop1.body, e, bind_tc_ok]
        step* <;> exact ⟨_, rfl⟩
      · intro it it' x e _
        simp only [ending.Coordinator.after_repair_hello_loop1.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, _, rfl⟩
    rintro _ ⟨u, rfl⟩
    simp only [uncurry_apply_pair]
    split <;> exact (spec_ok _).2 (Goes.of g { g.shape with })
  · exact end_repair_goes g

theorem after_repair_items_goes (law : Laws C) (w : Words64) (h : Goes S B o c) (hB : B + 64 < 2 ^ 32) :
    ending.Coordinator.after_repair_items c ⦃ c' => Goes S (B + 64) o c' ⦄ := by
  unfold ending.Coordinator.after_repair_items
  refine spec_bind (Pₘ := Goes S (B + 64) o) ?_ fun c1 g => (spec_ok _).2 (g.of { g.shape with })
  unfold ending.Coordinator.after_repair_items_loop
  refine spec_mono (party_loop 16 (fun D x => Goes S D o x) _ params.PARTIES h ?_ ?_) fun _ x => by simpa [parties] using x
  · intro i it it' x D hi e hD g
    rw [parties] at hi hD
    simp only [ending.Coordinator.after_repair_items_loop.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    have ga := g.shape.asked a (ea ▸ List.getElem_mem _)
    cases a with
    | none => exact (spec_ok _).2 ⟨_, rfl, g.mono (by omega)⟩
    | some a =>
      step as ⟨y, back, ey, eb⟩
      obtain ⟨g1, hs, good⟩ := g.taken i (by simpa using hi)
      subst eb ey
      refine spec_bind (weigh_goes law w g1 (by omega) i a _ hi (ga _ rfl) good hs) ?_
      rintro ⟨t, x1⟩ g2
      exact (spec_ok _).2 ⟨_, rfl, g2⟩
  · intro it it' x e
    simp only [ending.Coordinator.after_repair_items_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl

theorem ask_holders_goes (h : Goes S B o c) (hB : B + 1 < 2 ^ 32) (l : Usize) (hl : l.val < 4) :
    ending.Coordinator.ask_holders c l ⦃ _ c' => Goes S (B + 1) o c' ⦄ := by
  have big := usize_big
  unfold ending.Coordinator.ask_holders
  refine spec_bind (Pₘ := fun x => ∃ u, x = (c, u)) ?_ ?_
  · unfold ending.Coordinator.ask_holders_loop
    refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp [parties]) trivial ?_ ?_
    · intro i it it' x hi e _
      rw [parties] at hi
      simp only [ending.Coordinator.ask_holders_loop.body, e, bind_tc_ok]
      step* <;> exact ⟨_, rfl⟩
    · intro it it' x e _
      simp only [ending.Coordinator.ask_holders_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, _, rfl⟩
  rintro _ ⟨u, rfl⟩
  simp only [uncurry_apply_pair]
  have := h.shape.ending.rounds
  step as ⟨i, ei⟩
  have g := h.mono (Nat.le_succ B)
  split <;> exact (spec_ok _).2 (g.of { g.shape with ending := { g.shape.ending with rounds := by dsimp only; omega } })

theorem take_repaired_goes (law : Laws C) (w : Words64) (h : Goes S B o c) (hB : B + 12 < 2 ^ 32) (l : Usize) (s g)
    (hl : l.val < 4) (hr : GoodReply (.Final s g)) :
    ending.Coordinator.take_repaired c l s g ⦃ _ c' => Goes S (B + 12) o c' ⦄ := by
  unfold ending.Coordinator.take_repaired
  step as ⟨b, _⟩
  refine spec_bind (take_final_goes (S := S) (B := B) (o := o) law w ?_ hB l s g true hl hr) ?_
  · exact h.of { h.shape with ending := { h.shape.ending with } }
  rintro ⟨b1, c1⟩ g1
  replace g1 : Goes S (B + 12) o c1 := g1
  simp only [uncurry_apply_pair]
  split
  · refine spec_bind (Pₘ := fun x => ∃ u, x = (c1, u)) ?_ ?_
    · unfold ending.Coordinator.take_repaired_loop
      refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp [parties]) trivial ?_ ?_
      · intro i it it' x hi e _
        rw [parties] at hi
        simp only [ending.Coordinator.take_repaired_loop.body, e, bind_tc_ok]
        split
        · exact (spec_ok _).2 ⟨_, rfl, trivial⟩
        step as ⟨b, _⟩
        split
        · exact (spec_ok _).2 ⟨_, rfl⟩
        · exact spec_bind (pair_item_spec c1 i hi g1.shape.ending) fun _ _ => (spec_ok _).2 ⟨_, rfl⟩
      · intro it it' x e _
        simp only [ending.Coordinator.take_repaired_loop.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, _, rfl⟩
    rintro _ ⟨u, rfl⟩
    exact (spec_ok _).2 (g1.of { g1.shape with })
  · exact (spec_ok _).2 g1

theorem swap_pair {m : Result (Bool × Coordinator)} {P : Coordinator → Prop} (h : m ⦃ _ x => P x ⦄) :
    (do let (b, x) ← m; ok (x, b)) ⦃ x _ => P x ⦄ := spec_bind h fun ⟨_, _⟩ hx => (spec_ok _).2 hx
theorem after_repair_goes (law : Laws C) (w : Words64) (h : Goes S B o c) (hB : B + 16 < 2 ^ 32) :
    ending.Coordinator.after_repair c ⦃ c' => Goes S (B + 16) o c' ⦄ := by
  unfold ending.Coordinator.after_repair
  split
  · exact (spec_ok _).2 (h.mono (by omega))
  rename_i l el
  have hl := h.shape.ending.repairing l el
  step as ⟨y, back, ey, eb⟩
  obtain ⟨g, -, good⟩ := h.taken l (by simpa using hl)
  rw [← ey] at good
  subst eb
  have up := g.mono (Nat.le_add_right B 16)
  refine spec_bind (Pₘ := fun x => Goes S (B + 16) o x.1) ?_ ?_
  · cases y with
    | none => exact (spec_ok _).2 up
    | some r =>
      cases r
      case Complaint x =>
        exact swap_pair (P := Goes S (B + 16) o) (spec_mono (take_complaint_spec (S := S) law w g.shape (by omega) l x hl (good _ rfl))
          fun ⟨_, _⟩ k => (g.next ⟨k.1, k.2.1⟩).mono (by omega))
      case Missing x =>
        exact swap_pair (P := Goes S (B + 16) o) (spec_mono (ask_holders_goes g (by omega) l hl) fun ⟨_, _⟩ k => Goes.mono k (by omega))
      case Final s x =>
        exact swap_pair (P := Goes S (B + 16) o) (spec_mono (take_repaired_goes law w g (by omega) l s x hl (good _ rfl))
          fun ⟨_, _⟩ k => Goes.mono k (by omega))
      all_goals exact (spec_ok _).2 up
  rintro ⟨c1, b⟩ g1
  simp only [uncurry_apply_pair]
  split
  · exact (spec_ok _).2 g1
  · exact end_repair_goes g1

end Refine.StatelessKeygen.Coord
