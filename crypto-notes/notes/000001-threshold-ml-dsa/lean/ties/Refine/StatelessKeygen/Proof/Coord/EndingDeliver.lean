import Refine.StatelessKeygen.Proof.Coord.Goes
import Refine.StatelessKeygen.Proof.Coord.Reads2
import Refine.StatelessKeygen.Proof.Coord.Stamps
/-! # Deliveries, and requests for sets of key tags -/
noncomputable section
namespace Refine.StatelessKeygen.Coord
open Aeneas Aeneas.Std Result ControlFlow Common Rust Classical nunatak_stateless keygen.coordinator Aeneas.Std.WP
open Refine.Stateless (Words64)

variable [Outside] {C : Calls} {S : Certs} {B : ℕ} {o c : Coordinator}

theorem after_delivery_spec (c : Coordinator) : ending.Coordinator.after_delivery c ⦃ c' => c' = { c with stage := c'.stage } ⦄ := by
  unfold ending.Coordinator.after_delivery
  refine spec_bind (Pₘ := fun x => x.1 = c) ?_ ?_
  · unfold ending.Coordinator.after_delivery_loop
    refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp [parties]) trivial ?_ ?_
    · intro i it it' x hi e _
      rw [parties] at hi
      simp only [ending.Coordinator.after_delivery_loop.body, e, bind_tc_ok]
      split
      · exact (spec_ok _).2 ⟨_, rfl, trivial⟩
      · step as ⟨b, _⟩
        exact ⟨_, rfl⟩
    · intro it it' x e _
      simp only [ending.Coordinator.after_delivery_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  rintro ⟨c1, due⟩ rfl
  step*
theorem after_delivery_goes (h : Goes S B o c) : ending.Coordinator.after_delivery c ⦃ c' =>
    Goes S B o c' ∧ Leaves c c' ⦄ :=
  spec_mono (after_delivery_spec c) fun _ e => by rw [e]; exact ⟨h.of { h.shape with }, .same⟩

theorem make_due_goes (h : Goes S B o c) (j : Usize) (hj : j.val < 4) :
    ending.Coordinator.make_due c j ⦃ c' => Goes S B o c' ⦄ := by
  unfold ending.Coordinator.make_due
  step as ⟨b, _⟩
  step as ⟨a, _⟩
  step as ⟨a1, _⟩
  step as ⟨a2, _⟩
  step as ⟨a3, e⟩
  exact h.of { h.shape with ending := { h.shape.ending with tries := e ▸ all_set h.shape.ending.tries (by simp) j } }

theorem begin_delivery_goes (h : Goes S B o c) : ending.Coordinator.begin_delivery c ⦃ c' => Goes S B o c' ⦄ := by
  unfold ending.Coordinator.begin_delivery
  refine spec_bind (Pₘ := Goes S B o) ?_ fun c1 g => spec_mono (after_delivery_goes g) fun _ x => x.1
  unfold ending.Coordinator.begin_delivery_loop
  refine index_loop _ (fun _ x => Goes S B o x) _ _ _ _ (by simp [parties]) ?_ ?_ ?_
  · exact h.of { h.shape with counts := ⟨by simp, h.shape.counts.2⟩ }
  · intro i it it' x hi e g
    rw [parties] at hi
    simp only [ending.Coordinator.begin_delivery_loop.body, e, bind_tc_ok]
    step as ⟨y, _⟩
    cases y with
    | none => exact (spec_ok _).2 ⟨_, rfl, g⟩
    | some _ => exact spec_bind (make_due_goes g i hi) fun _ g' => (spec_ok _).2 ⟨_, rfl, g'⟩
  · intro it it' x e g
    simp only [ending.Coordinator.begin_delivery_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩

theorem left_short_spec (c : Coordinator) (g p : Usize) (hg : g.val < 4) (hp : p.val < 4) :
    ending.Coordinator.left_short c g p ⦃ _ => True ⦄ := by
  unfold ending.Coordinator.left_short
  refine spec_bind (Pₘ := fun _ => True) ?_ fun l _ => ?_
  · unfold ending.Coordinator.left_short_loop
    refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp [parties]) trivial ?_ ?_
    · intro w it it' x hw e _
      simp only [ending.Coordinator.left_short_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      split_ifs
      · exact (spec_ok _).2 ⟨_, rfl, trivial⟩
      · exact spec_bind (Pₘ := fun _ => True) (by step with has_set_spec) fun _ _ => (spec_ok _).2 ⟨_, rfl, trivial⟩
      all_goals exact (spec_ok _).2 ⟨_, rfl, trivial⟩
    · intro it it' x e _
      simp only [ending.Coordinator.left_short_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, trivial⟩
  step as ⟨y, _⟩
  refine spec_bind (Pₘ := fun _ => True) ?_ fun u _ => ?_
  · cases y
    exacts [(spec_ok _).2 trivial, part_due_spec c p g hp hg]
  split
  · refine spec_bind (Pₘ := fun _ => True) (by step with part_due_spec) fun b _ => ?_
    split_ifs <;> exact (spec_ok _).2 trivial
  · exact (spec_ok _).2 trivial
theorem note_short_goes (h : Goes S B o c) (p : Usize) (hp : p.val < 4) (whole : Bool) :
    ending.Coordinator.note_short c p whole ⦃ c' => Goes S B o c' ∧ ∃ s, c' = { c with ending.short := s } ⦄ := by
  unfold ending.Coordinator.note_short ending.Coordinator.note_short_loop
  refine spec_mono (index_loop _ (fun _ x => ∃ s, x = { c with ending.short := s }) (fun x => ∃ s, x = { c with ending.short := s })
    _ _ _ (by simp [parties]) ⟨_, rfl⟩ ?_ ?_) ?_
  · rintro g it it' _ hg e ⟨s, rfl⟩
    rw [parties] at hg
    simp only [ending.Coordinator.note_short_loop.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun _ => True) (by split; exacts [(spec_ok _).2 trivial, left_short_spec _ g p hg hp]) fun b _ => ?_
    step as ⟨a, back, _, _⟩
    step as ⟨a1, _⟩
    exact ⟨_, rfl, _, rfl⟩
  · intro it it' x e hx
    simp only [ending.Coordinator.note_short_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩
  · rintro _ ⟨s, rfl⟩
    exact ⟨h.of { h.shape with ending := { h.shape.ending with } }, s, rfl⟩

/-- At most n wanted sets, each naming three parties. -/
def Wanted (n : ℕ) (v : alloc.vec.Vec (Usize × Usize × Usize)) : Prop :=
  v.val.length ≤ n ∧ ∀ x ∈ v.val, x.1.val < 4 ∧ x.2.1.val < 4 ∧ x.2.2.val < 4
theorem want_row {a a1 v v1 v2 s s1 a2 a3 a4 a5 v3 a6 a7 b a8 a9 a10 a11 a12 a13 a14 a15 b1 b2 a16 d k k1 v4 v5 a17 a18 a19 a20
    a21 o i b3 i1 v6 s2 k2} (p w : Usize) (hp : p.val < 4) (hw : w.val < 4) {n : ℕ} (hv : Wanted n v5) (hn : n + 4 < 2 ^ 32) :
    ending.Coordinator.want_sets_loop0_loop0 ⟨0#usize, params.PARTIES⟩ a a1 v v1 v2 s s1 a2 a3 a4 a5 v3 a6 a7 b a8 a9 a10 a11 a12
      a13 a14 a15 b1 b2 a16 d k k1 v4 v5 a17 a18 a19 a20 a21 o i b3 i1 v6 s2 k2 p w ⦃ x y => x = k1 ∧ Wanted (n + 4) y ⦄ := by
  have big := usize_big
  unfold ending.Coordinator.want_sets_loop0_loop0
  refine index_loop _ (fun t (x : Circuit × _) => x.1 = k1 ∧ Wanted (n + t) x.2) _ _ _ _ (by simp [parties]) ⟨rfl, hv⟩ ?_ ?_
  · rintro g it it' ⟨x, y⟩ hg e ⟨rfl, hy⟩
    rw [parties] at hg
    have up : Wanted (n + (g.val + 1)) y := ⟨hy.1.trans (by omega), hy.2⟩
    simp only [ending.Coordinator.want_sets_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun z => ∃ u, z = (x, it', u)) ?_ ?_
    · split
      · split
        · split
          · step as ⟨b4, _⟩
            refine spec_bind (Pₘ := fun z => ∃ u, z = (x, u)) (by split <;> step* <;> exact ⟨_, rfl⟩) ?_
            rintro _ ⟨_, rfl⟩
            exact (spec_ok _).2 ⟨_, rfl⟩
          · exact (spec_ok _).2 ⟨_, rfl⟩
        · exact (spec_ok _).2 ⟨_, rfl⟩
      · exact (spec_ok _).2 ⟨_, rfl⟩
    rintro _ ⟨giver, rfl⟩
    simp only [uncurry_apply_pair]
    split
    · step with part_due_spec as ⟨b4⟩
      split
      · exact (spec_ok _).2 ⟨_, rfl, rfl, up⟩
      step with has_set_spec as ⟨b5⟩
      split
      · exact (spec_ok _).2 ⟨_, rfl, rfl, up⟩
      have : y.val.length ≤ n + g.val := hy.1
      step as ⟨v7, e7⟩
      refine ⟨_, rfl, rfl, by simp [e7]; omega, fun z hz => ?_⟩
      simp only [e7, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      exacts [hy.2 z hz, ⟨hg, hp, hw⟩]
    · exact (spec_ok _).2 ⟨_, rfl, rfl, up⟩
  · rintro it it' ⟨x, y⟩ e ⟨rfl, hy⟩
    simp only [ending.Coordinator.want_sets_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa [parties] using hy⟩
theorem want_sets_goes (h : Goes S B o c) (hB : B + 20 < 2 ^ 32) (p : Usize) (hp : p.val < 4) :
    ending.Coordinator.want_sets c p ⦃ c' => Goes S (B + 16) o c' ∧ Leaves c c' ⦄ := by
  unfold ending.Coordinator.want_sets
  refine spec_bind (note_short_goes h p hp false) ?_
  rintro _ ⟨h, s, rfl⟩
  step as ⟨a, _⟩
  refine spec_bind (Pₘ := fun x => x.1 = c.circuit ∧ Wanted (B + 16) x.2) ?_ ?_
  · unfold ending.Coordinator.want_sets_loop0
    refine index_loop _ (fun t (x : Circuit × _) => x.1 = c.circuit ∧ Wanted (B + 4 * t) x.2) _ _ _ _ (by simp [parties])
      ⟨rfl, h.shape.ending.wanted⟩ ?_ ?_
    · rintro w it it' ⟨x, y⟩ hw e ⟨rfl, hy⟩
      rw [parties] at hw
      simp only [ending.Coordinator.want_sets_loop0.body, e, bind_tc_ok]
      refine spec_bind (want_row p w hp hw hy (by omega)) ?_
      rintro ⟨x', y'⟩ ⟨rfl, hy'⟩
      exact (spec_ok _).2 ⟨_, rfl, rfl, by rw [Nat.mul_succ, ← Nat.add_assoc]; exact hy'⟩
    · rintro it it' ⟨x, y⟩ e ⟨rfl, hy⟩
      simp only [ending.Coordinator.want_sets_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa [parties] using hy⟩
  rintro ⟨x, y⟩ ⟨rfl, hy⟩
  have g := h.mono (Nat.le_add_right B 16)
  exact (spec_ok _).2 ⟨g.of { g.shape with ending := { g.shape.ending with wanted := hy } }, .same⟩

/-- A refused delivery is noted and counted. -/
theorem refused (h : Goes S B o c) (hB : B + 20 < 2 ^ 32) (j : Usize) (hj : j.val < 4) (e : Abort) : (do
      let self2 ← Coordinator.keep_refusal c j e
      let i ← Array.index_usize self2.ending.tries j
      let i1 ← i + 1#usize
      let a2 ← Array.update self2.ending.tries j i1
      let i2 ← Array.index_usize a2 j
      let a3 ← Array.update self2.ending.due j (i2 < DELIVERIES)
      ok { self2 with ending := { self2.ending with due := a3, tries := a2 } }) ⦃ c' =>
    Goes S (B + 20) o c' ∧ Leaves c c' ⦄ := by
  have big := usize_big
  refine spec_bind (keep_refusal_spec c j e h.shape.refusals) ?_
  rintro c2 ⟨e2, r2⟩
  have g : Goes S B o c2 := by rw [e2]; exact h.of { h.shape with refusals := r2 }
  step as ⟨i, ei⟩
  have := g.shape.ending.tries i (ei ▸ List.getElem_mem _)
  step as ⟨i1, e1⟩
  step as ⟨a2, ea⟩
  step as ⟨i2, _⟩
  step as ⟨a3, _⟩
  have g' := g.mono (Nat.le_add_right B 20)
  exact ⟨g'.of { g'.shape with ending := { g'.shape.ending with tries := ea ▸ all_set g'.shape.ending.tries (by omega) j } },
    by rw [e2]; exact .same⟩
theorem delivered_spec (s : Shape B c) (hB : B + 20 < 2 ^ 32) (j : Usize) (v) (y : core.result.Result Unit Abort) :
    ending.Coordinator.delivered c j v y ⦃ c' => Shape (B + 20) c' ∧
      if j.val < 4 ∧ c.ending.due.val[j.val]! = true ∧ c.stamps.awaited.val[j.val]! = some v then
        Leaves { c with stamps.awaited := c.stamps.awaited.set j none } c' else c' = c ⦄ := by
  have up := s.mono (Nat.le_add_right B 20)
  unfold ending.Coordinator.delivered
  split
  · exact (spec_ok _).2 ⟨up, (if_neg fun g => by have := parties; scalar_tac).mpr rfl⟩
  have hj : j.val < 4 := by have := parties; scalar_tac
  step as ⟨b, eb⟩
  have due : c.ending.due.val[j.val]! = b := by rw [eb, getElem!_pos]
  split
  swap
  · exact (spec_ok _).2 ⟨up, (if_neg fun g => ‹¬ b = true› (due ▸ g.2.1)).mpr rfl⟩
  refine spec_bind (close_spec c.stamps j hj v) ?_
  rintro ⟨b1, z⟩ ⟨e1, ez⟩
  simp only [uncurry_apply_pair] at e1 ez ⊢
  split
  swap
  · rename_i n
    rw [if_neg n] at ez
    exact (spec_ok _).2 ⟨{ up with }, (if_neg fun g => n (e1.2 g.2.2)).mpr (by rw [ez])⟩
  rename_i n
  rw [if_pos n] at ez
  simp only [hj, due, ‹b = true›, e1.1 n, and_self, if_true, ← ez]
  have g := Goes.start (c := { c with asked := Array.repeat 4#usize none, stamps := z }) { s with asked := all_repeat (by simp) }
  refine spec_bind (Pₘ := fun x => Goes (ShownTo { c with asked := Array.repeat 4#usize none, stamps := z }) (B + 20) { c with asked := Array.repeat 4#usize none, stamps := z } x ∧
       Leaves { c with asked := Array.repeat 4#usize none, stamps := z } x) ?_
    fun c1 ⟨g1, e1⟩ => spec_mono (after_delivery_goes g1) fun _ x => ⟨x.1.shape, ((Leaves.clear rfl).trans e1).trans x.2⟩
  cases y with
  | Ok u =>
    step as ⟨_, back, _, _⟩
    step as ⟨_, back1, _, _⟩
    step as ⟨b2, _⟩
    have g' := g.mono (Nat.le_add_right B 20)
    split
    · exact (spec_ok _).2 ⟨g'.of { g'.shape with ending := { g'.shape.ending with } }, .same⟩
    · have g2 : Goes _ (B + 20) _
          { c with asked := Array.repeat 4#usize none, stamps := z, ending.due := back false, ending.held := back1 true } :=
        g'.of { g'.shape with ending := { g'.shape.ending with } }
      refine spec_mono (note_short_goes g2 j hj true) ?_
      rintro _ ⟨x, s, rfl⟩
      exact ⟨x, .same⟩
  | Err e =>
    cases e
    case Tag =>
      step as ⟨b1, _⟩
      split
      · exact refused g hB j hj _
      · exact spec_mono (want_sets_goes g hB j hj) fun _ x => ⟨x.1.mono (by omega), x.2⟩
    all_goals exact refused g hB j hj _

end Refine.StatelessKeygen.Coord
