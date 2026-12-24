import Refine.StatelessKeygen.Proof.Coord.Goes
/-! # Keeping points, and dropping a round -/
noncomputable section
namespace Refine.StatelessKeygen.Coord
open Aeneas Aeneas.Std Result ControlFlow Common Rust Classical nunatak_stateless keygen.coordinator Aeneas.Std.WP

variable [Outside] {S : Certs} {B : ℕ} {o c : Coordinator}

theorem has_returns (w : engine.Window) (j : Usize) : engine.Window.has w j ⦃ _ => True ⦄ := by
  unfold engine.Window.has
  step*
theorem member_returns (w : Slice engine.Window) (j : Usize) : member w j ⦃ _ => True ⦄ := by
  unfold member member_loop
  refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp) trivial ?_ ?_
  · intro i it it' x hi e _
    simp only [member_loop.body, e, bind_tc_ok]
    split
    · exact (spec_ok _).2 ⟨_, rfl, trivial⟩
    · step as ⟨y, _⟩
      step with has_returns as ⟨b⟩
      exact ⟨_, rfl⟩
  · intro it it' x e _
    simp only [member_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, trivial⟩
theorem points_due_returns (c : Coordinator) (r j : Usize) (hr : r.val < 2) (hj : j.val < 4) :
    circuit.Coordinator.points_due c r j ⦃ _ => True ⦄ := by
  unfold circuit.Coordinator.points_due
  step as ⟨b, _⟩
  split
  · simp
  · step as ⟨v, _⟩
    step with member_returns as ⟨b⟩
    split <;> step*

theorem get_set {α : Type} [Inhabited α] {n : Usize} (a : Std.Array α n) (i : Usize) (v : α) (k : ℕ) (hi : i.val < n.val) :
    (a.set i v).val[k]! = if k = i.val then v else a.val[k]! := by
  rw [Array.set_val_eq]
  split
  · subst k; simp [hi]
  · rename_i ne; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ne)]

theorem keep_points_spec (h : Shape B c) (r j : Usize) (w : Bool) (p : alloc.vec.Vec (alloc.vec.Vec U32)) (hr : r.val < 2)
    (hj : j.val < 4) (hp : GoodPoints p.val) (hs : w = true → Shaped (c.circuit.windows.val[r.val]!).val j.val p.val) :
    circuit.Coordinator.keep_points c r j w p ⦃ c' => Shape B c' ∧
      c' = { c with moved := c'.moved, circuit := { c.circuit with points := c'.circuit.points } } ⦄ := by
  unfold circuit.Coordinator.keep_points
  split
  · rename_i hw
    step with points_due_returns as ⟨b⟩
    split
    · step as ⟨_, _⟩
      step as ⟨_⟩
      step as ⟨a, back, ea, eb⟩
      step as ⟨x, back1, ex, eb1⟩
      step as ⟨a3, back2, ea3, eb2⟩
      step as ⟨a4, e4⟩
      refine { h with circuit := { h.circuit with points := fun r' hr' j' hj' q hq => ?_ } }
      subst eb eb1 ex ea
      simp only [set_same] at eb2 ea3
      subst eb2 e4 ea3
      dsimp only at hq ⊢
      rw [get_set _ _ _ _ (by simpa using hr)] at hq
      split at hq
      · subst r'
        rw [get_set _ _ _ _ (by simpa using hj)] at hq
        split at hq
        · subst j'; cases hq; exact ⟨hp, hs hw⟩
        · exact h.circuit.points _ hr' _ hj' q (by rwa [getElem!_pos c.circuit.points.val _ (by simpa using hr)])
      · exact h.circuit.points _ hr' _ hj' q hq
    · exact (spec_ok _).2 ⟨h, rfl⟩
  · exact (spec_ok _).2 ⟨h, rfl⟩
theorem keep_points_goes (h : Goes S B o c) (r j : Usize) (w : Bool) (p : alloc.vec.Vec (alloc.vec.Vec U32)) (hr : r.val < 2)
    (hj : j.val < 4) (hp : GoodPoints p.val) (hs : w = true → Shaped (c.circuit.windows.val[r.val]!).val j.val p.val) :
    circuit.Coordinator.keep_points c r j w p ⦃ c' => Goes S B o c' ⦄ :=
  spec_mono (keep_points_spec h.shape r j w p hr hj hp hs) fun _ e =>
    h.of e.1 (by rw [e.2]) (by rw [e.2]) (by rw [e.2]) (by rw [e.2]) (by rw [e.2])
      (by rw [e.2]) (by rw [e.2])

theorem default_array {T : Type} (n : Usize) (inst : core.default.Default T) (d : T) (h : inst.default = ok d) :
    core.default.DefaultArray.default n inst ⦃ a => ∀ x ∈ a.val, x = d ⦄ := by
  simp only [core.default.DefaultArray.default, h, bind_tc_ok, spec_ok]
  exact all_repeat rfl
theorem default_flags (n : Usize) :
    (core.default.DefaultArray n Bool.Insts.CoreDefaultDefault).default = ok (Array.repeat n false) := by
  show core.default.DefaultArray.default n Bool.Insts.CoreDefaultDefault = _
  simp [core.default.DefaultArray.default, core.default.DefaultBool.default]
theorem check_default : Check.Insts.CoreDefaultDefault.default ⦃ k => GoodCheck k ⦄ := by
  unfold Check.Insts.CoreDefaultDefault.default
  refine spec_bind (default_array _ _ none (by rfl)) fun a ha => ?_
  refine spec_bind (default_array _ _ none (by rfl)) fun a1 ha1 => ?_
  refine spec_bind (default_array _ _ (Array.repeat 4#usize false) (default_flags _)) fun a2 _ => ?_
  refine spec_bind (default_array _ _ none (by rfl)) fun a3 ha3 => ?_
  refine spec_bind (default_array _ _ (Array.repeat 3#usize false) (default_flags _)) fun a4 _ => ?_
  simp only [core.default.DefaultBool.default, bind_tc_ok, spec_ok]
  refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_, fun x hx y hy => ?_⟩
  exacts [by simp [ha x hx] at hy, by simp [ha1 x hx] at hy, by simp [ha3 x hx] at hy]

/-- No points are kept for round r. -/
def Bare (c : Coordinator) (r : ℕ) : Prop := ∀ j < 4, (c.circuit.points.val[r]!).val[j]! = none
theorem cut_nil : Cut (alloc.vec.Vec.new engine.Window).val := ⟨by simp, by simp⟩
theorem drop_round_goes (h : Goes S B o c) (r : Usize) (hr : r.val < 2) : circuit.Coordinator.drop_round c r ⦃ c' =>
    Goes S B o c' ∧ Bare c' r.val ∧ ∀ k, Bare c k → Bare c' k ⦄ := by
  unfold circuit.Coordinator.drop_round
  step as ⟨_⟩
  step as ⟨v, back, ev, eb⟩
  step as ⟨a1, e1⟩
  step as ⟨_⟩
  step as ⟨a2, back1, e2, eb1⟩
  step as ⟨a4, e4⟩
  step as ⟨a5, _⟩
  step with check_default as ⟨k, hk⟩
  subst eb eb1 ev e2
  simp only [set_same] at e1 e4
  have none4 (j : ℕ) (hj : j < 4) : (a4.val[r.val]!).val[j]! = none := by
    rw [e4, get_set _ _ _ _ (by simpa using hr), if_pos rfl]
    interval_cases j <;> rfl
  have other (k : ℕ) (ne : k ≠ r.val) : a4.val[k]! = c.circuit.points.val[k]! := by
    rw [e4, get_set _ _ _ _ (by simpa using hr), if_neg ne]
  refine spec_mono (cap_levels_goes (S := S) (B := B) (o := o) ?_ _) ?_
  · refine h.of { h.shape with circuit := { h.shape.circuit with
      windows := e1 ▸ all_set h.shape.circuit.windows cut_nil r, check := hk, points := fun r' hr' j hj q hq => ?_ } }
    dsimp only at hq ⊢
    by_cases e : r' = r.val
    · subst e; rw [none4 j hj] at hq; cases hq
    · rw [other _ e] at hq
      rw [e1, get_set _ _ _ _ (by simpa using hr), if_neg e]
      exact h.shape.circuit.points _ hr' _ hj q hq
  · rintro c' ⟨g, e⟩
    refine ⟨g, fun j hj => by rw [e]; exact none4 j hj, fun k b j hj => ?_⟩
    rw [e]; dsimp only
    by_cases e : k = r.val
    · subst e; exact none4 j hj
    · rw [other _ e]; exact b j hj

/-- New windows for a round of which no points are kept. -/
theorem Goes.windows (h : Goes S B o c) (r : Usize) (hr : r.val < 2) (b : Bare c r.val) {v : alloc.vec.Vec engine.Window}
    (hv : Cut v.val) : GoodCircuit { c.circuit with windows := c.circuit.windows.set r v } :=
  { h.shape.circuit with
    windows := all_set h.shape.circuit.windows hv r
    points := fun r' hr' j hj q hq => by
      dsimp only at hq ⊢
      by_cases e : r' = r.val
      · subst e; rw [b j hj] at hq; cases hq
      · rw [get_set _ _ _ _ (by simpa using hr), if_neg e]
        exact h.shape.circuit.points _ hr' _ hj q hq }

theorem close_requests_goes (h : Goes S B o c) (p : Std.Array Bool 4#usize) : circuit.Coordinator.close_requests c p ⦃ c' =>
    Goes S B o c' ∧ c'.circuit = c.circuit ⦄ := by
  unfold circuit.Coordinator.close_requests circuit.Coordinator.close_requests_loop
  refine index_loop _ (fun _ x => Goes S B o x ∧ x.circuit = c.circuit) _ _ _ c (by simp [parties]) ⟨h, rfl⟩ ?_ ?_
  · intro i it it' x hi e hx
    rw [parties] at hi
    simp only [circuit.Coordinator.close_requests_loop.body, e, bind_tc_ok]
    step as ⟨b, _⟩
    split
    · step as ⟨a, _⟩
      exact ⟨_, rfl, hx.1.of { hx.1.shape with }, hx.2⟩
    · exact (spec_ok _).2 ⟨_, rfl, hx⟩
  · intro it it' x e hx
    simp only [circuit.Coordinator.close_requests_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩

end Refine.StatelessKeygen.Coord
