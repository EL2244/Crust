import Refine.StatelessKeygen.Proof.Coord.CircuitPoints
import Refine.StatelessKeygen.Proof.Coord.Reads4
import Refine.StatelessKeygen.Proof.SeedsMake1
/-! # Cutting, mending and opening the windows -/
noncomputable section
namespace Refine.StatelessKeygen.Coord
open Aeneas Aeneas.Std Result ControlFlow Common Rust Classical nunatak_stateless keygen.coordinator Aeneas.Std.WP
open Refine.Stateless (Words64)

variable [Outside] {C : Calls} {S : Certs} {B : ℕ} {o c : Coordinator}

theorem set_twice {α : Type} {n : Usize} (a : Std.Array α n) (i : Usize) (x v : α) : (a.set i x).set i v = a.set i v := by
  ext1; simp
theorem cut_anew_goes (h : Goes S B o c) (p : Std.Array Bool 4#usize) : circuit.Coordinator.cut_anew c p ⦃ c' => Goes S B o c' ⦄ := by
  unfold circuit.Coordinator.cut_anew
  have loop : circuit.Coordinator.cut_anew_loop ⟨0#usize, params.PARTIES⟩ c.circuit.windows p c.circuit.trusted ⦃ r =>
      c.circuit.trusted = true → r = true ⦄ := by
    unfold circuit.Coordinator.cut_anew_loop
    refine index_loop _ (fun _ x => c.circuit.trusted = true → x = true) _ _ _ _ (by simp [parties]) id ?_ ?_
    · intro i it it' x hi e hx
      rw [parties] at hi
      simp only [circuit.Coordinator.cut_anew_loop.body, e, bind_tc_ok]
      split
      · exact (spec_ok _).2 ⟨_, rfl, fun _ => rfl⟩
      · rename_i nx
        step as ⟨b, _⟩
        split
        · exact (spec_ok _).2 ⟨_, rfl, fun t => absurd (hx t) nx⟩
        · step as ⟨v, _⟩
          step with member_returns as ⟨y⟩
          exact ⟨_, rfl, fun t => absurd (hx t) nx⟩
    · intro it it' x e hx
      simp only [circuit.Coordinator.cut_anew_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hx⟩
  refine spec_bind loop fun out ho => ?_
  refine spec_bind (drop_round_goes h _ (by simp)) fun c1 ⟨g1, b1, _⟩ => ?_
  have two : (if out = true then circuit.Coordinator.drop_round c1 1#usize else ok c1) ⦃ c2 =>
      Goes S B o c2 ∧ Bare c2 0 ∧ (out = true → Bare c2 1) ⦄ := by
    split
    · exact spec_mono (drop_round_goes g1 _ (by simp)) fun c2 ⟨g, b, k⟩ => ⟨g, k 0 b1, fun _ => b⟩
    · rename_i n; exact (spec_ok _).2 ⟨g1, b1, fun t => absurd t n⟩
  refine spec_bind two fun c2 ⟨g2, b0, b2⟩ => ?_
  step as ⟨v, hv⟩
  step as ⟨_⟩
  step as ⟨v1, back, ev, eb⟩
  step as ⟨a1, e1⟩
  subst eb ev
  simp only [set_twice] at e1
  subst e1
  refine spec_bind (close_requests_goes (S := S) (B := B) (o := o) ?_ _) fun c3 ⟨g3, e3⟩ => ?_
  · exact g2.of { g2.shape with circuit := g2.windows 0#usize (by simp) b0 hv }
  split
  · rename_i t
    step as ⟨v2, hv2⟩
    step as ⟨_⟩
    step as ⟨v3, back, ev, eb⟩
    step as ⟨a3, e3'⟩
    subst eb ev
    simp only [set_twice] at e3'
    subst e3'
    have b : Bare c3 (1#usize).val := fun j hj => by rw [e3]; exact b2 (ho t) j hj
    exact g3.of { g3.shape with circuit := { g3.windows _ (by simp) b hv2 with } }
  · exact (spec_ok _).2 g3

theorem count_bool (b : Bool) : lift (UScalar.cast_fromBool .Usize b) ⦃ i => i.val ≤ 1 ⦄ := by
  cases b <;> step*
theorem Goes.repeats (h : Goes S B o c) {i : Usize} (hi : i.val ≤ c.counts.repeats.val + 1) :
    Goes S (B + 1) o { c with counts := { c.counts with repeats := i } } :=
  have g := h.mono (Nat.le_succ B)
  g.of { g.shape with counts := ⟨g.shape.counts.1, g.shape.counts.2.1, hi.trans (Nat.succ_le_succ h.shape.counts.2.2.1),
    g.shape.counts.2.2.2⟩ }

theorem mend_windows_goes (w : Words64) (h : Goes S B o c) (hB : B + 1 < 2 ^ 32) (idle : Bool) :
    circuit.Coordinator.mend_windows c idle ⦃ c' => Goes S (B + 1) o c' ⦄ := by
  have big := usize_big
  have up := h.mono (Nat.le_succ B)
  unfold circuit.Coordinator.mend_windows
  have loop (bad) : circuit.Coordinator.mend_windows_loop ⟨0#usize, params.PARTIES⟩ c idle bad ⦃ _ => True ⦄ := by
    unfold circuit.Coordinator.mend_windows_loop
    refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp [parties]) trivial ?_ ?_
    · intro i it it' x hi e _
      rw [parties] at hi
      simp only [circuit.Coordinator.mend_windows_loop.body, e, bind_tc_ok]
      have one (b : Bool) (r : Usize) (hr : r.val < 2) :
          (if b = true then ok true else circuit.Coordinator.stuck c r i idle) ⦃ _ => True ⦄ := by
        split
        · simp
        · exact stuck_spec c r i idle hr hi
      step as ⟨b, _⟩
      refine spec_bind (one _ _ (by simp)) fun _ _ => ?_
      step as ⟨_, _⟩
      step as ⟨b, _⟩
      refine spec_bind (one _ _ (by simp)) fun _ _ => ?_
      step as ⟨_, _⟩
      exact ⟨_, rfl⟩
    · intro it it' x e _
      simp only [circuit.Coordinator.mend_windows_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, trivial⟩
  refine spec_bind (loop _) fun bad _ => ?_
  step as ⟨b, _⟩
  refine spec_bind (Pₘ := fun x => x.1 = c) (by split <;> step* <;> split <;> step* <;> split <;> step*) ?_
  rintro ⟨c1, whole⟩ rfl
  step as ⟨b1, _⟩
  refine spec_bind (Pₘ := fun _ => True) (by split <;> step*) fun cubes _ => ?_
  have choose (b) := choose_spec c1 b h.shape.misses (by omega) w
  have anew (p) : (do
      let self2 ← circuit.Coordinator.cut_anew c1 p
      let b2 ← Array.index_usize bad 0#usize
      let b3 ← if b2 then ok true else Array.index_usize bad 1#usize
      let i ← lift (UScalar.cast_fromBool .Usize b3)
      let i1 ← self2.counts.repeats + i
      ok { self2 with counts := { self2.counts with repeats := i1 } }) ⦃ c' => Goes S (B + 1) o c' ⦄ := by
    refine spec_bind (cut_anew_goes h p) fun c2 g => ?_
    have := g.shape.counts.2.2.1
    step as ⟨b2, _⟩
    refine spec_bind (Pₘ := fun _ => True) (by split <;> step*) fun b3 _ => ?_
    refine spec_bind (count_bool _) fun i hi => ?_
    step as ⟨i1, e⟩
    exact g.repeats (by omega)
  split
  · refine spec_bind (choose _) fun x _ => ?_
    cases x
    · exact (spec_ok _).2 up
    · exact anew _
  split
  · refine spec_bind (choose _) fun x _ => ?_
    cases x
    · refine spec_bind (choose _) fun x _ => ?_
      cases x
      · exact (spec_ok _).2 up
      · exact anew _
    · refine spec_bind (drop_round_goes h _ (by simp)) fun c2 ⟨g2, b2, _⟩ => ?_
      step as ⟨v, hv⟩
      step as ⟨_⟩
      step as ⟨v1, back, ev, eb⟩
      step as ⟨a1, e1⟩
      subst eb ev
      simp only [set_twice] at e1
      subst e1
      refine spec_bind (close_requests_goes (S := S) (B := B) (o := o) ?_ _) fun c3 ⟨g3, _⟩ => ?_
      · exact g2.of { g2.shape with circuit := g2.windows _ (by simp) b2 hv }
      have := g3.shape.counts.2.2.1
      step as ⟨b2, _⟩
      refine spec_bind (count_bool _) fun i hi => ?_
      step as ⟨i1, e⟩
      exact g3.repeats (by omega)
  · exact (spec_ok _).2 up

end Refine.StatelessKeygen.Coord
