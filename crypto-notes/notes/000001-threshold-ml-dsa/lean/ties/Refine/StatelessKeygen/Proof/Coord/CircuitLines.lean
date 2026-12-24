import Refine.StatelessKeygen.Proof.Coord.CircuitBase
import Refine.StatelessKeygen.Proof.EngineCheck
/-! # Lines through vectors: the check and the openings -/
noncomputable section
namespace Refine.StatelessKeygen.Coord
open Aeneas Aeneas.Std Result ControlFlow Common Rust Classical nunatak_stateless keygen.coordinator Aeneas.Std.WP
open Refine.Stateless (Words64)

variable [Outside] {C : Calls} {S : Certs} {B : ℕ} {o c : Coordinator}

theorem name_off_line_goes (h : Goes S B o c) (v : Std.Array (Option (alloc.vec.Vec U32)) 4#usize) (hv : LowVectors v) :
    circuit.Coordinator.name_off_line c v ⦃ r c' => Goes S B o c' ∧ ∀ p ∈ r, ∀ x ∈ p.1.val, x.val < 4 ⦄ := by
  unfold circuit.Coordinator.name_off_line
  refine spec_bind (fit_spec v hv) fun found hf => ?_
  replace hf := hf.2
  rcases found with _ | ⟨pair, met⟩
  · exact (spec_ok _).2 ⟨h, by simp⟩
  simp only [uncurry_apply_pair]
  refine spec_bind (Pₘ := Goes S B o) ?_ fun c1 g => (spec_ok _).2 ⟨g, ?_⟩
  · unfold circuit.Coordinator.name_off_line_loop
    refine index_loop _ (fun _ x => Goes S B o x) _ _ _ _ (by simp [parties]) h ?_ ?_
    · intro i it it' x hi e g
      rw [parties] at hi
      simp only [circuit.Coordinator.name_off_line_loop.body, e, bind_tc_ok]
      step as ⟨y, _⟩
      refine spec_ite (fun _ => ?_) fun _ => ?_
      · step as ⟨b, _⟩
        split
        · exact (spec_ok _).2 ⟨_, rfl, g⟩
        · exact spec_bind (name_goes g i hi) fun _ g' => (spec_ok _).2 ⟨_, rfl, g'⟩
      · exact (spec_ok _).2 ⟨_, rfl, g⟩
    · intro it it' x e g
      simp only [circuit.Coordinator.name_off_line_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, g⟩
  · rintro _ ⟨⟩ x hx
    obtain ⟨h1, h2, -⟩ := hf _ rfl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have two : i < 2 := by simpa using hi
    rw [← getElem!_pos _ i hi]
    interval_cases i
    exacts [h1.trans h2, h2]

theorem weigh_check_goes (h : Goes S B o c) : circuit.Coordinator.weigh_check c ⦃ c' => Goes S B o c' ⦄ := by
  unfold circuit.Coordinator.weigh_check
  step with values_of_spec _ h.shape.circuit.check.ends as ⟨v, hv⟩
  have low : LowVectors v := fun x m => (hv x m).1
  refine spec_bind (name_off_line_goes h v low) ?_
  rintro ⟨r, c1⟩ ⟨g, -⟩
  simp only [uncurry_apply_pair]
  split
  · exact (spec_ok _).2 g
  split
  · exact (spec_ok _).2 g
  step as ⟨pv, _, hp⟩
  step with failed_spec pv.deref v (by simpa using hp) low as ⟨y, _, hy⟩
  split
  · exact (spec_ok _).2 g
  rename_i bad
  step as ⟨b, _⟩
  split
  · exact (spec_ok _).2 (g.of { g.shape with circuit := { g.shape.circuit with check := { g.shape.circuit.check with } } })
  refine spec_bind (Pₘ := Goes S B o) ?_ fun c2 g2 => ?_
  · unfold circuit.Coordinator.weigh_check_loop
    refine index_loop _ (fun _ x => Goes S B o x) _ _ _ _ (by simp) g ?_ ?_
    · intro i it it' x hi e gx
      simp only [circuit.Coordinator.weigh_check_loop.body, e, bind_tc_ok]
      step as ⟨k, ek⟩
      exact spec_bind (name_goes gx k ((hy _ rfl).2 k (ek ▸ List.getElem_mem _))) fun _ g' => (spec_ok _).2 ⟨_, rfl, g'⟩
    · intro it it' x e gx
      simp only [circuit.Coordinator.weigh_check_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, gx⟩
  step with check_default as ⟨k, hk⟩
  refine spec_mono (cap_levels_goes (S := S) (B := B) (o := o) ?_ _) fun _ x => x.1
  exact g2.of { g2.shape with circuit := { g2.shape.circuit with check := hk } }

theorem take_vector_goes (h : Goes S B o c) (j s : Usize) (v t) (hj : j.val < 4) (hs : s.val < 2) (hv : GoodVector v) :
    circuit.Coordinator.take_vector c j s v t ⦃ _ c' => Goes S B o c' ⦄ := by
  have big := usize_big
  have keep : (do
      let i1 ← 1#usize + s
      let self1 ← circuit.Coordinator.given_again c j i1
      massert ((¬ (s = 0#usize)) || (j < 4#usize))
      if s = 0#usize then
        let (o, back) ← Array.index_mut_usize self1.circuit.cubes j
        let a := back o
        let a1 ← Array.update a j (some (v, t))
        let self2 ← Coordinator.reach { self1 with circuit := { self1.circuit with cubes := a1 } } j CUBED
        ok (true, self2)
      else
        massert (j < 4#usize)
        let (o, back) ← Array.index_mut_usize self1.circuit.tees j
        let a := back o
        let a1 ← Array.update a j (some (v, t))
        let self2 ← Coordinator.reach { self1 with circuit := { self1.circuit with tees := a1 } } j KEYED
        ok (true, self2)) ⦃ _ c' => Goes S B o c' ⦄ := by
    step as ⟨i1, e1⟩
    refine spec_bind (given_again_goes h j i1 hj (by scalar_tac)) fun c1 g => ?_
    step as ⟨_⟩
    split
    · step as ⟨x, back, _, eb⟩
      step as ⟨a1, ea⟩
      refine then_true (reach_goes ?_ j _ hj)
      exact g.of { g.shape with circuit := { g.shape.circuit with
        vectors := ⟨by rw [ea, eb]; exact all_some g.shape.circuit.vectors.1 hv _ _, g.shape.circuit.vectors.2⟩ } }
    · step as ⟨_⟩
      step as ⟨x, back, _, eb⟩
      step as ⟨a1, ea⟩
      refine then_true (reach_goes ?_ j _ hj)
      exact g.of { g.shape with circuit := { g.shape.circuit with
        vectors := ⟨g.shape.circuit.vectors.1, by rw [ea, eb]; exact all_some g.shape.circuit.vectors.2 hv _ _⟩ } }
  unfold circuit.Coordinator.take_vector
  refine spec_bind (Pₘ := fun _ => True) (by split <;> [(simp only [values_eq, rho_values_eq]; step*); simp]) fun n _ => ?_
  dsimp only
  split
  · exact (spec_ok _).2 h
  refine spec_bind (Pₘ := fun _ => True) (by split <;> step*) fun kept _ => ?_
  refine spec_bind (Pₘ := fun _ => True) (by rcases kept with _ | ⟨y, z⟩ <;> simp) fun other _ => ?_
  split
  · step as ⟨a, _⟩
    step as ⟨b, _⟩
    split
    · exact then_true (name_goes h j hj)
    · exact keep
  · exact keep

theorem whole_slice (x : alloc.vec.Vec U32) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U32) x () ⦃ s => s.val = x.val ⦄ := by
  simp [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice.index]
  rfl
theorem weigh_opening_goes (h : Goes S B o c) (s : Usize) (hs : s.val < 2) :
    circuit.Coordinator.weigh_opening c s ⦃ c' => Goes S B o c' ⦄ := by
  unfold circuit.Coordinator.weigh_opening
  refine spec_bind (Pₘ := fun v => ∀ x, some x ∈ v.val → GoodVector x) ?_ fun v hv => ?_
  · split
    exacts [values_of_spec _ h.shape.circuit.vectors.1, values_of_spec _ h.shape.circuit.vectors.2]
  refine spec_bind (name_off_line_goes h v fun x m => (hv x m).1) ?_
  rintro ⟨r, c1⟩ ⟨g, hr⟩
  simp only [uncurry_apply_pair]
  split
  · exact (spec_ok _).2 g
  rename_i found
  obtain ⟨pair, met⟩ := found
  have hp := hr _ rfl
  step as ⟨_, back, _, _⟩
  step as ⟨i, ei⟩
  have hi : i.val < 4 := hp i (ei ▸ List.getElem_mem _)
  step as ⟨o1, e1⟩
  step as ⟨k, ek⟩
  have hk : k.val < 4 := hp k (ek ▸ List.getElem_mem _)
  step as ⟨o2, e2⟩
  have same : Goes S B o { c1 with circuit := { c1.circuit with on_line := back met } } :=
    g.of { g.shape with circuit := { g.shape.circuit with } }
  split
  · exact (spec_ok _).2 same
  rename_i x
  split
  · exact (spec_ok _).2 same
  rename_i y
  have gx := hv x (e1 ▸ List.getElem_mem _)
  have gy := hv y (e2 ▸ List.getElem_mem _)
  step as ⟨s0, es0⟩
  refine spec_bind (whole_slice x) fun s1 es1 => ?_
  refine spec_bind (whole_slice y) fun s2 es2 => ?_
  step as ⟨s3, es3⟩
  have ep : s0.val = [i, k] := by
    rw [es0, ei, ek]; simp only [Array.val_to_slice]
    exact List.ext_getElem (by simp) fun n h1 h2 => by
      have : n < 2 := by simpa using h2
      interval_cases n <;> rfl
  step with interpolate_two s0 s3 0#u32 i k s1 s2 ep (by simp [es3]) hi hk (by simpa [es1] using gx.1) (by simpa [es2] using gy.1)
    (by simp [q]) as ⟨z, lz, _, nz⟩
  have gz : GoodVector z := ⟨lz, by have := gx.2; rw [es1] at nz; omega⟩
  split
  · exact (spec_ok _).2 (g.of { g.shape with circuit := { g.shape.circuit with
      opened := ⟨g.shape.circuit.opened.1, gz, g.shape.circuit.opened.2.2⟩ } })
  · exact (spec_ok _).2 (g.of { g.shape with circuit := { g.shape.circuit with
      opened := ⟨g.shape.circuit.opened.1, g.shape.circuit.opened.2.1, gz⟩ } })

end Refine.StatelessKeygen.Coord
