import Refine.StatelessKeygen.Proof.Coord.CircuitBase
import Refine.StatelessKeygen.Proof.Coord.Reads3
import Refine.StatelessKeygen.Proof.EngineCheck
/-! # Replies on the products, the check, the openings and the final signatures -/
noncomputable section
namespace Refine.StatelessKeygen.Coord
open Aeneas Aeneas.Std Result ControlFlow Common Rust Classical nunatak_stateless keygen.coordinator Aeneas.Std.WP
open Refine.Stateless (Words64)

variable [Outside] {C : Calls} {S : Certs} {B : ℕ} {o c : Coordinator}

theorem take_commit_goes (law : Laws C) (h : Goes S B o c) (j : Usize) (b s p) (hj : j.val < 4) (hr : GoodReply (.Commit s p)) :
    circuit.Coordinator.take_commit c j b s p ⦃ _ c' => Goes S B o c' ⦄ := by
  unfold circuit.Coordinator.take_commit
  refine spec_bind (Pₘ := fun x => x.1 = c) ?_ ?_
  · split
    · simp
    · step as ⟨s1, e1⟩
      step as ⟨s2, e2⟩
      refine spec_bind (signed_returns law _ _ _ _ _ _ (by simp [e1]) (by simp [e2])) fun _ _ => by simp
  rintro ⟨c1, valid⟩ e
  obtain rfl : c1 = c := e
  simp only [uncurry_apply_pair]
  split
  · step as ⟨v, ev⟩
    have cutv : Cut v.val := by
      rw [ev]; split
      · exact h.shape.circuit.windows _ (mem_get (by simp))
      · exact cut_nil
    step with shaped_spec v.deref j p.deref (fun w hw => le_of_lt (cutv.2 w (by simpa using hw)).1.1.1) as ⟨y, hy⟩
    split
    · rename_i t
      refine spec_bind (massert_spec _ (by simp; scalar_tac)) fun _ _ => ?_
      refine spec_bind (Pₘ := fun x => Goes S B o x ∧ x.circuit = c1.circuit) ?_ fun c2 ⟨g, e⟩ => ?_
      · refine spec_ite (fun _ => ?_) fun _ => ?_
        · step as ⟨x, back, _, eb⟩
          step as ⟨a1, e1⟩
          refine h.of { h.shape with chosen := { h.shape.chosen with signed := ⟨h.shape.chosen.signed.1, ?_⟩ } }
          rw [e1, eb, set_twice]
          exact all_set h.shape.chosen.signed.2 hr.1 _
        · exact (spec_ok _).2 ⟨h, rfl⟩
      refine spec_bind (keep_points_goes g 1#usize j b p (by simp) hj hr.2 fun t' => ?_) fun c3 g3 => then_true (reach_goes g3 j _ hj)
      have := hy t
      rw [e]; simpa [ev, t'] using this
    · exact (spec_ok _).2 h
  · exact (spec_ok _).2 h

theorem levels_returns (ws : Slice engine.Window) (j : Usize) (hl : ws.val.length ≤ 8) (hw : ∀ w ∈ ws.val, w.hi.val ≤ 5635) :
    engine.levels ws j ⦃ r => r.val ≤ 40 ⦄ := by
  have n : claimCount (ws.val.map toWindow) j.val ≤ 2 ^ 30 := by
    rw [claimCount_eq]
    refine (List.sum_le_card_nsmul _ 5635 fun x hx => ?_).trans ?_
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hy).1
      have := hw z hz
      simp only [toWindow]; omega
    · have := List.length_filter_le (fun x : Window => decide (j.val ∈ x.parties)) (ws.val.map toWindow)
      simp only [List.length_map, smul_eq_mul] at this ⊢
      omega
  refine spec_mono (levels_spec ws j n) fun r e => ?_
  have := Nat.clog_le_of_le_pow n
  omega

theorem take_proof_goes (law : Laws C) (h : Goes S B o c) (j : Usize) (p t) (hj : j.val < 4) (hp : GoodProof p) :
    circuit.Coordinator.take_proof c j p t ⦃ _ c' => Goes S B o c' ⦄ := by
  have big := usize_big
  have keep : (do
      let (o1, back) ← Array.index_mut_usize c.circuit.check.proofs j
      let a := back o1
      let a1 ← Array.update a j (some (p, t))
      let self1 ← Coordinator.reach { c with circuit := { c.circuit with check := { c.circuit.check with proofs := a1 } } } j PROVED
      ok (true, self1)) ⦃ _ c' => Goes S B o c' ⦄ := by
    step as ⟨x, back, _, eb⟩
    step as ⟨a1, e1⟩
    refine then_true (reach_goes ?_ j _ hj)
    exact h.of { h.shape with circuit := { h.shape.circuit with check := { h.shape.circuit.check with
      proofs := by rw [e1, eb]; exact all_some h.shape.circuit.check.proofs hp _ _ } } }
  unfold circuit.Coordinator.take_proof
  step as ⟨b⟩
  split
  · step with all_windows_spec c h.shape.circuit.windows as ⟨ws, hl, hw⟩
    step as ⟨x, _⟩
    refine spec_bind (Pₘ := fun _ => True) (by
      rcases x with _ | ⟨y, z⟩ <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default]) fun other _ => ?_
    split
    · exact (spec_ok _).2 h
    refine spec_bind (levels_returns _ j (by simpa using hl) fun w m => (hw w (by simpa using m)).2) fun i1 h1 => ?_
    step as ⟨i2, _⟩
    step as ⟨i3, _⟩
    split
    · exact (spec_ok _).2 h
    step with check_context_spec law c h.shape.circuit as ⟨_, γ, hγ⟩
    step as ⟨_⟩
    split
    · exact keep
    step with sent_by_spec c j hj h.shape.circuit as ⟨v, hv⟩
    step with nu_of_spec j γ ws.deref v.deref hj hγ (fun w m i hi => (hw w (by simpa using m)).1.1.2.2 _ (List.mem_map_of_mem hi))
      (fun x m => (hv x (by simpa using m)).1) as ⟨f, _⟩
    refine spec_bind (Pₘ := fun _ => True) (by simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default]) fun b1 _ => ?_
    step as ⟨_⟩
    split
    · exact then_true (name_goes h j hj)
    · exact keep
  · exact then_true (reach_goes h j _ hj)

theorem take_ends_goes (h : Goes S B o c) (j : Usize) (v t) (hj : j.val < 4) (hv : GoodVector v) :
    circuit.Coordinator.take_ends c j v t ⦃ _ c' => Goes S B o c' ⦄ := by
  have big := usize_big
  unfold circuit.Coordinator.take_ends
  step as ⟨l, hl, _⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, _⟩
  step as ⟨_⟩
  split
  · exact (spec_ok _).2 h
  step as ⟨x, back, _, eb⟩
  step as ⟨a1, e1⟩
  refine spec_bind (given_again_goes (S := S) (B := B) (o := o) ?_ j _ hj (by simp)) fun c1 g => then_true (reach_goes g j _ hj)
  exact h.of { h.shape with circuit := { h.shape.circuit with check := { h.shape.circuit.check with
    ends := by rw [e1, eb]; exact all_some h.shape.circuit.check.ends hv _ _ } } }

theorem take_complain_goes (h : Goes S B o c) (j : Usize) (l : Slice Usize) (hj : j.val < 4) (hl : ∀ x ∈ l.val, x.val < 4) :
    circuit.Coordinator.take_complain c j l ⦃ _ c' => Goes S B o c' ⦄ := by
  unfold circuit.Coordinator.take_complain
  refine spec_bind (Pₘ := fun _ => True) (by simp [core.slice.Slice.is_empty]) fun b _ => ?_
  refine spec_bind (Pₘ := fun x => x.1 = c) ?_ ?_
  · unfold circuit.Coordinator.take_complain_loop0
    refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp) trivial ?_ ?_
    · intro i it it' x hi e _
      simp only [circuit.Coordinator.take_complain_loop0.body, e, bind_tc_ok]
      step as ⟨k, ek⟩
      have := hl k (ek ▸ List.getElem_mem _)
      step* <;> exact ⟨_, rfl⟩
    · intro it it' x e _
      simp only [circuit.Coordinator.take_complain_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  rintro ⟨c1, b⟩ e
  obtain rfl : c1 = c := e
  simp only [uncurry_apply_pair]
  split
  · refine spec_bind (Pₘ := Goes S B o) ?_ fun c2 g => (spec_ok _).2 (g.of { g.shape with })
    unfold circuit.Coordinator.take_complain_loop1
    refine index_loop _ (fun _ x => Goes S B o x) _ _ _ _ (by simp) h ?_ ?_
    · intro i it it' x hi e g
      simp only [circuit.Coordinator.take_complain_loop1.body, e, bind_tc_ok]
      step as ⟨k, ek⟩
      have := hl k (ek ▸ List.getElem_mem _)
      step as ⟨a, back, _, _⟩
      step as ⟨a1, _⟩
      exact ⟨_, rfl, g.of { g.shape with circuit := { g.shape.circuit with check := { g.shape.circuit.check with } } }⟩
    · intro it it' x e g
      simp only [circuit.Coordinator.take_complain_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, g⟩
  · exact (spec_ok _).2 h

theorem take_signature_goes (law : Laws C) (h : Goes S B o c) (j : Usize) (s : alloc.vec.Vec U8) (hj : j.val < 4)
    (hs : s.val.length = 3309) : circuit.Coordinator.take_signature c j s ⦃ _ c' => Goes S B o c' ⦄ := by
  have big := usize_big
  unfold circuit.Coordinator.take_signature
  step as ⟨x, ex⟩
  split
  · exact (spec_ok _).2 h
  rename_i p
  obtain ⟨p1, t⟩ := p
  have hp : GoodProof p1 := h.shape.circuit.check.proofs _ (ex ▸ List.getElem_mem _) _ rfl
  simp only [uncurry_apply_pair]
  refine spec_bind (proof_put_spec p1 _ hp (by simp; omega)) fun b1 l1 => ?_
  replace l1 : b1.val.length ≤ 2449 := by simpa using l1.2
  step with check_context_spec law c h.shape.circuit as ⟨ctx, γ, _⟩
  step as ⟨k0, e0⟩
  step as ⟨s0, es⟩
  step as ⟨k1, _, l2⟩
  refine spec_bind (code_string_spec k1 _ (by simp_all; omega)) fun k2 ⟨_, l3⟩ => ?_
  step as ⟨s2, e2⟩
  refine spec_bind (signed_returns law _ _ _ _ _ _ (by simp [e2]) (by simp_all; omega)) fun b _ => ?_
  step as ⟨_⟩
  split
  · step as ⟨y, back, _, eb⟩
    step as ⟨a1, e1⟩
    exact h.of { h.shape with circuit := { h.shape.circuit with check := { h.shape.circuit.check with
      sigs := by rw [e1, eb]; exact all_some h.shape.circuit.check.sigs hs _ _ } } }
  · exact (spec_ok _).2 h

end Refine.StatelessKeygen.Coord
