import Refine.StatelessKeygen.Proof.Coord.Reads1
import Refine.StatelessKeygen.Proof.SeedsMake3
/-! # Reads of the coordinator's circuit and ending that call no hash -/
noncomputable section
namespace Refine.StatelessKeygen.Coord
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless keygen.coordinator Aeneas.Std.WP ControlFlow
open Refine.Stateless (Words64 str8 ascii)
variable [Outside]

variable {B : ℕ} (c : Coordinator)

theorem bind_ite {α β : Type} {p : Prop} [Decidable p] (a b : Result α) (k : α → Result β) :
    (if p then a else b) >>= k = if p then a >>= k else b >>= k := by split <;> rfl
theorem skip {α β : Type} {m : Result α} {k : α → Result β} {P : β → Prop} (h : m ⦃ _ => True ⦄) (hk : ∀ x, k x ⦃ P ⦄) :
    (m >>= k) ⦃ P ⦄ := spec_bind h fun x _ => hk x
instance : Decides core.cmp.PartialEqBool := ⟨fun x y => by cases x <;> cases y <;> simp [core.cmp.impls.PartialEqBool.eq],
  fun x y => by cases x <;> cases y <;> simp [core.cmp.impls.PartialEqBool.eq]⟩
theorem stage_eq (a b : Stage) : Stage.Insts.CoreCmpPartialEqStage.eq a b ⦃ _ => True ⦄ := by
  simp [Stage.Insts.CoreCmpPartialEqStage.eq]
@[step] theorem windows_sent_spec (r : Usize) (b : Bool) (h : r.val < 2) : circuit.Coordinator.windows_sent c r b ⦃ v =>
    v.val = if b then (c.circuit.windows.val[r.val]!).val else [] ⦄ := by
  unfold circuit.Coordinator.windows_sent
  step*
  simp_all
@[step] theorem all_windows_spec (h : ∀ v ∈ c.circuit.windows.val, Cut v.val) : circuit.Coordinator.all_windows c ⦃ v =>
    v.val.length ≤ 8 ∧ ∀ w ∈ v.val, (toWindow w).Fits ∧ w.hi.val ≤ 5635 ⦄ := by
  unfold circuit.Coordinator.all_windows
  have := usize_big
  step as ⟨x, ex⟩
  step as ⟨y, ey⟩
  step as ⟨z, ez⟩
  have hx := h x (ex ▸ List.getElem_mem _)
  have hz := h z (ez ▸ List.getElem_mem _)
  have := hx.1; have := hz.1
  refine spec_mono (extend_copy_spec _ y z.deref (by simp [ey]; omega)) fun r e => ?_
  simp only [e, ey, show z.deref.val = z.val by simp, List.length_append, List.mem_append]
  exact ⟨by omega, fun w hw => hw.elim (hx.2 w) (hz.2 w)⟩
@[step] theorem points_due_spec (r j : Usize) (hr : r.val < 2) (hj : j.val < 4) :
    circuit.Coordinator.points_due c r j ⦃ _ => True ⦄ := by
  unfold circuit.Coordinator.points_due
  step*
@[step] theorem certificate_sent_spec : circuit.Coordinator.certificate_sent c ⦃ x =>
    ∀ y ∈ x, y ∈ c.chosen.certificate ⦄ := by
  unfold circuit.Coordinator.certificate_sent
  haveI : Copies (core.core.clone.CloneBox keygen.seeds.Certificate.Insts.CoreCloneClone) := ⟨fun x => by simp [core.alloc.boxed.CloneBox.clone]⟩
  simp only [commits, bind_tc_ok]
  step*
@[step] theorem paired_spec (a b : Usize) (x : Bool) (ha : a.val < 4) (hb : b.val < 4) :
    circuit.Coordinator.paired c a b x ⦃ _ => True ⦄ := by
  unfold circuit.Coordinator.paired
  simp only [bind_ite]
  step*
@[step] theorem waits_spec (j : Usize) (hj : j.val < 4) : circuit.Coordinator.waits c j ⦃ _ => True ⦄ := by
  unfold circuit.Coordinator.waits circuit.Coordinator.waits_loop
  refine returns _ _ _ _ four_le (fun k it it' s hi e => ?_) fun it it' s e => ?_
  · have hi := lt_four hi
    simp only [circuit.Coordinator.waits_loop.body, e, bind_tc_ok]
    step*
  · simp only [circuit.Coordinator.waits_loop.body, e, bind_tc_ok]
    step*
@[step] theorem prover_spec (j : Usize) : circuit.Coordinator.prover c j ⦃ _ => True ⦄ := by
  unfold circuit.Coordinator.prover
  step*
@[step] theorem all_proofs_spec : circuit.Coordinator.all_proofs c ⦃ _ => True ⦄ := by
  unfold circuit.Coordinator.all_proofs circuit.Coordinator.all_proofs_loop
  step
  refine skip (by step*) fun _ => ?_
  refine returns _ _ _ _ four_le (fun k it it' s hi e => ?_) fun it it' s e => ?_
  · have hi := lt_four hi
    simp only [circuit.Coordinator.all_proofs_loop.body, e, bind_tc_ok]
    step*
  · simp only [circuit.Coordinator.all_proofs_loop.body, e, bind_tc_ok]
    step*
@[step] theorem signature_due_spec (j : Usize) (hj : j.val < 4) : circuit.Coordinator.signature_due c j ⦃ _ => True ⦄ := by
  unfold circuit.Coordinator.signature_due circuit.Coordinator.signature_due_loop
  refine skip ?_ fun ⟨_, _⟩ => by step*
  refine returns _ _ _ _ four_le (fun k it it' s hi e => ?_) fun it it' s e => ?_
  · have hi := lt_four hi
    simp only [circuit.Coordinator.signature_due_loop.body, e, bind_tc_ok]
    step*
  · simp only [circuit.Coordinator.signature_due_loop.body, e, bind_tc_ok]
    step*
@[step] theorem held_up_spec (j : Usize) (hj : j.val < 4) : circuit.Coordinator.held_up c j ⦃ _ => True ⦄ := by
  unfold circuit.Coordinator.held_up
  step*
@[step] theorem sent_by_spec (j : Usize) (hj : j.val < 4) (h : GoodCircuit c.circuit) :
    circuit.Coordinator.sent_by c j ⦃ v => ∀ x ∈ v.val, GoodVector x ⦄ := by
  unfold circuit.Coordinator.sent_by circuit.Coordinator.sent_by_loop0
  have := usize_big
  have none : GoodVector (alloc.vec.Vec.new U32) := by simp [GoodVector, Low]
  refine turns _ (fun k v => v.val.length ≤ 4 * k ∧ ∀ x ∈ v.val, GoodVector x) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro r it it' v hr e hv
    have hr : r.val < 2 := by simpa using hr
    simp only [circuit.Coordinator.sent_by_loop0.body, circuit.Coordinator.sent_by_loop0_loop0, e, bind_tc_ok]
    step as ⟨ws, ews⟩
    have n4 := (h.windows ws (ews ▸ List.getElem_mem _)).1
    have hp := h.points r.val hr j.val hj
    refine spec_bind (Pₘ := fun u => u.val.length ≤ 4 * r.val + 4 ∧ ∀ x ∈ u.val, GoodVector x) ?_ fun u hu => by
      step*
    refine turns _ (fun k (y : alloc.vec.Vec (alloc.vec.Vec U32) × Usize) => y.1.val.length ≤ 4 * r.val + k ∧
      ∀ x ∈ y.1.val, GoodVector x) _ _ _ _ (by simp) (by simpa using hv) ?_ ?_
    · rintro k it it' ⟨u, n⟩ hk e hu
      have hk : k.val < ws.val.length := by simpa using hk
      dsimp only at hu
      simp only [circuit.Coordinator.sent_by_loop0_loop0.body, e, bind_tc_ok]
      step as ⟨a, ea⟩
      step as ⟨o, eo⟩
      rw [getElem!_pos c.circuit.points.val _ (by simpa using hr), ← ea, getElem!_pos a.val _ (by simpa using hj), ← eo] at hp
      cases o
      · step*; grind
      · have := (hp _ rfl).1.2
        step* <;> grind
    · rintro it it' ⟨u, n⟩ e hu
      simp only [circuit.Coordinator.sent_by_loop0_loop0.body, e, bind_tc_ok]
      step*
  · intro it it' v e hv
    simp only [circuit.Coordinator.sent_by_loop0.body, e, bind_tc_ok]
    step*
@[step] theorem provers_spec : circuit.Coordinator.provers c ⦃ v => v.val.length ≤ 4 ∧ ∀ x ∈ v.val, x.val < 4 ⦄ := by
  unfold circuit.Coordinator.provers circuit.Coordinator.provers_loop
  have := usize_big
  refine turns _ (fun k v => v.val.length ≤ k ∧ ∀ x ∈ v.val, x.val < 4) _ _ _ _ four_le (by simp) ?_ ?_
  · intro k it it' v hk e hv
    have hk := lt_four hk
    simp only [circuit.Coordinator.provers_loop.body, e, bind_tc_ok]
    step* <;> grind
  · intro it it' v e hv
    simp only [circuit.Coordinator.provers_loop.body, e, bind_tc_ok]
    step*
    exact ⟨parties ▸ hv.1, hv.2⟩
@[step] theorem replies_spec (h : GoodCircuit c.circuit) : circuit.Coordinator.replies c ⦃ v => GoodReplies v.val ⦄ := by
  unfold circuit.Coordinator.replies
  have := h.opened
  step*
  have e : ∀ s : Slice (alloc.vec.Vec U32), (alloc.slice.Slice.into_vec s).val = s.val := fun _ => rfl
  simp_all [GoodReplies, Array.make]
@[step] theorem part_due_spec (i j : Usize) (hi : i.val < 4) (hj : j.val < 4) :
    ending.Coordinator.part_due c i j ⦃ _ => True ⦄ := by
  unfold ending.Coordinator.part_due
  step*
@[step] theorem has_set_spec (g p w : Usize) : ending.Coordinator.has_set c g p w ⦃ _ => True ⦄ := by
  unfold ending.Coordinator.has_set ending.Coordinator.has_set_loop
  refine returns _ _ _ _ (by simp) (fun k it it' s hi e => ?_) fun it it' s e => ?_
  · have hi : k.val < c.ending.given.val.length := by simpa using hi
    simp only [ending.Coordinator.has_set_loop.body, e, bind_tc_ok]
    step*
  · simp only [ending.Coordinator.has_set_loop.body, e, bind_tc_ok]
    step*
@[step] theorem tags_ask_spec (j : Usize) (h : GoodEnding B c.ending) :
    ending.Coordinator.tags_ask c j ⦃ a => ∀ x ∈ a, GoodAsk x ⦄ := by
  unfold ending.Coordinator.tags_ask ending.Coordinator.tags_ask_loop
  refine turns _ (fun _ a => ∀ x ∈ a, GoodAsk x) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' v hk e hv
    have hk : k.val < c.ending.wanted.val.length := by simpa using hk
    have := h.wanted.2 _ (List.getElem_mem hk)
    simp only [ending.Coordinator.tags_ask_loop.body, e, bind_tc_ok]
    step as ⟨g, p, w, ex⟩
    rw [← ex] at this
    step*
    rintro x ⟨⟩
    exact this.2
  · intro it it' v e hv
    simp only [ending.Coordinator.tags_ask_loop.body, e, bind_tc_ok]
    step*
@[step] theorem repair_due_spec (j : Usize) : ending.Coordinator.repair_due c j ⦃ _ => True ⦄ := by
  unfold ending.Coordinator.repair_due ending.Coordinator.repair_due_loop
  have := parties
  refine Check.choose (fun _ => by simp) fun _ => ?_
  step
  refine Check.choose (fun _ => by simp) fun _ => ?_
  refine skip ?_ fun ⟨_, _⟩ => by
    step*
    all_goals repeat' (rw [bind_ite]; step*)
  refine returns _ _ _ _ four_le ?_ ?_
  · rintro k it it' ⟨x, y, z⟩ hi e
    have hi := lt_four hi
    simp only [ending.Coordinator.repair_due_loop.body, e, bind_tc_ok, bind_ite]
    step*
    all_goals repeat' (rw [bind_ite]; step*)
  · rintro it it' ⟨x, y, z⟩ e
    simp only [ending.Coordinator.repair_due_loop.body, e, bind_tc_ok]
    step*
@[step] theorem owes_repair_spec (j : Usize) : ending.Coordinator.owes_repair c j ⦃ _ => True ⦄ := by
  unfold ending.Coordinator.owes_repair
  step
  simp

end Refine.StatelessKeygen.Coord
