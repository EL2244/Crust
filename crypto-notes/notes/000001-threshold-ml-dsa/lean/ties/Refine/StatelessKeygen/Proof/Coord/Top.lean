import Refine.StatelessKeygen.Proof.Coord.CircuitOpen
import Refine.StatelessKeygen.Proof.Coord.Ending
import Refine.StatelessKeygen.Proof.Coord.Reads
import Refine.StatelessKeygen.Proof.Coord.Stored
/-! # A round of the coordinator, and the claim -/
noncomputable section
namespace Refine.StatelessKeygen.Coord
open Aeneas Aeneas.Std Result ControlFlow Common Rust Classical nunatak_stateless keygen.coordinator Aeneas.Std.WP
open Refine.Stateless (Words64 str8)

variable [Outside] {C : Calls} {S : Certs} {B : ℕ} {o c : Coordinator}

theorem settle_goes (law : Laws C) (w : Words64) (h : Goes S B o c) (hB : B + 2 < 2 ^ 32) (idle : Bool) :
    Coordinator.settle c idle ⦃ c' => Goes S (B + 2) o c' ⦄ := by
  unfold Coordinator.settle
  refine spec_bind (list_if_due_spec (S := S) law w h.shape (by omega)) fun c1 g1 => ?_
  replace g1 := h.next g1
  have up := g1.mono (Nat.le_succ _)
  step as ⟨b, hb⟩
  refine spec_ite (fun _ => (spec_ok _).2 up) fun full => ?_
  have ne : c1.chosen.list.val ≠ [] := fun e => full (by simp [hb, e])
  refine spec_ite (fun _ => (spec_ok _).2 (up.of { up.shape with })) fun _ => ?_
  refine spec_bind (open_round_goes law g1 ne _ (by simp)) fun c2 ⟨g2, e2⟩ => ?_
  refine spec_bind (open_round_goes law g2 (e2 ▸ ne) _ (by simp)) fun c3 ⟨g3, _⟩ => ?_
  refine spec_bind (weigh_check_goes g3) fun c4 g4 => ?_
  refine spec_bind (weigh_opening_goes g4 _ (by simp)) fun c5 g5 => ?_
  refine spec_bind (weigh_opening_goes g5 _ (by simp)) fun c6 g6 => ?_
  refine spec_bind (signers_spec _) fun i _ => ?_
  rw [quorum, bind_tc_ok]
  refine spec_ite (fun _ => begin_delivery_goes (g6.mono (Nat.le_succ _))) fun _ => ?_
  refine spec_bind (signers_spec _) fun i _ => ?_
  exact spec_ite (fun _ => mend_windows_goes w g6 (by omega) idle) fun _ => (spec_ok _).2 (g6.mono (Nat.le_succ _))

theorem after_run_goes (law : Laws C) (w : Words64) (h : Goes S B o c) (hB : B + 146 < 2 ^ 32) :
    Coordinator.after_run c ⦃ c' => Goes S (B + 146) o c' ⦄ := by
  unfold Coordinator.after_run
  have g0 : Goes S B o { c with moved := false } := h.of { h.shape with }
  refine spec_bind (weigh_all_goes law w g0 (by omega) _) fun c1 g1 => ?_
  refine spec_bind (weigh_all_goes law w g1 (by omega) _) fun c2 g2 => ?_
  have g3 : Goes S (B + 72 + 72) o { c2 with idle := (¬ c2.moved) } := g2.of { g2.shape with }
  exact settle_goes law w g3 (by omega) _

theorem advance_goes (law : Laws C) (w : Words64) (h : Goes S B o c) (hB : B + 146 < 2 ^ 32) :
    Coordinator.advance c ⦃ c' => Goes S (B + 146) o c' ⦄ := by
  have up := h.mono (Nat.le_add_right B 146)
  unfold Coordinator.advance
  refine spec_bind (Pₘ := fun x => x.1 = c) ?_ ?_
  · unfold Coordinator.advance_loop
    refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp [parties]) trivial ?_ ?_
    · intro i it it' x hi e _
      rw [parties] at hi
      simp only [Coordinator.advance_loop.body, e, bind_tc_ok]
      step* <;> exact ⟨_, rfl⟩
    · intro it it' x e _
      simp only [Coordinator.advance_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  rintro ⟨c1, any⟩ e
  obtain rfl : c1 = c := e
  simp only [uncurry_apply_pair]
  refine spec_ite (fun _ => ?_) fun _ => (spec_ok _).2 up
  refine spec_bind (Pₘ := Goes S (B + 146) o) ?_ fun c2 g => (spec_ok _).2 (g.of { g.shape with asked := all_repeat (by simp) })
  split
  · exact after_run_goes law w h hB
  · exact (spec_ok _).2 up
  · exact spec_mono (after_tags_goes h (by omega)) fun _ g => g.mono (by omega)
  · exact spec_mono (after_repair_hello_goes law w h (by omega)) fun _ g => g.mono (by omega)
  · exact spec_mono (after_repair_items_goes law w h (by omega)) fun _ g => g.mono (by omega)
  · exact spec_mono (after_repair_items_goes law w h (by omega)) fun _ g => g.mono (by omega)
  · exact spec_mono (after_repair_goes law w h (by omega)) fun _ g => g.mono (by omega)
  · exact spec_mono (after_pairs_goes law w h (by omega)) fun _ g => g.mono (by omega)
  · exact (spec_ok _).2 up
  · exact (spec_ok _).2 up

theorem pause_spec (c : Coordinator) : Coordinator.pause c ⦃ c' => c' = { c with stage := c'.stage, paused := c'.paused } ⦄ := by
  unfold Coordinator.pause
  refine spec_bind (status_spec c) fun s _ => ?_
  simp only [Status.Insts.CoreCmpPartialEqStatus.eq, bind_tc_ok]
  exact spec_ite (fun _ => (spec_ok _).2 rfl) fun _ => (spec_ok _).2 rfl
theorem pause_goes (h : Goes S B o c) : Coordinator.pause c ⦃ c' => Goes S B o c' ⦄ :=
  spec_mono (pause_spec c) fun _ e => by rw [e]; exact h.of { h.shape with }

/-- What the requests of a round say of the state that sent them, from the state o at the call. -/
def Sends (C : Calls) (o : Coordinator) (l : alloc.vec.Vec (Usize × alloc.vec.Vec U8)) (c : Coordinator) : Prop :=
  (∀ x ∈ l.val, x.1.val < 4 ∧ c.named.val[x.1.val]! = false ∧ Short x.2.val ∧
    bytes (c.sent.val[x.1.val]!).val = C.names (bytes c.pi.val) x.1.val (bytes x.2.val) ∧
    ∀ r ∈ Request.read (bytes x.2.val), ∀ y ∈ r.certificates, y ∈ c.chosen.certificate.map toCertificate) ∧
  (Stamped C (∃ r : Request, · = r.bytes) o l.val c ∧ c.stamps.awaited = o.stamps.awaited ∧ l.val.length ≤ 4) ∧
  (∀ j < 4, c.asked.val[j]!.isSome ↔ j ∈ l.val.map (·.1.val)) ∧ ∀ r ∈ c.replies.val, r = none
/-- The state after a build: all but the source of stamps goes on from o. -/
def Built (C : Calls) (S : Certs) (B : ℕ) (o : Coordinator) (l : alloc.vec.Vec (Usize × alloc.vec.Vec U8)) (c : Coordinator) : Prop :=
  Goes S B o { c with stamps := o.stamps } ∧ Sends C o l c
theorem build_goes (law : Laws C) (w : Words64) (h : Goes S B o c) (hB : B < 2 ^ 32) (hc : o.stamps.count.val < 2 ^ 30) :
    Coordinator.build c ⦃ l c' => Built C S (B + 1) o l c' ⦄ := by
  obtain ⟨p, k⟩ := Prod.mk.inj h.once.1.2.2.2
  have z := (Prod.mk.inj k).2
  refine spec_mono (build_spec law w hB c h.shape (z ▸ hc)) fun _ g => ⟨z ▸ h.next ⟨{ g.1 with }, g.2.1 S⟩, g.2.2.1, ?_, g.2.2.2.2⟩
  have := g.2.2.2.1
  rw [z, p] at this
  exact this
theorem Built.empty {l} (h : Built C S B o l c) (e : l.val = []) : Goes S B o c := by
  have : c.stamps = o.stamps := Row.same (π := bytes o.pi.val) (e ▸ h.2.2.1.1) h.2.2.1.2.1
  have g := h.1
  rwa [← this] at g
theorem Built.mono {B' l} (h : Built C S B o l c) (hB : B ≤ B') : Built C S B' o l c := ⟨h.1.mono hB, h.2⟩
theorem stage_returns (a b : Stage) : Stage.Insts.CoreCmpPartialEqStage.eq a b ⦃ _ => True ⦄ := by
  simp [Stage.Insts.CoreCmpPartialEqStage.eq]

theorem requests_goes (law : Laws C) (w : Words64) (h : Goes S B o c) (hB : B + 151 < 2 ^ 32) (hc : o.stamps.count.val < 2 ^ 30) :
    Coordinator.requests c ⦃ l c' => Built C S (B + 151) o l c' ⦄ := by
  have big := usize_big
  unfold Coordinator.requests
  refine spec_bind (advance_goes law w h (by omega)) fun c1 g1 => ?_
  have := g1.shape.counts.1
  step as ⟨i, ei⟩
  have g1' : Goes S (B + 147) o { c1 with rounds := i } :=
    have u := g1.mono (show B + 146 ≤ B + 147 by omega)
    u.of { u.shape with counts := ⟨by dsimp only; omega, u.shape.counts.2⟩ }
  refine spec_bind (Pₘ := Goes S (B + 147) o) (spec_ite (fun _ => pause_goes g1') fun _ => (spec_ok _).2 g1') fun c2 g2 => ?_
  refine spec_bind (Pₘ := fun _ => True) (by simp [core.num.Usize.is_multiple_of, UScalar.is_multiple_of]) fun b _ => ?_
  refine spec_bind (Pₘ := fun x => x.2 = c2.circuit) ?_ ?_
  · refine spec_ite (fun _ => spec_bind (signers_spec _) fun _ _ => ?_) fun _ => (spec_ok _).2 rfl
    exact spec_bind (Pₘ := fun _ => True) (spec_ite (fun _ => (spec_ok _).2 trivial) fun _ => (spec_ok _).2 trivial)
      fun _ _ => (spec_ok _).2 rfl
  rintro ⟨a, k⟩ e
  obtain rfl : k = c2.circuit := e
  simp only [uncurry_apply_pair]
  refine spec_bind (build_goes (S := S) (B := B + 147) (o := o) law w (g2.of { g2.shape with }) (by omega) hc) ?_
  rintro ⟨out, c3⟩ g3
  simp only [uncurry_apply_pair] at g3 ⊢
  step as ⟨b1, e1⟩
  have stay : (ok (c3, out) : Result _) ⦃ fun x => Built C S (B + 150) o x.2 x.1 ⦄ := (spec_ok _).2 (g3.mono (by omega))
  refine spec_bind (Pₘ := fun x => Built C S (B + 150) o x.2 x.1) ?_ ?_
  · refine spec_ite (fun none => spec_bind (stage_returns _ _) fun _ _ => ?_) fun _ => stay
    refine spec_ite (fun _ => spec_bind (signers_spec _) fun _ _ => ?_) fun _ => stay
    refine spec_ite (fun _ => spec_bind (mend_windows_goes w (g3.empty (by simpa [e1] using none)) (by omega) _) fun c5 g5 => ?_)
      fun _ => stay
    exact spec_bind (build_goes law w g5 (by omega) hc) fun ⟨_, _⟩ g => (spec_ok _).2 g
  rintro ⟨c4, out1⟩ g4
  simp only [uncurry_apply_pair] at g4 ⊢
  step as ⟨b2, e2⟩
  have stay : (ok (c4, out1) : Result _) ⦃ fun x => Built C S (B + 151) o x.2 x.1 ⦄ := (spec_ok _).2 (g4.mono (by omega))
  refine spec_bind (Pₘ := fun x => Built C S (B + 151) o x.2 x.1) ?_ ?_
  · refine spec_ite (fun none => spec_bind (stage_returns _ _) fun _ _ => ?_) fun _ => stay
    refine spec_ite (fun _ => ?_) fun _ => stay
    have g := g4.empty (by simpa [e2] using none)
    exact spec_bind (build_goes (S := S) (B := B + 150) (o := o) law w (g.of { g.shape with }) (by omega) hc)
      fun ⟨_, _⟩ g => (spec_ok _).2 g
  rintro ⟨c5, out2⟩ g5
  simp only [uncurry_apply_pair] at g5 ⊢
  step as ⟨b3, _⟩
  refine spec_ite (fun _ => spec_bind (pause_spec c5) fun c6 e => (spec_ok _).2 ?_) fun _ => (spec_ok _).2 g5
  rw [e]
  exact ⟨g5.1.of { g5.1.shape with }, g5.2⟩

theorem resume_goes (h : Goes S B o c) : Coordinator.resume c ⦃ _ c' => Goes S B o c' ∧ Leaves c c' ⦄ := by
  unfold Coordinator.resume
  refine spec_bind (Pₘ := fun _ => True) (by
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, Stage.Insts.CoreCmpPartialEqStage.eq]) fun b _ => ?_
  exact spec_ite (fun _ => (spec_ok _).2 ⟨h, .same⟩) fun _ =>
    (spec_ok _).2 ⟨h.of { h.shape with counts := ⟨by simp, h.shape.counts.2⟩ }, .same⟩

theorem of_ok {α : Type} {m : Result α} {P : α → Prop} {x : α} (h : m ⦃ P ⦄) (e : m = ok x) : P x := (spec_ok x).1 (e ▸ h)

/-- A state after n calls has the shape, and has drawn at most four stamps a call. -/
theorem steered_shape (law : Laws C) (w : Words64) {n : ℕ} {c : Coordinator} (h : Steered n c) (hn : n ≤ 2 ^ 20) :
    Shape (2 ^ 13 + 256 * n) c ∧ c.stamps.count.val ≤ 4 * n := by
  have left {c c' : Coordinator} (g : Leaves c c') : c'.stamps.count = c.stamps.count :=
    congrArg (·.2.count) g.2.2.2.2.2.2.1
  induction h with
  | new s e => exact have g := of_ok (new_fresh law w s) e _ rfl; ⟨g.1.mono (by omega), g.2.2.1.2.2.2.2.2.2.1.le⟩
  | takeOver s e => exact have g := of_ok (take_over_opened law w s) e _ rfl; ⟨g.1.mono (by omega), g.2.1.2.2.2.2.2.2.1.le⟩
  | restart s x e => exact have g := of_ok (restart_spec law w s _ x) e _ rfl; ⟨g.1.mono (by omega), g.2.1.2.2.2.2.2.2.1.le⟩
  | requests _ e ih =>
    obtain ⟨s, k⟩ := ih (by omega)
    have g := of_ok (requests_goes law w (.start s) (by omega) (by omega)) e
    have a := g.2.2.1.1.2.1; have b := g.2.2.1.2.2
    exact ⟨Shape.mono { g.1.shape with } (by omega), by omega⟩
  | take _ e ih =>
    obtain ⟨s, k⟩ := ih (by omega)
    have g := of_ok (take_spec law w s _ _) e
    exact ⟨g.1.mono (by omega), by rw [g.2.1]; dsimp only; omega⟩
  | deliveries _ e ih =>
    obtain ⟨s, k⟩ := ih (by omega)
    have g := of_ok (deliveries_spec w law (by omega) _ s (by omega) (by omega)) e
    have a := g.2.1.2.1; have b := g.2.2.2.2
    exact ⟨by rw [g.1]; exact Shape.mono { s with } (by omega), by omega⟩
  | delivered _ e ih =>
    obtain ⟨s, k⟩ := ih (by omega)
    obtain ⟨a, b⟩ := of_ok (delivered_spec s (by omega) _ _ _) e
    refine ⟨a.mono (by omega), ?_⟩
    split at b
    · rw [left b]; dsimp only; omega
    · rw [b]; omega
  | resume _ e ih =>
    obtain ⟨s, k⟩ := ih (by omega)
    have g := of_ok (resume_goes (.start s)) e
    exact ⟨g.1.shape.mono (by omega), by rw [left g.2]; omega⟩
  | repair _ e ih =>
    obtain ⟨s, k⟩ := ih (by omega)
    have g := of_ok (repair_goes (.start s) _) e
    exact ⟨g.1.shape.mono (by omega), by rw [left g.2]; omega⟩

end Refine.StatelessKeygen.Coord

namespace Refine.StatelessKeygen
open Aeneas.Std.WP Coord

theorem coordinates_hold : Coordinates := fun w _ C law => ⟨opens law w, fun n c hn st =>
  have ⟨h, k⟩ := steered_shape law w st hn.le
  have g := Goes.start h
  { requests := spec_mono (requests_goes law w g (by omega) (by omega)) fun _ x =>
      ⟨x.2.1, ⟨x.2.2.1.1, x.2.2.1.2.1⟩, x.2.2.2.1, x.2.2.2.2, x.1.once.1.2.2.1, congrArg Prod.fst x.1.once.1.2.2.2,
        congrArg (·.2.1) x.1.once.1.2.2.2, x.1.once.1.2.1, x.1.once.2⟩
    take := fun j y => spec_mono (take_spec law w h j y) fun _ x => x.2
    complaint := fun j x hj hx =>
      spec_mono (take_complaint_spec (S := fun _ => True) law w h (by omega) j x hj hx) fun _ y => y.2.2
    deliveries := spec_mono (deliveries_spec w law (by omega) c h (by omega) (by omega)) fun _ x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1⟩
    delivered := fun j v y => spec_mono (delivered_spec h (by omega) j v y) fun _ x => x.2
    awaits := awaits_spec c
    others := ⟨spec_mono (resume_goes g) fun _ x => x.2, fun j => spec_mono (repair_goes g j) fun _ x => x.2⟩
    own := fun _ _ _ _ _ y _ s sy e r => by
      have a := (of_ok (restart_spec law w s y.deref (by rwa [Rust.deref_val])) r _ rfl).2.2
      rw [Rust.deref_val] at a
      have b := of_ok (reads_spec law w (by omega) c h).1 e
      exact a.symm.trans b
    reads := reads_spec law w (by omega) c h }⟩

end Refine.StatelessKeygen
