import Refine.StatelessKeygen.Proof.Coord.ListsItems
import Refine.StatelessKeygen.Proof.Coord.CircuitPoints
/-! # Accepts, complaints, missing bytes and forwards at the coordinator -/
noncomputable section
namespace Refine.StatelessKeygen.Coord
open Aeneas Aeneas.Std Result ControlFlow Common Rust Classical nunatak_stateless keygen.coordinator Aeneas.Std.WP
open Refine.Stateless (Words64)

/-- keep_loop for a loop that also carries a flag. -/
theorem keep_flag_loop {T β : Type} (body : Span × Bool × alloc.vec.Vec T → Result (ControlFlow (Span × Bool × alloc.vec.Vec T) β))
    (P : T → Prop) (fin : Bool → alloc.vec.Vec T → β) (n : Usize) (d : Bool)
    (hs : ∀ (i : Usize) it it' b (o : alloc.vec.Vec T), i.val < n.val → nextOf it = ok (some i, it') → o.val.length ≤ i.val →
      body (it, b, o) ⦃ r => r = cont (it', b, o) ∨ ∃ x o', P x ∧ o'.val = o.val ++ [x] ∧ r = cont (it', b, o') ⦄)
    (hd : ∀ it it' b o, nextOf it = ok (none, it') → body (it, b, o) ⦃ r => r = done (fin b o) ⦄) :
    loop body (⟨0#usize, n⟩, d, alloc.vec.Vec.new T) ⦃ r => ∃ b o, r = fin b o ∧ o.val.length ≤ n.val ∧ ∀ x ∈ o.val, P x ⦄ := by
  refine index_loop body (fun k s => s.2.val.length ≤ k ∧ ∀ x ∈ s.2.val, P x) _ _ n _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨b, o⟩ hi e ⟨h1, h2⟩
    refine spec_mono (hs i it it' b o hi e h1) ?_
    rintro r (rfl | ⟨x, o', px, eo, rfl⟩)
    · exact ⟨_, rfl, Nat.le_succ_of_le h1, h2⟩
    · exact ⟨_, rfl, by simpa [eo] using h1, by simp only [eo, List.mem_append, List.mem_singleton]; rintro y (m | rfl); exacts [h2 y m, px]⟩
  · rintro it it' ⟨b, o⟩ e h
    exact spec_mono (hd it it' b o e) fun r er => ⟨_, er, b, o, rfl, h⟩
/-- Its turn that appends x. -/
theorem kept_flag {T β : Type} {P : T → Prop} {x : T} (hx : P x) (b : Bool) (o : alloc.vec.Vec T) {n i : Usize}
    (ho : o.val.length ≤ i.val) (hi : i.val < n.val) (it' : Span) :
    (do let o' ← o.push x; ok (cont (it', b, o') : ControlFlow _ β)) ⦃ r =>
      r = cont (it', b, o) ∨ ∃ x o', P x ∧ o'.val = o.val ++ [x] ∧ r = cont (it', b, o') ⦄ := by
  step as ⟨o', e⟩
  exact .inr ⟨x, o', hx, e, rfl⟩

variable [Outside] {C : Calls} (law : Laws C) (w : Words64) {B : ℕ} {S : keygen.seeds.Certificate → Prop} {c : Coordinator}
include law w

theorem take_accept_spec (h : Shape B c) (hB : B < 2 ^ 32) (j : Usize) (b s p) (hj : j.val < 4) (hr : GoodReply (.Accept s p)) :
    lists.Coordinator.take_accept c j b s p ⦃ _ c' => Shape B c' ∧ Once S c c' ⦄ := by
  unfold lists.Coordinator.take_accept
  step as ⟨s, es⟩
  step as ⟨s1, es1⟩
  refine spec_bind (signed_spec (E := ⟨C, _, _⟩) law _ _ _ _ _ _ rfl rfl (by simp [es]) (by simp [es1])) fun b0 _ => ?_
  split
  swap
  · exact (spec_ok _).2 ⟨h, Once.refl _ _⟩
  step as ⟨v, ev⟩
  have cut : Cut (c.circuit.windows.val[0]!).val := h.circuit.windows _ (mem_get (by simp))
  refine spec_bind (shaped_spec _ _ _ fun x hx => ?_) fun b1 hb1 => ?_
  · simp only [deref_val, ev] at hx
    split at hx
    · exact (cut.2 x hx).1.1.1.le
    · simp at hx
  step as ⟨_⟩
  split
  swap
  · exact (spec_ok _).2 ⟨h, Once.refl _ _⟩
  rename_i yes
  step as ⟨o, back, eo, eb⟩
  step as ⟨a1, ea⟩
  have ga : GoodSigned a1 := by
    rw [ea, eb]; exact all_set (all_set h.chosen.signed.1 (all_at h.chosen.signed.1 eo) j) (by rintro _ ⟨⟩; exact hr.1) j
  refine spec_bind (keep_points_spec (B := B) ?_ 0#usize j b p (by simp) hj hr.2 fun hb => ?_) ?_
  · exact { h with chosen := { h.chosen with signed := ⟨ga, h.chosen.signed.2⟩ } }
  · simpa [ev, hb] using hb1 yes
  rintro x1 ⟨h1, e1⟩
  step as ⟨x2, e2⟩
  step as ⟨x3, e3⟩
  rw [e3, e2]
  exact ⟨{ h1 with
    dealt := { h1.dealt with }, chosen := { h1.chosen with }, circuit := { h1.circuit with check := { h1.circuit.check with } } },
    by rw [e1]; exact Once.of_eq rfl rfl rfl rfl rfl⟩
theorem take_complaint_spec (h : Shape B c) (hB : B + 1 < 2 ^ 32) (j : Usize) (x) (hj : j.val < 4) (hx : GoodComplaint x) :
    lists.Coordinator.take_complaint c j x ⦃ b c' => Shape (B + 1) c' ∧ Once S c c' ∧
      (b = true ↔ ∃ h ∈ c.dealt.hellos.val[j.val]!, x.by = j ∧
        Setting.Proves ⟨C, owned c.ids.val, bytes c.pi.val⟩ (toHello h) (toList c.chosen.list) (toComplaint x)) ∧
      c'.named.val = if b then c.named.val.set x.accused.val true else c.named.val ⦄ := by
  have big := usize_big
  have h' := h.mono (Nat.le_succ B)
  have := h.counts.2.2.2
  have ha : x.accused.val < 4 := hx.2.1
  unfold lists.Coordinator.take_complaint lists.Coordinator.take_complaint_loop0 lists.Coordinator.take_complaint_loop1
  step as ⟨n, en⟩
  have h1 : Shape (B + 1) { c with counts := { c.counts with complaints := n } } :=
    { h' with counts := ⟨h'.counts.1, h'.counts.2.1, h'.counts.2.2.1, by dsimp only; omega⟩ }
  refine spec_bind (proves_spec law _ j x hj hx h1.dealt h1.chosen.list) fun b hb => ?_
  split
  swap
  · rename_i no
    exact (spec_ok _).2 ⟨h1, Once.of_eq rfl rfl rfl rfl rfl, ⟨nofun, fun y => absurd (hb.2 y) no⟩, rfl⟩
  rename_i yes
  step as ⟨y, ey, ny⟩
  have hy : Shape (B + 1) y := by rw [ey]; exact { h1 with }
  have oy : Once S c y := .of_named (by rw [ey]) (by rw [ey]) (by rw [ey]) (by rw [ey]) (.of_set ny (by rw [ey]) (by rw [ey]))
  refine spec_bind (Pₘ := fun _ => True) (by split <;> step*) fun b1 _ => ?_
  have g : Grid (B + 1) y.dealt.items := hy.dealt.items
  obtain ⟨a, v, ea, ev, cv⟩ := cell_eq g _ _ ha hj
  simp only [ea, ev, bind_tc_ok]
  refine spec_bind (keep_flag_loop _ GoodDeal Prod.mk v.len _ ?_ ?_) ?_
  · intro k it it' d o hk e ho
    obtain ⟨⟨z1, z2⟩, mz, ez⟩ := vec_eq v k hk
    simp only [lists.Coordinator.take_complaint_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, ea, ev, ez, builtin_copy,
      core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, item_eq]
    cases d
    · exact kept_flag (cv.2 _ mz) _ o ho hk it'
    rw [if_pos rfl]
    split
    · exact kept_flag (cv.2 _ mz) _ o ho hk it'
    · exact (spec_ok _).2 (.inl rfl)
  · intro it it' d o e
    simp [lists.Coordinator.take_complaint_loop0.body, e]
  rintro _ ⟨d, o, rfl, ho, po⟩
  simp only [Std.uncurry_apply_pair]
  step as ⟨_⟩
  refine set_cell g _ _ ha hj (v := o) ⟨len_le ho cv.1, po⟩ _ fun a5 back2 g8 => ?_
  obtain ⟨v2, e2, hv2⟩ := spec_imp_exists (Array.index_usize_spec y.chosen.forwards j (by simpa using hj))
  have c2 := all_at hy.chosen.forwards hv2
  simp only [e2, bind_tc_ok]
  refine spec_bind (keep_flag_loop _ (fun f => (toForward f).Fits) (fun _ o => o) v2.len _ ?_ ?_) ?_
  · intro k it it' d o hk e ho
    obtain ⟨z, mz, ez⟩ := vec_eq v2 k hk
    simp only [lists.Coordinator.take_complaint_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, e2, ez, forward_copy,
      core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, item_eq]
    cases d
    swap
    · exact kept_flag (P := fun f => (toForward f).Fits) (c2.2 _ mz) _ o ho hk it'
    rw [if_neg Bool.false_ne_true]
    split
    · exact kept_flag (P := fun f => (toForward f).Fits) (c2.2 _ mz) _ o ho hk it'
    · exact (spec_ok _).2 (.inl rfl)
  · intro it it' d o e
    simp [lists.Coordinator.take_complaint_loop1.body, e]
  rintro f ⟨_, f', ef, hf, pf⟩
  obtain rfl : f = f' := ef
  step as ⟨_⟩
  step as ⟨v3, back3, e3, eb3⟩
  step as ⟨a7, e7⟩
  have gc : GoodChosen (B + 1) { y.chosen with forwards := a7 } := by
    refine { hy.chosen with forwards := ?_ }
    rw [e7, eb3]
    exact all_set (all_set hy.chosen.forwards (all_at hy.chosen.forwards e3) j) ⟨len_le hf c2.1, pf⟩ j
  refine spec_bind (supplied_spec (B := B + 1) _ _ hj (by exact { gc with })) fun b2 _ => ?_
  step as ⟨a9, e9⟩
  step as ⟨a10, e10⟩
  exact ⟨{ hy with dealt := { hy.dealt with items := g8 }, chosen := { gc with } }, oy.trans (Once.of_eq rfl rfl rfl rfl rfl),
    iff_of_true trivial (hb.1 yes), ny⟩
theorem take_missing_spec (h : Shape B c) (hB : B < 2 ^ 32) (j : Usize) (hj : j.val < 4) :
    lists.Coordinator.take_missing c j ⦃ _ c' => Shape B c' ∧ Once S c c' ⦄ := by
  unfold lists.Coordinator.take_missing
  step as ⟨k, ek⟩
  refine spec_bind (Pₘ := fun _ => True) (by split <;> simp) fun b _ => ?_
  step as ⟨a, ea⟩
  refine spec_bind (supplied_spec (B := B) _ _ hj (by exact { h.chosen with })) fun b1 _ => ?_
  step*
  exact ⟨{ h with dealt := { h.dealt with }, chosen := { h.chosen with } }, Once.of_eq rfl rfl rfl rfl rfl⟩
theorem take_forward_quiet (h : Shape B c) (hB : B + 1 < 2 ^ 32) (i j : Usize) (f) (hi : i.val < 4) (hj : j.val < 4)
    (hf : (toForward f).Fits) : lists.Coordinator.take_forward c i j f ⦃ _ c' =>
      Shape (B + 1) c' ∧ Once S c c' ∧ Quiet c c' ⦄ := by
  have big := usize_big
  have same : Shape (B + 1) c ∧ Once S c c ∧ Quiet c c := ⟨h.mono (by omega), Once.refl _ _, rfl, rfl⟩
  unfold lists.Coordinator.take_forward
  step with shared_spec c.chosen.list i j (by simpa [toList] using h.chosen.list.1) as ⟨v, _, hv⟩
  step as ⟨n, en⟩
  split
  · exact (spec_ok _).2 same
  simp only [arrays_ne, bind_tc_ok]
  split
  · exact (spec_ok _).2 same
  split
  · exact (spec_ok _).2 same
  refine spec_bind (under_hello_spec law c i f.item hi hf.2.1.1 h.dealt) fun b1 _ => ?_
  split
  swap
  · exact (spec_ok _).2 same
  split
  · exact (spec_ok _).2 same
  refine spec_bind (forward_valid_spec (E := ⟨C, _, _⟩) law _ _ _ rfl rfl hf.2.1) fun b2 _ => ?_
  split
  swap
  · exact (spec_ok _).2 same
  step as ⟨a, back, ea, eb⟩
  step as ⟨a1, ea1⟩
  step as ⟨v1, back1, ev1, eb1⟩
  have c1 := all_at h.chosen.forwards ev1
  have := c1.1
  step as ⟨v2, ev2⟩
  have g : GoodChosen (B + 1) { c.chosen with forwards := back1 v2 } := by
    refine { same.1.chosen with forwards := ?_ }
    rw [eb1]
    refine all_set same.1.chosen.forwards ⟨by simp [ev2]; omega, ?_⟩ j
    simp only [ev2, List.mem_append, List.mem_singleton]; rintro z (m | rfl); exacts [c1.2 z m, hf]
  refine spec_bind (supplied_spec (B := B + 1) _ _ hj (by exact { g with })) fun b3 _ => ?_
  step*
  exact ⟨{ same.1 with dealt := { same.1.dealt with }, chosen := { g with } }, Once.of_eq rfl rfl rfl rfl rfl, rfl, rfl⟩
theorem take_forward_spec (h : Shape B c) (hB : B + 1 < 2 ^ 32) (i j : Usize) (f) (hi : i.val < 4) (hj : j.val < 4)
    (hf : (toForward f).Fits) : lists.Coordinator.take_forward c i j f ⦃ _ c' => Shape (B + 1) c' ∧ Once S c c' ⦄ :=
  spec_mono (take_forward_quiet law w h hB i j f hi hj hf) fun _ g => ⟨g.1, g.2.1⟩

end Refine.StatelessKeygen.Coord
