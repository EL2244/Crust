import Refine.Frazil.Proof.Coordinator.Batches
import Refine.Frazil.Proof.Stock
/-! # Requests, the rounds of a batch, and its end -/
noncomputable section
namespace Refine.Frazil.Desk.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine.Proof Refine.Frazil.Proof Classical
open Refine.SeedEngine hiding sixFrom sixBytes unpackP IsSix
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.key (Group)
open frazil.coordinator (Coordinator Schedule)
open seed_engine (Abort)
open seed_engine.relay (Relay)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P unpackP sixFrom sixBytes IsSix)
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec Proof.sent_bytes_spec Proof.lane_weight_spec Proof.term_bytes_spec Proof.body_bytes_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served
attribute [local step] Proof.modulus_served Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served
attribute [local step] Proof.in_slot_served Proof.order_fits_served Proof.sent_bytes_on Proof.lane_weight_on Proof.term_bytes_on Proof.body_bytes_on
variable [X : Ext]

omit X in
theorem _root_.Refine.Frazil.Desk.At.works {c b} (h : At c b) (w : Option (Relay × Order)) (hw : ∀ x ∈ w, Admits c.group.profile x.2) :
    Moved c { c with work := w } { b with work := w } :=
  have ⟨p1, p2, p3, p4, _, p6⟩ := h.plain
  ⟨⟨h.fixed, ⟨p1, p2, p3, p4, rfl, p6⟩, h.form, h.batches, h.run, { h.fit with work := hw }⟩, rfl, rfl, rfl, rfl, rfl⟩

theorem salts_spec (m : Messages) (n : Usize) (h : Sizes (owned m.val) n.val 64) (all : alloc.vec.Vec Digest) (l : all.val.length = n.val) :
    Coordinator.request_loop ⟨0#usize, n⟩ m all ⦃ r => r.val.map (bytes ·.val) = owned m.val ⦄ := by
  have lm : m.val.length = n.val := by rw [← h.1]; simp [owned]
  unfold Coordinator.request_loop
  refine index_loop _ (fun k (s : alloc.vec.Vec Digest) => s.val.length = n.val ∧ (s.val.map (bytes ·.val)).take k = (owned m.val).take k)
    _ _ _ all (by simp) ⟨l, rfl⟩ ?_ ?_
  · rintro k it it' s hk e ⟨h1, h2⟩
    simp only [Coordinator.request_loop.body, e, bind_tc_ok]
    step as ⟨a, back, ha, hb⟩
    step as ⟨t, back', ht, hb'⟩
    step as ⟨v, hv⟩
    have lv : v.val.length = 64 := by simpa [bytes, hv] using h.2 _ (List.mem_map_of_mem (List.getElem_mem (show k.val < m.val.length by omega)))
    have : t.length = v.deref.length := by rw [Slice.length, Slice.length, deref_val, lv, ht]; simp
    step as ⟨u, hu⟩
    subst hb
    refine ⟨_, rfl, by simp [h1], ?_⟩
    rw [alloc.vec.Vec.set_val_eq, List.map_set, List.take_succ_eq_append_getElem (by simp; omega), List.take_succ_eq_append_getElem (by simp [owned]; omega),
      List.take_set_of_le le_rfl, h2, List.getElem_set_self]
    simp only [owned, List.getElem_map, ← hv, hb', hu]
    rw [Array.from_slice_val _ _ (by rw [deref_val]; exact lv), deref_val]
  · rintro it it' s e ⟨h1, h2⟩
    simp only [Coordinator.request_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [h1]), List.take_of_length_le h.1.le] at h2
    exact ⟨_, rfl, h2⟩

theorem request_spec (W : Words64) {c b} (h : At c b) (m : Messages) (o : Order) :
    if Sizes (owned m.val) c.group.profile.n.val 64 then match bodyOf c.group.profile (orderBytes o) with
    | .error e => Coordinator.request c o m ⦃ Gave sent c (.error e, b) ⦄
    | .ok body =>
      let request := requestOn c.group body (owned m.val)
      ∀ x, batch.plan c.group.profile c.terms o = .ok x → match x with
        | .Err e => Coordinator.request c o m ⦃ Gave sent c (.error e, b) ⦄
        | .Ok plan => ∀ id R, bytes id.val = batchName request (bytes c.held.val) → Relay.new plan id = .ok R →
          Coordinator.request c o m ⦃ Gave sent c (.ok request, { b with work := some (R, o) }) ⦄
    else Coordinator.request c o m ⦃ Gave sent c (.error .Malformed, b) ⦄ := by
  have hp := h.fixed.1.row
  have := hp.sizes
  have mx := umax64 W
  have fill := alloc.vec.from_elem_spec (core.clone.CloneArray 64#usize core.clone.CloneU8) (Array.repeat 64#usize 0#u8) m.len (array_clone _)
  split_ifs with sz
  swap
  · unfold Coordinator.request
    step with fill as ⟨all, ha⟩
    step with sized_spec m c.group.profile.n 64#usize as ⟨s, hs⟩
    rw [if_neg (mt hs.1 sz)]
    exact (spec_ok _).2 ⟨rfl, .refl h⟩
  have lm : m.val.length = c.group.profile.n.val := by rw [← sz.1]; simp [owned]
  have named (v : alloc.vec.Vec U8) (hv : bytes v.val = orderBytes o) := ((options_holds W _).2.2.2.2.2.2 hp.toTabled).2.1 v
    (by have : v.val.length = 8 := by simpa [bytes, orderBytes] using congrArg List.length hv
        omega)
  rcases eb : bodyOf c.group.profile (orderBytes o) with e | whole <;> dsimp only
  · unfold Coordinator.request
    step with fill as ⟨all, ha⟩
    step with sized_spec m c.group.profile.n 64#usize as ⟨s, hs⟩
    rw [if_pos (hs.2 sz)]
    step with salts_spec m _ sz all (by simp [ha, lm]) as ⟨all', hall⟩
    step as ⟨body, hbody⟩
    step with named body hbody as ⟨r, hr⟩
    rw [hbody, eb] at hr
    rcases r with _ | _ <;> simp only [Matches] at hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
    exact (spec_ok _).2 ⟨hr, .refl h⟩
  have lw : whole.length ≤ 12 := by
    have : (orderBytes o).length = 8 := by simp [orderBytes]
    unfold bodyOf at eb
    split_ifs at eb <;> cases eb <;> simp [this]
  intro x hx
  have start : ∀ (k : Result _) Q, (∀ all body i, List.map (bytes ·.val) all.val = owned m.val → bytes body.val = whole →
      i.val = everyone c.group.profile → (match x with
        | .Ok plan => do
          let q : seed_engine.name.Request := ⟨c.group.kid, c.group.setup, i, 0#u32, body, all⟩
          let id ← seed_engine.name.Request.name q c.held.deref
          let R ← Relay.new plan id
          let v ← seed_engine.name.Request.encode q
          ok (core.result.Result.Ok v, { c with work := some (R, o) })
        | .Err e => ok (.Err e, c)) ⦃ Q ⦄) → Coordinator.request c o m ⦃ Q ⦄ := fun (_ : Result Unit) Q hQ => by
    unfold Coordinator.request
    step with fill as ⟨all, ha⟩
    step with sized_spec m c.group.profile.n 64#usize as ⟨s, hs⟩
    rw [if_pos (hs.2 sz)]
    step with salts_spec m _ sz all (by simp [ha, lm]) as ⟨all', hall⟩
    step as ⟨body, hbody⟩
    step with named body hbody as ⟨r, hr⟩
    rw [hbody, eb] at hr
    rcases r with body | _ <;> simp only [Matches] at hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step as ⟨i, hi⟩
    have := hQ all' body i hall hr hi
    rw [hx]
    cases x <;> simpa only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, lift,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from] using this
  rcases x with plan | e
  · intro id R hid hR
    refine start (ok ()) _ fun all body i h1 h2 h3 => ?_
    have lb : body.val.length = whole.length := by simpa [bytes] using congrArg List.length h2
    have la : all.val.length = c.group.profile.n.val := by simpa [owned, lm] using congrArg List.length h1
    have eq : requestBytes ⟨c.group.kid, c.group.setup, i, 0#u32, body, all⟩ = requestOn c.group whole (owned m.val) := by
      simp only [requestBytes, requestOn, h1, h2, h3, lb]; rfl
    dsimp only
    step with nameRequest_spec ⟨c.group.kid, c.group.setup, i, 0#u32, body, all⟩ _ (by show _ + body.val.length + 64 * all.val.length ≤ _; omega) as ⟨id', hid'⟩
    obtain rfl : id' = id := digest_bytes_inj.1 (by rw [hid', hid, rid, nameInput, eq, batchName, deref_val])
    rw [hR, bind_tc_ok]
    step with encodeRequest_spec ⟨c.group.kid, c.group.setup, i, 0#u32, body, all⟩ (by show _ + body.val.length + 64 * all.val.length ≤ _; omega) as ⟨v, hv⟩
    exact ⟨hv.trans eq, h.works _ (by rintro _ ⟨⟩; exact plan_admits W hp hx)⟩
  · exact start (ok ()) _ fun _ _ _ _ _ _ => (spec_ok _).2 ⟨rfl, .refl h⟩

omit X in
theorem repeats_spec {c b} (h : At c b) (γ : Digest) : Coordinator.repeats c γ ⦃ r => (r = true ↔ ¬ New b (bytes γ.val)) ⦄ := by
  have hl := h.batches.length_eq
  have one (i : ℕ) (hi : i < c.batches.val.length) : (b.batches[i]'(hl ▸ hi)).digest = bytes c.batches.val[i].digest.val :=
    (digests_match h _ i hi (hl ▸ hi)).1 rfl
  unfold Coordinator.repeats Coordinator.repeats_loop
  refine index_loop _ (fun k (o : Bool) => o = true ↔ ∃ s ∈ b.batches.take k, (bytes γ.val).take 8 <+: s.digest) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < c.batches.val.length := by simpa using hi
    simp only [Coordinator.repeats_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨s, hs⟩
    have es : bytes s.val = (bytes γ.val).take 8 := by simp [hs, bytes_take, List.slice]
    rw [Shelf.begins_eq _ _ (by have := congrArg List.length es; simp at this; omega), bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (hl ▸ hi), Bool.or_eq_true, ho, decide_eq_true_eq, es, hx, ← one _ hi]
    simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
  · intro it it' o e ho
    simp only [Coordinator.repeats_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ho.trans ?_⟩
    rw [List.take_of_length_le (by simp [hl])]
    simp [New]

theorem batches_holds : Batches := fun aes hX c b h hs m => by
  have W := hX.words
  refine ⟨request_spec W h m, ?_⟩
  have hw := h.plain.2.2.2.2.1
  have m0 := h.works none fun _ e => by cases e
  rcases e : b.work with _ | ⟨R, o⟩ <;> rw [e] at hw
  · have : ({ c with work := none } : Coordinator) = c := by rw [hw]
    simp [Coordinator.batch, Coordinator.committed, Coordinator.fail, ← hw, core.option.Option.take, this]
  have ho : Admits c.group.profile o := h.fit.work _ e
  refine ⟨fun x R' last h1 h2 => ?_, fun last γ h1 h2 => ⟨?_, ?_⟩⟩
  · have := h.works (some (R', o)) (by rintro _ ⟨⟩; exact ho)
    cases x <;> simp [Coordinator.batch, ← hw, h1, h2, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, this]
  · unfold Coordinator.committed
    simp only [← hw, core.option.Option.take]
    step with (show Relay.ended R ⦃ l => l = last ⦄ by rw [h1, spec_ok]) as ⟨l, hl⟩
    subst hl
    split
    swap
    · exact (spec_ok _).2 ⟨rfl, m0⟩
    rw [h2, bind_tc_ok]
    step with repeats_spec m0.1 γ as ⟨i, hi⟩
    split
    · have := hi.1 ‹_›
      simp only [Board.committed, Board.dropped, this, if_false]
      exact (spec_ok _).2 ⟨rfl, m0⟩
    have hnew : New { b with work := none } (bytes γ.val) := not_not.1 (mt hi.2 ‹_›)
    refine spec_bind (add_spec hX m0.1 hs γ o ho m) ?_
    rintro ⟨r, c1⟩ ⟨k1, k2⟩
    show (core.result.Result.is_err r >>= _) ⦃ _ ⦄
    change Matches _ r (match Board.add c.group _ _ _ _ with | .ok x => _ | .error e => _ : Move Bytes).1 at k1
    change Moved _ c1 (match Board.add c.group _ _ _ _ with | .ok x => _ | .error e => _ : Move Bytes).2 at k2
    simp only [Board.committed, Board.dropped, hnew, if_true]
    rcases ea : Board.add c.group { b with work := none } (bytes γ.val) o (owned m.val) with a | a <;> rw [ea] at k1 k2 <;>
      rcases r with r | r <;> simp only [Matches] at k1 <;> simp only [core.result.Result.is_err, bind_tc_ok, Bool.false_eq_true, if_true, if_false]
    · step with owe_drop_spec W k2.1 (small_room hs) (by norm_num) ⟨γ, 0#usize⟩ as ⟨c2, k3⟩
      exact ⟨k1, m0.trans (k2.trans k3)⟩
    · exact (spec_ok _).2 ⟨k1, m0.trans k2⟩
  · unfold Coordinator.fail
    simp only [← hw, core.option.Option.take]
    step with (show Relay.ended R ⦃ l => l = last ⦄ by rw [h1, spec_ok]) as ⟨l, hl⟩
    subst hl
    split
    · rw [h2, bind_tc_ok]
      step with repeats_spec m0.1 γ as ⟨i, hi⟩
      split
      · simp only [Board.dropped, hi.1 ‹_›, if_false]
        exact (spec_ok _).2 m0
      · simp only [Board.dropped, not_not.1 (mt hi.2 ‹_›), if_true]
        exact spec_mono (owe_drop_spec W m0.1 (small_room hs) (by norm_num) ⟨γ, 0#usize⟩) fun _ k => m0.trans k
    · exact (spec_ok _).2 m0

end Refine.Frazil.Desk.Proof
