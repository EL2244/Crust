import Refine.MoulinHelpedSealed.Layer.Proof.Take
import Refine.MoulinHelpedSealed.Layer.Proof.Wrap
/-! # What the calls of a channel change, read from the values that they return -/
noncomputable section
namespace Refine.HelpedLayer
open Rust hiding le span_loop slice_eq array_eq
open MoulinHelped hiding inner
open Classical Common MoulinMajority Refine.Moulin Refine.Helped Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority

/-- A loop that returns keeps its invariant. -/
theorem of_loop {α β : Type} {body : α → Result (ControlFlow α β)} (I : α → Prop) (post : β → Prop)
    (hb : ∀ x c, I x → body x = ok c → match c with | .done y => post y | .cont x' => I x') {x r} (h : I x) (e : loop body x = ok r) : post r := by
  have : ∀ x, I x ∧ loop body x = ok r → dspec (loop body x) post := by
    refine loop.fixpoint_induct body (fun L => ∀ x, I x ∧ loop body x = ok r → dspec (L x) post)
      (Lean.Order.admissible_pi_apply (fun x y => I x ∧ loop body x = ok r → dspec y post) fun x =>
        Lean.Order.admissible_pi _ fun _ => dspec_admissible post) ?_
    rintro L hL x ⟨hx, e⟩
    rw [loop] at e
    (replace e := of_bind e; obtain ⟨c, ec, e⟩ := e)
    have := hb x c hx ec
    simp only [ec, bind_tc_ok]
    cases c with
    | cont x' => simpa using hL x' ⟨this, e⟩
    | done y => simpa using this
  simpa [e] using this x ⟨h, e⟩
/-- A value that a claim describes. -/
theorem of_spec {α : Type} {m : Result α} {P : α → Prop} {a} (h : m ⦃ P ⦄) (e : m = ok a) : P a := by
  obtain ⟨b, eb, hb⟩ := spec_imp_exists h
  exact Result.ok_injective (eb.symm.trans e) ▸ hb
theorem cut_all {forms y c} (e : wire.Cut.of forms y = ok (some c)) : ∃ s, c.all = ok s ∧ s.val = y.val := by
  unfold wire.Cut.of at e
  iterate 2 (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
  (replace e := of_bind e; obtain ⟨⟨_, _⟩, -, e⟩ := e)
  (replace e := of_bind e; obtain ⟨b, -, e⟩ := e)
  split at e
  · (replace e := of_bind e; obtain ⟨v, ev, e⟩ := e)
    simp only [secret_new, bind_tc_ok] at e
    cases Result.ok_injective e
    exact ⟨v.deref, by simp only [wire.Cut.all, secret_deref, bind_tc_ok],
      (deref_val _).trans (of_spec (P := fun r : Octets => r.val = y.val) (to_vec' _ (fun _ => rfl) y) ev)⟩
  · cases Result.ok_injective e
theorem not_fail {α : Type} {a : α} {x} (e : (fail x : Result α) = ok a) : False := by have := congrArg Result.match e; simp at this
/-- The pieces of a cut start at its first byte. -/
theorem cut_starts {forms y c} (e : wire.Cut.of forms y = ok (some c)) : c.starts.val.head? = some 0#usize := by
  unfold wire.Cut.of at e
  simp only [Std.lift, bind_tc_ok] at e
  replace e := of_bind e; obtain ⟨v, ev, e⟩ := e
  replace e := of_bind e; obtain ⟨⟨all, starts⟩, e₁, e⟩ := e
  have h : starts.val.head? = some 0#usize := by
    refine of_loop (fun x : _ × _ × alloc.vec.Vec Usize => x.2.2.val.head? = some 0#usize) (fun r : _ × alloc.vec.Vec Usize => r.2.val.head? = some 0#usize)
      (fun ⟨it, a, b⟩ c hb e => ?_) (by rw [of_spec (P := fun r : alloc.vec.Vec Usize => r.val = _) (to_vec' _ (fun _ => rfl) _) ev]; simp) e₁
    unfold wire.Cut.of_loop.body at e
    replace e := of_bind e; obtain ⟨⟨_ | n, _⟩, -, e⟩ := e
    · cases Result.ok_injective e; exact hb
    iterate 3 (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
    replace e := of_bind e; obtain ⟨w, ew, e⟩ := e
    cases Result.ok_injective e
    unfold alloc.vec.Vec.push at ew
    dsimp only at ew hb ⊢
    split at ew
    · cases Result.ok_injective ew; rw [alloc.vec.Vec.from_val, List.concat_eq_append, List.head?_append, hb]; rfl
    · exact (not_fail ew).elim
  repeat' first | split at e | (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
  all_goals cases Result.ok_injective e
  exact h
theorem first_piece {c : wire.Cut} {s t} (h : c.starts.val.head? = some 0#usize) (e : c.at 0#usize = ok s) (a : c.all = ok t) : s.val <+: t.val := by
  simp only [wire.Cut.all, wire.Cut.at, secret_deref, bind_tc_ok, alloc.vec.Vec.index_slice_index] at e a
  cases Result.ok_injective a
  replace e := of_bind e; obtain ⟨x, ex, e⟩ := e
  obtain rfl : x = 0#usize := by
    unfold alloc.vec.Vec.index_usize at ex
    split at ex
    · exact (not_fail ex).elim
    · next u => cases Result.ok_injective ex; rw [List.head?_eq_getElem?] at h; exact Option.some.inj ((show c.starts.val[0]? = _ from u).symm.trans h)
  iterate 2 (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
  simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at e
  split at e
  · cases Result.ok_injective e; rw [deref_val, Slice.from_val]; exact List.take_prefix _ _
  · exact (not_fail e).elim
variable [X : moulin_majority.Ext]
/-- The common part of a reply that is cut is the framed part of its bytes. -/
theorem cut_common (hw : System.Platform.numBits = 64) {fields g j y l} (e : wire.Landed.cut fields g j y = ok (some l)) :
    (∃ s, l.common.all = ok s ∧ bytes s.val = (unframe (bytes y.val)).1) ∧ l.common.starts.val.head? = some 0#usize := by
  unfold wire.Landed.cut at e
  (replace e := of_bind e; obtain ⟨p, ep, e⟩ := e)
  obtain ⟨a, c, hp, h1, h2, h3, -⟩ := of_spec (parts_cut hw y) ep
  (replace e := of_bind e; obtain ⟨a', ea, e⟩ := e)
  (replace e := of_bind e; obtain ⟨c', ec, e⟩ := e)
  obtain rfl : a' = a := by have := of_spec (Array.index_usize_spec p 0#usize (by simp)) ea; simpa [hp] using this
  obtain rfl : c' = c := by have := of_spec (Array.index_usize_spec p 1#usize (by simp)) ec; simpa [hp] using this
  (replace e := of_bind e; obtain ⟨⟨_, _⟩, -, e⟩ := e)
  (replace e := of_bind e; obtain ⟨s, es, e⟩ := e)
  (replace e := of_bind e; obtain ⟨o, eo, e⟩ := e)
  have hs : s.val = y.val.slice a'.val c'.val := (of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨a', c'⟩ y h1 h2) es).1
  cases o <;> simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual] at e
  · cases Result.ok_injective e
  (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
  (replace e := of_bind e; obtain ⟨o', -, e⟩ := e)
  cases o' <;> simp only [bind_tc_ok] at e <;> cases Result.ok_injective e
  obtain ⟨t, et, ht⟩ := cut_all eo
  exact ⟨⟨t, et, by rw [ht, hs, bytes_slice, h3]⟩, cut_starts eo⟩
/-- The test empties the fields, and an accepted reply has the framed common part. -/
theorem test_of (hw : System.Platform.numBits = 64) {ch ch' : channel.Channel} {y r} (e : ch.test y = ok (r, ch')) :
    ch' = closed ch ∧ ∀ l, r = .Ok l → ch.fields.val ≠ [] ∧
      (∃ s, l.common.all = ok s ∧ bytes s.val = (unframe (bytes y.val)).1) ∧ l.common.starts.val.head? = some 0#usize ∧
      wire.Landed.cut ch.fields ch.group ch.me y = ok (some l) := by
  unfold channel.Channel.test at e
  simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, uncurry_apply_pair] at e
  (replace e := of_bind e; obtain ⟨b, eb, e⟩ := e)
  cases b
  swap
  · simp only [not_true_eq_false, decide_false, req_false, bind_tc_ok, go_off, go_back] at e
    cases Result.ok_injective e; exact ⟨rfl, nofun⟩
  have ne : ch.fields.val ≠ [] := fun z => by simp [alloc.vec.Vec.is_empty, z] at eb
  simp only [Bool.false_eq_true, not_false_eq_true, decide_true, req_true, bind_tc_ok, go_on] at e
  (replace e := of_bind e; obtain ⟨o, eo, e⟩ := e)
  cases o with
  | none => cases Result.ok_injective e; exact ⟨rfl, nofun⟩
  | some l =>
    dsimp only at e
    iterate 2 (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
    (replace e := of_bind e; obtain ⟨⟨l₁, n⟩, e₁, e⟩ := e)
    obtain rfl : l₁ = l := by split at e₁ <;> cases Result.ok_injective e₁ <;> rfl
    (replace e := of_bind e; obtain ⟨⟨l₂, k, m⟩, e₂, e⟩ := e)
    obtain rfl : l₂ = l₁ := by
      refine of_loop (fun _ => True) (fun r : wire.Landed × Bool × Usize => r.1 = l₁) (fun ⟨it, a, b⟩ c _ h => ?_) trivial e₂
      cases c with
      | cont => trivial
      | done z =>
        unfold channel.Channel.test_loop.body at h
        (replace h := of_bind h; obtain ⟨⟨_ | n, _⟩, -, h⟩ := h)
        · cases Result.ok_injective h; rfl
        iterate 2 (replace h := of_bind h; obtain ⟨_, -, h⟩ := h)
        (replace h := of_bind h; obtain ⟨⟨_, _⟩, -, h⟩ := h)
        (replace h := of_bind h; obtain ⟨_, -, h⟩ := h)
        repeat' first | split at h | (replace h := of_bind h; obtain ⟨_, -, h⟩ := h)
        all_goals cases Result.ok_injective h
    cases k <;> simp only [uncurry_apply_pair, req_true, req_false, bind_tc_ok, go_on, go_off, go_back] at e
    · cases Result.ok_injective e; exact ⟨rfl, nofun⟩
    (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
    split at e
    · cases Result.ok_injective e; exact ⟨rfl, fun _ u => by cases u; exact ⟨ne, (cut_common hw eo).1, (cut_common hw eo).2, eo⟩⟩
    repeat' first | split at e | (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
    all_goals cases Result.ok_injective e; exact ⟨rfl, nofun⟩
/-- A channel with no field refuses each reply. -/
theorem test_closed {ch : channel.Channel} (h : ch.fields.val = []) (y) : ch.test y = ok (.Err .OutOfTurn, closed ch) := by
  unfold channel.Channel.test
  simp [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, alloc.vec.Vec.is_empty, h, moulin_majority.require, go_off, go_back, closed]
theorem take_closed {ch : channel.Channel} (h : ch.fields.val = []) (y) : ch.take y = ok (.Err .OutOfTurn, closed ch) := by
  unfold channel.Channel.take
  simp [test_closed h, go_off, go_back]
theorem open_closed {ch : channel.Channel} (h : ch.fields.val = []) (t y) : ch.open t y = ok (.Err .OutOfTurn, closed ch) := by
  unfold channel.Channel.open
  simp [test_closed h, go_off, go_back]
/-- Sending sets the fields and the own entries alone. -/
theorem send_of {ch ch' : channel.Channel} {m out} (e : ch.send m = ok (out, ch')) : ch' = { ch with fields := m.1, listed := m.2 } := by
  obtain ⟨fields, entries⟩ := m
  unfold channel.Channel.send at e
  simp only [secret_new, secret_deref, bind_tc_ok] at e
  (replace e := of_bind e; obtain ⟨⟨c, v⟩, e₁, e⟩ := e)
  obtain rfl : c = ch := by
    refine of_loop (fun _ => True) (fun r : channel.Channel × Octets => r.1 = ch) (fun ⟨it, a⟩ c _ h => ?_) trivial e₁
    cases c with
    | cont => trivial
    | done z =>
      unfold channel.Channel.send_loop.body at h
      (replace h := of_bind h; obtain ⟨⟨_ | n, _⟩, -, h⟩ := h)
      · cases Result.ok_injective h; rfl
      repeat' first | split at h | (replace h := of_bind h; obtain ⟨_, -, h⟩ := h)
      all_goals cases Result.ok_injective h
  (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
  cases Result.ok_injective e; rfl
theorem derive_of {ch ch' : channel.Channel} (e : ch.derive_session_keys = ok ch') : ch' = { ch with session_keys := ch'.session_keys } := by
  unfold channel.Channel.derive_session_keys at e
  repeat' first | split at e | (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
  all_goals cases Result.ok_injective e; rfl
omit X in
theorem erase_eq (ch : channel.Channel) : ch.erase_session_keys = ok { ch with session_keys := alloc.vec.Vec.new U8 } := by
  simp only [channel.Channel.erase_session_keys, secret_new, bind_tc_ok]
omit X
variable (T : Tables)
/-- A reply that is taken moves the hash on over its common part and the list, and a refused one closes the channel. -/
theorem take_of (hw : System.Platform.numBits = 64) {ch ch' : channel.Channel} {y r} (e : ch.take (X := T.ext) y = ok (r, ch')) : match r with
    | .Err _ => ch' = closed ch
    | .Ok _ => ch' = { closed ch with view := ch'.view, round := ch'.round } ∧ ch'.round.val = ch.round.val + 1 ∧ ch.fields.val ≠ [] ∧
      (ch.tail.val ≠ [] → digest ch'.view = T.hashOf "view" [bytes ch.view.val, (unframe (bytes y.val)).1, bytes ch.tail.val]) := by
  unfold channel.Channel.take at e
  (replace e := of_bind e; obtain ⟨⟨q, c⟩, e₁, e⟩ := e)
  obtain ⟨rfl, h⟩ := test_of (X := T.ext) hw e₁
  cases q with
  | Err a => simp only [uncurry_apply_pair, go_off, go_back, bind_tc_ok] at e; cases Result.ok_injective e; rfl
  | Ok l =>
    obtain ⟨ne, ⟨s, es, hs⟩, -⟩ := h l rfl
    simp only [uncurry_apply_pair, go_on, bind_tc_ok, es] at e
    (replace e := of_bind e; obtain ⟨a, ea, e⟩ := e)
    (replace e := of_bind e; obtain ⟨n, en, e⟩ := e)
    cases Result.ok_injective e
    refine ⟨rfl, by have := UScalar.add_equiv ch.round 1#usize; erw [en] at this; simpa using this.2.1, ne, fun t => ?_⟩
    rw [← hs, ← deref_val ch.tail]
    have := chained_tail T ch.view s ch.tail.deref (by rwa [deref_val]); erw [ea] at this; rw [spec_ok] at this; exact this
/-- The first reply also names the session, from the task and the first piece of the common part. -/
theorem open_of (hw : System.Platform.numBits = 64) {ch ch' : channel.Channel} {t y r} (e : ch.open (X := T.ext) t y = ok (r, ch')) : match r with
    | .Err _ => ch' = closed ch
    | .Ok l => ch' = { closed ch with session := ch'.session, view := ch'.view, round := 2#usize } ∧ ch.fields.val ≠ [] ∧
      (∃ nonces, l.common.at 0#usize = ok nonces ∧ t.session (X := T.ext) nonces = ok ch'.session) ∧
      (∃ s, l.common.all = ok s ∧ bytes s.val = (unframe (bytes y.val)).1) ∧
      (ch.tail.val ≠ [] → digest ch'.view = T.hashOf "view" [bytes ch'.session.val, (unframe (bytes y.val)).1, bytes ch.tail.val]) := by
  unfold channel.Channel.open at e
  (replace e := of_bind e; obtain ⟨⟨q, c⟩, e₁, e⟩ := e)
  obtain ⟨rfl, h⟩ := test_of (X := T.ext) hw e₁
  cases q with
  | Err a => simp only [uncurry_apply_pair, go_off, go_back, bind_tc_ok] at e; cases Result.ok_injective e; rfl
  | Ok l =>
    obtain ⟨ne, ⟨s, es, hs⟩, -⟩ := h l rfl
    simp only [uncurry_apply_pair, go_on, bind_tc_ok, es] at e
    (replace e := of_bind e; obtain ⟨z, ez, e⟩ := e)
    (replace e := of_bind e; obtain ⟨id, ei, e⟩ := e)
    (replace e := of_bind e; obtain ⟨a, ea, e⟩ := e)
    cases Result.ok_injective e
    refine ⟨rfl, ne, ⟨z, ez, ei⟩, ⟨s, es, hs⟩, fun t => ?_⟩
    rw [← hs, ← deref_val ch.tail]
    have := chained_tail T id s ch.tail.deref (by rwa [deref_val]); erw [ea] at this; rw [spec_ok] at this; exact this
/-- The nonces that name the session open the common part. -/
theorem open_prefix (hw : System.Platform.numBits = 64) {ch ch' : channel.Channel} {t y l} (e : ch.open (X := T.ext) t y = ok (.Ok l, ch')) :
    ∃ nonces, FirstPiece ch (bytes y.val) nonces ∧ t.session (X := T.ext) nonces = ok ch'.session := by
  obtain ⟨-, -, ⟨z, ez, ei⟩, ⟨s, es, hs⟩, -⟩ := open_of T hw e
  unfold channel.Channel.open at e
  replace e := of_bind e; obtain ⟨⟨q, c⟩, e₁, e⟩ := e
  cases q with
  | Err a => simp only [uncurry_apply_pair, go_off, go_back, bind_tc_ok] at e; cases Result.ok_injective e
  | Ok l' =>
    obtain rfl : l' = l := by
      simp only [uncurry_apply_pair, go_on, bind_tc_ok] at e
      repeat' first | split at e | (replace e := of_bind e; obtain ⟨_, -, e⟩ := e)
      cases Result.ok_injective e; rfl
    obtain ⟨-, -, h₁, h₂⟩ := (test_of (X := T.ext) hw e₁).2 _ rfl
    exact ⟨z, ⟨hs ▸ (first_piece h₁ ez es).map _, y, _, rfl, h₂, ez⟩, ei⟩
end Refine.HelpedLayer
