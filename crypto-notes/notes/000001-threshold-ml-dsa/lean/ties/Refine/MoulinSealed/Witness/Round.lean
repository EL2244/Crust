import Refine.MoulinSealed.Proof.Seat
import Refine.MoulinSealed.Witness.Tests
/-! # An inner round that returns and sends -/
noncomputable section
namespace Refine.MoulinSealed
open Rust hiding le span_loop slice_eq array_eq
open Classical Common MoulinMajority MoulinMajority.Sealed Refine.Moulin Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority

def vecOf {α : Type} (l : List α) (h : l.length ≤ 2 ^ 10 := by simp) : alloc.vec.Vec α := .from l (h.trans (by scalar_tac))
@[simp] theorem vecOf_val {α : Type} (l : List α) (h) : (vecOf l h).val = l := alloc.vec.Vec.from_val ..
def oneByte : pack.Vector := ⟨1#usize, 8#u32, 0#u64⟩
/-- A field with one byte from the coordinator to all and one byte for place 0, and a field with one byte from place 0 to the coordinator. -/
def heard : wire.Field := ⟨.Word, .new _, .new _, vecOf [vecOf [oneByte]], .new _, vecOf [vecOf [oneByte]]⟩
def told : wire.Field := ⟨.Tell, .new _, vecOf [0#usize], vecOf [vecOf [oneByte]], .new _, .new _⟩
/-- A program that sends the byte 7 in each round. -/
def sevens : prepare.Program Unit := ⟨fun _ => ok (), fun _ _ _ => ok (.Ok (some (vecOf [told], vecOf [vecOf [7#u8]])), ()), fun _ => fail .panic⟩
theorem never {σ β : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) {n : Usize} (hn : n.val = 0) (s : σ) (post : β → Prop)
    (h : ∀ it it', nextOf it = ok (none, it') → body (it, s) ⦃ r => ∃ y, r = .done y ∧ post y ⦄) : loop body (⟨0#usize, n⟩, s) ⦃ post ⦄ :=
  index_loop body (fun _ x => x = s) post _ _ s (by simp) rfl (fun _ _ _ _ c => by omega) fun it it' _ e u => u ▸ h it it' e
theorem once {σ β : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) {n : Usize} (hn : n.val = 1) (s : σ) (J : σ → Prop) (post : β → Prop)
    (h : ∀ it it', nextOf it = ok (some 0#usize, it') → body (it, s) ⦃ r => ∃ x, r = .cont (it', x) ∧ J x ⦄)
    (h' : ∀ it it' x, nextOf it = ok (none, it') → J x → body (it, x) ⦃ r => ∃ y, r = .done y ∧ post y ⦄) : loop body (⟨0#usize, n⟩, s) ⦃ post ⦄ :=
  index_loop body (fun k x => if k = 0 then x = s else J x) post _ _ s (by simp) rfl
    (fun k it it' x c e u => by
      obtain rfl : k = 0#usize := UScalar.eq_of_val_eq (by simp; omega)
      obtain rfl : x = s := u
      exact h it it' e)
    fun it it' x e u => h' it it' x e (by rwa [if_neg (by omega)] at u)
theorem first_of {α : Type} {v : alloc.vec.Vec α} {a} (h : v.val = [a]) : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v 0#usize = ok a := by
  obtain ⟨x, u, hx⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v 0#usize (by simp [h]))
  rw [alloc.vec.Vec.index_slice_index, u, hx]; simp [h]
theorem cut_byte (hw : Usize.max = 2 ^ 64 - 1) {forms : alloc.vec.Vec (alloc.vec.Vec pack.Vector)} {f} (h : forms.val = [f]) (hf : f.val = [oneByte]) {y :
    Slice U8} {c}
    (hy : bytes y.val = [c]) : wire.Cut.of forms.deref y ⦃ r => ∃ x, r = some x ∧ CutIs x [1] [c] ⦄ := by
  refine spec_mono (of_spec hw forms.deref (ls := [[([], 1)]]) ?_ (by simp) (by simp [sizeOf', Form.size]) y) fun r u => ?_
  · rw [show forms.deref.val = forms.val from Slice.from_val .., h]
    exact .cons ⟨hf ▸ shaped_octets ⟨rfl, rfl, rfl⟩, by simp [hf]⟩ .nil
  · rw [hy, if_pos (by simp [cutBy, pieces, Form.size, MoulinMajority.pack])] at u
    simpa [sizeOf', Form.size] using u
variable [X : moulin_majority.Ext] (hw : Usize.max = 2 ^ 64 - 1) {ch : channel.Channel} {y : Slice U8} {c d : Fin 256}
include hw
theorem cut_heard (g : group.Group) (size : g.size = ok 3#usize) (hy : bytes y.val = [1, 0, 0, 0, c, d]) :
    wire.Landed.cut (vecOf [heard]) g 0#usize y ⦃ r => ∃ x, r = some x ∧ x.fields = vecOf [heard] ∧ CutIs x.common [1] [c] ⦄ := by
  have ly : y.val.length = 6 := by simpa using congrArg List.length hy
  unfold wire.Landed.cut wire.Landed.cut_loop
  refine spec_bind (parts_spec y hw) ?_
  rintro a ⟨s, e, ea, hs, he⟩
  rw [hy, ly] at he; rw [ly] at hs
  have hs : s.val = 4 := hs
  have he : e.val = 5 := by rw [he, hs]; rfl
  step as ⟨s', es⟩; step as ⟨e', ee⟩
  obtain rfl : s = s' := by simp [es, ea]
  obtain rfl : e = e' := by simp [ee, ea]
  refine spec_bind (once _ (by simp) _ (fun x => (∃ f, x.1.val = [f] ∧ f.val = [oneByte]) ∧ ∃ f, x.2.val = [f] ∧ f.val = [oneByte])
    (fun x => (∃ f, x.1.val = [f] ∧ f.val = [oneByte]) ∧ ∃ f, x.2.val = [f] ∧ f.val = [oneByte]) ?_ ?_) ?_
  · intro it it' u
    simp only [wire.Landed.cut_loop.body, u, bind_tc_ok, uncurry_apply_pair, first_of (vecOf_val [heard] _), size]
    refine spec_bind (Pₘ := fun r : alloc.vec.Vec pack.Vector => r.val = [oneByte]) ?_ fun v hv => ?_
    · simp only [wire.Field.common, route_eq, heard, bind_tc_ok, reduceCtorEq, decide_false, decide_true, Bool.false_eq_true, if_false, if_true, first_of
        (vecOf_val _ _)]
      exact spec_mono (forms_extend _ _ (by simp [alloc.vec.Vec.deref, hw])) fun r u => by simpa [alloc.vec.Vec.deref] using u
    step as ⟨all, hall⟩
    refine spec_bind (Pₘ := fun r : alloc.vec.Vec pack.Vector => r.val = [oneByte]) ?_ fun w hw' => ?_
    · simp only [wire.Field.private, wire.Field.piece, wire.Field.sources, heard, bind_tc_ok, first_of (vecOf_val _ _), forms_clone]
      refine spec_bind (Pₘ := fun r : alloc.vec.Vec Usize => r.val = []) (never _ rfl _ _ fun it it' u => ?_) fun o ho => never _ (by simp [ho]) _ _ fun it
          it' u => ?_
      · simp only [wire.Field.sources_loop.body, u, bind_tc_ok]; exact (spec_ok _).2 ⟨_, rfl, rfl⟩
      · simp only [wire.Field.private_loop.body, u, bind_tc_ok]; exact (spec_ok _).2 ⟨_, rfl, vecOf_val ..⟩
    step as ⟨own, hown⟩
    exact ⟨_, rfl, ⟨v, by simpa using hall, hv⟩, w, by simpa using hown, hw'⟩
  · rintro it it' ⟨p, q⟩ u h
    simp only [wire.Landed.cut_loop.body, u, bind_tc_ok]; exact (spec_ok _).2 ⟨_, rfl, h⟩
  rintro ⟨all, own⟩ ⟨⟨f, a1, a2⟩, f', b1, b2⟩
  simp only [uncurry_apply_pair]
  step as ⟨t, ht⟩
  refine spec_bind (cut_byte hw a1 a2 (c := c) (by rw [ht, bytes_slice, hy, hs, he]; rfl)) ?_
  rintro _ ⟨x, rfl, hx⟩
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
  step as ⟨t', ht'⟩
  refine spec_bind (cut_byte hw b1 b2 (c := d) (by rw [ht', bytes_drop, hy, he]; rfl)) ?_
  rintro _ ⟨x', rfl, -⟩
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
  exact (spec_ok _).2 ⟨_, rfl, rfl, hx⟩
theorem test_heard (hf : ch.fields = vecOf [heard]) (me : ch.me = 0#usize) (size : ch.group.size = ok 3#usize) (hy : bytes y.val = [1, 0, 0, 0, c, d]) :
    ch.test y ⦃ r => ∃ x, r = (.Ok x, closed ch) ∧ x.fields = vecOf [heard] ∧ CutIs x.common [1] [c] ⦄ := by
  unfold channel.Channel.test
  have ne : alloc.vec.Vec.is_empty Global (vecOf [heard]) = ok false := by unfold alloc.vec.Vec.is_empty; simp
  simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, uncurry_apply_pair, hf, me, ne, Bool.false_eq_true, not_false_eq_true,
    decide_true, req_true, go_on, size]
  refine spec_bind (cut_heard hw _ size hy) ?_
  rintro _ ⟨x, rfl, e, hx⟩
  simp only [channel.Channel.pair_keys_due, secret_deref, bind_tc_ok, is_empty_eq]
  refine spec_bind (Pₘ := fun r : wire.Landed × Usize => r.1 = x ∧ r.2.val ≤ 1) (by split <;> simp [e]) ?_
  rintro ⟨x', n⟩ ⟨u, hn⟩
  obtain rfl : x = x' := u.symm
  simp only [uncurry_apply_pair]
  refine spec_bind (Pₘ := fun r => r = (x, true, 3#usize)) ?_ ?_
  · unfold channel.Channel.test_loop
    refine index_loop _ (fun _ s => s = (true, 3#usize)) _ _ _ _ (by simp) rfl ?_ ?_
    · rintro k it it' _ hk u rfl
      obtain rfl : k = 0#usize := UScalar.eq_of_val_eq (by simp at hn ⊢; omega)
      simp only [channel.Channel.test_loop.body, u, bind_tc_ok, uncurry_apply_pair, e, first_of (vecOf_val [heard] _), route_eq, show heard.route = .Word
          from rfl, reduceCtorEq,
        decide_false, Bool.false_eq_true, if_false]
      exact (spec_ok _).2 ⟨_, rfl, rfl⟩
    · rintro it it' _ u rfl
      simp only [channel.Channel.test_loop.body, u, bind_tc_ok]; exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  rintro _ rfl
  simp only [uncurry_apply_pair, req_true, go_on, bind_tc_ok, if_true]
  exact (spec_ok _).2 ⟨x, by rw [closed, me], e, hx⟩
omit X in
/-- On a channel in round 5 that waits for the two bytes, the inner round returns and sends the byte 7. -/
theorem round_sends (T : Tables) (p : prepare.Prepare Unit) (hf : p.early.ch.fields = vecOf [heard]) (me : p.early.ch.me = 0#usize) (size :
    p.early.ch.group.size = ok 3#usize)
    (five : p.early.ch.round = 5#usize) (tail : p.early.ch.tail.val ≠ []) (hd : (show Octets from p.draw).val = []) (hs : p.stage
        = .Early ())
    (hy : bytes y.val = [1, 0, 0, 0, c, d]) : prepare.Prepare.round (X := T.ext) sevens p y ⦃ q => ∃ m, q.1 = .Ok (.Send m) ∧ bytes m.val = [7] ⦄ := by
  have take : channel.Channel.take (X := T.ext) p.early.ch y ⦃ r => ∃ x, r.1 = .Ok x ∧ x.fields = vecOf [heard] ∧ CutIs x.common [1] [c] ∧ r.2.round =
      6#usize ∧ r.2.me = 0#usize ⦄ := by
    unfold channel.Channel.take
    refine spec_bind (test_heard (X := T.ext) hw hf me size hy) ?_
    rintro _ ⟨x, rfl, e, hx⟩
    simp only [uncurry_apply_pair, go_on, bind_tc_ok]
    refine spec_bind hx.all_spec fun s _ => spec_bind (chained_tail T _ _ _ (by rwa [show (closed p.early.ch).tail.deref.val = _ from Slice.from_val ..]))
        fun v _ => ?_
    have : (closed p.early.ch).round.val = 5 := congrArg (·.val) five
    step as ⟨n, hn⟩
    exact ⟨x, rfl, e, hx, UScalar.eq_of_val_eq (by rw [hn, this]; rfl), me⟩
  obtain ⟨⟨_, ch⟩, et, x, rfl, e, hx, six, me'⟩ := spec_imp_exists take
  obtain ⟨last, el, -⟩ := spec_imp_exists (hx.at_spec (n := 0#usize) (by simp))
  obtain ⟨⟨m, ch'⟩, es, hm, -⟩ := spec_imp_exists (send_one (X := T.ext) ch (fields := vecOf [told]) (entries := vecOf [vecOf [7#u8]]) (v := oneByte)
      (vecOf_val ..) (vecOf_val ..) (.inr rfl)
    (by rw [me']; simp [told, nats]) (form := vecOf [oneByte]) (by rw [me']; simp [told]) (vecOf_val ..) ⟨by simp [oneByte], rfl, rfl⟩ (by simp))
  have z : (alloc.vec.Vec.len x.fields - 1#usize : Result Usize) = ok 0#usize := by
    obtain ⟨r, u, hr⟩ := spec_imp_exists (UScalar.sub_spec (x := alloc.vec.Vec.len x.fields) (y := 1#usize) (by simp [e]))
    rw [u, show r = 0#usize from UScalar.eq_of_val_eq (by simp [hr.1, e])]
  dsimp only at six
  unfold prepare.Prepare.round prepare.Prepare.step prepare.Prepare.land prepare.Prepare.send
  simp only [core.mem.replace, hs, five, six, if_false, et, bind_tc_ok,
      uncurry_apply_pair, go_on, z, el,
    secret_deref, is_empty_eq, hd, decide_true, if_true, sevens, show ¬ (5#usize = 1#usize)
        by decide, show ¬ (6#usize = 2#usize) by decide,
    show ¬ (6#usize = 3#usize) by decide, show ¬ (6#usize = 4#usize) by decide]
  erw [es]
  simp only [bind_tc_ok, uncurry_apply_pair, Bool.false_eq_true, if_false]
  exact (spec_ok _).2 ⟨m, rfl, by rw [show m.val = _ from hm]; rfl⟩
end Refine.MoulinSealed
