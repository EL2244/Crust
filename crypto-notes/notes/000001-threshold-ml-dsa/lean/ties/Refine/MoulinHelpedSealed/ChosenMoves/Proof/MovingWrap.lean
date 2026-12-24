import Refine.MoulinHelpedSealed.Layer.Main
import Refine.MoulinHelped.Proof.Reshare.Claim
import Refine.MoulinHelped.Proof.Committee.Small
import Rust.MoulinHelpedAbove.Funs
/-! # The wrapper of helped Moulin around its resharing -/
noncomputable section
namespace Refine.HelpedLayer
open Rust hiding le span_loop slice_eq array_eq
open MoulinHelped hiding inner
open Classical Common MoulinMajority Refine.Moulin Refine.Helped Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} {R : Reading G} {i : Party G} {keys : Party G → Dig} {hedge : Dig} {olds news : List (Party G)} {s : moulin_helped.sealed.Reshare} {due}
  {incoming cut : Slice U8}

/-- The erasure of keys returns, and changes the pair keys alone. -/
theorem forget_ok {x : moulin_helped.reshare.Reshare} (S : Seated R x.ch olds news i keys) : ∃ k, x.forget = ok { x with ch := { x.ch with pair_keys := k } } := by
  obtain ⟨a, b, c⟩ := S.grouped.lengths
  have kv := key_val; have big := usize_big
  have ln : (show Octets from x.ch.pair_keys).val.length = 64 * (olds ++ news).length := by rw [← bytes_length, S.keys, flat_length]
  rw [List.length_append] at ln
  have : x.forget ⦃ r => ∃ k, r = { x with ch := { x.ch with pair_keys := k } } ⦄ := by
    unfold moulin_helped.reshare.Reshare.forget
    refine spec_bind (Pₘ := fun q : Usize => q.val ≤ olds.length + news.length) ?_ fun q q1 => ?_
    · split
      · exact spec_mono S.grouped.size_spec fun q e => by rw [e, List.length_append]
      · exact (spec_ok _).2 (by scalar_tac)
    refine spec_bind (Pₘ := fun _ => True) ?_ fun u _ => ?_
    · unfold channel.Channel.is_party
      exact spec_bind S.grouped.size_spec fun _ _ => (spec_ok _).2 trivial
    refine spec_bind (Pₘ := fun n : Usize => n.val ≤ 64 * q.val) ?_ fun n en => ?_
    · split
      · step as ⟨n, e⟩; rw [e, kv]
      · exact (spec_ok _).2 (by simp)
    refine spec_bind (Pₘ := fun _ => True) ?_ fun k _ => (spec_ok _).2 ⟨k, rfl⟩
    unfold moulin_helped.reshare.Reshare.forget_loop
    refine index_loop _ (fun _ (k : alloc.vec.Vec U8) => k.val.length = 64 * (olds.length + news.length)) _ _ _ _ (by simp) ln ?_ ?_
    · intro m it it' k hm e I0
      have : m.val < k.val.length := by rw [I0]; have : m.val < n.val := hm; omega
      simp only [moulin_helped.reshare.Reshare.forget_loop.body, e, bind_tc_ok, secret_deref_mut, uncurry_apply_pair]
      step as ⟨_, back, _, eb⟩
      refine ⟨_, rfl, ?_⟩
      rw [eb, alloc.vec.Vec.set_val_eq, List.length_set, I0]
    · intro it it' k e I0
      simp only [moulin_helped.reshare.Reshare.forget_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, trivial⟩
  obtain ⟨_, e, k, rfl⟩ := spec_imp_exists this
  exact ⟨k, e⟩
/-- A round is the step, and in round 6 the erasure after it. -/
theorem round_after [moulin_majority.Ext] {r s₁ z} (e : s.step incoming = ok (r, s₁)) (f : s₁.inner.ch.round.val = 6 → s₁.inner.forget = ok z) :
    s.round incoming = ok (r, if s₁.inner.ch.round.val = 6 then { s₁ with inner := z } else s₁) := by
  unfold moulin_helped.sealed.Reshare.round
  simp only [e, bind_tc_ok, uncurry_apply_pair]
  by_cases c : s₁.inner.ch.round.val = 6
  · rw [if_pos (UScalar.eq_of_val_eq c), if_pos c, f c, bind_tc_ok]
  · rw [if_neg fun u => c (by rw [u]; rfl), if_neg c]
/-- A reply that fails an outer test ends both calls. -/
theorem moved_refuses (L : LayerClaim R i keys hedge) {a} (S : Seated R s.inner.ch olds news i keys) (hl : R.listed = olds ++ news) (W : Waits s.layer due)
    (T : Tested R i keys hedge due (bytes incoming.val) (.inl a)) (h : s.idle = true → due ≠ none ∧ s.inner.ch.round.val < 2 ^ 32) : letI := R.X.ext
    (∃ z, s.round incoming = ok (.Err a, z)) ∧ s.confirm incoming = ok (.Err a) := by
  let _ := R.X.ext
  have S' : Seated R (closed s.inner.ch) olds news i keys := ⟨S.rising, S.few, S.old, S.new, S.number, S.me, S.keys⟩
  obtain ⟨k, ek⟩ := forget_ok (x := { s.inner with ch := closed s.inner.ch }) S'
  refine ⟨?_, ?_⟩
  · have : ∃ l b, s.step incoming = ok (.Err a, ⟨{ s.inner with ch := closed s.inner.ch }, l, b⟩) := by
      unfold moulin_helped.sealed.Reshare.step
      split
      · next c =>
        obtain ⟨d, rfl⟩ := Option.ne_none_iff_exists'.1 (h c).1
        obtain ⟨⟨r, l, ch⟩, e, rfl, rfl, -⟩ := spec_imp_exists (L.idle _ _ _ _ _ (s.inner.ch.round = 5#usize) incoming _ S hl W (h c).2 T)
        exact ⟨l, true, by simp only [e, bind_tc_ok, uncurry_apply_pair, go_off, go_back]⟩
      · exact ⟨{ s.layer with due := alloc.vec.Vec.new U8 }, false, by simp only [take_err L S hl W T, bind_tc_ok, uncurry_apply_pair, go_off, go_back]⟩
    obtain ⟨l, b, e⟩ := this
    exact ⟨_, round_after e fun _ => ek⟩
  · unfold moulin_helped.sealed.Reshare.confirm
    simp only [take_err L S hl W T, bind_tc_ok, uncurry_apply_pair, go_off, go_back]
/-- A reply that passes goes to the inner call, whose message is sealed. An old party whose inner session ends goes on to tag. -/
theorem moved_passes (L : LayerClaim R i keys hedge) {inner} {tail : Octets} (S : Seated R s.inner.ch olds news i keys) (hl : R.listed = olds ++ news)
    (W : Waits s.layer due) (T : Tested R i keys hedge due (bytes incoming.val) (.inr (inner, bytes tail.val))) (C : Cuts incoming cut inner) : letI := R.X.ext
    let x : moulin_helped.reshare.Reshare := { s.inner with ch := { s.inner.ch with tail := tail } }; let y := { s.layer with due := alloc.vec.Vec.new U8 }
    s.confirm incoming = x.confirm cut ∧ ∀ keys' q, s.idle = false → LayerClaim R i keys' hedge → x.round cut = .ok q →
      (∀ m, (q.1 = .Ok (.Send m) ∨ ∃ u, q.1 = .Ok (.Done u m)) → Fits R i keys' q.2.ch olds news m) → s.step incoming ⦃ r => r.2.inner = q.2 ∧ match q.1 with
        | .Err a => r.1 = .Err a
        | .Ok (.Send m) => ∃ out, r.1 = .Ok (.Send out) ∧ r.2.idle = false ∧ Leaves R i keys' hedge q.2.ch olds news false (bytes m.val) (bytes out.val) y r.2.layer
        | .Ok (.Done u m) => ∃ out, r.1 = .Ok (if u.isNone then .Send out else .Done u out) ∧ r.2.idle = u.isNone ∧
            Leaves R i keys' hedge q.2.ch olds news false (bytes m.val) (bytes out.val) y r.2.layer ⦄ := by
  obtain ⟨n, e, c⟩ := take_ok L S hl W T C
  unfold moulin_helped.sealed.Reshare.step moulin_helped.sealed.Reshare.confirm
  simp only [e, bind_tc_ok, uncurry_apply_pair, go_on, c]
  refine ⟨trivial, fun keys' q id L' hq F => ?_⟩
  simp only [id, Bool.false_eq_true, if_false, hq, bind_tc_ok]
  rcases q with ⟨(m | ⟨u, m⟩) | a, p⟩ <;> simp only [bind_tc_ok, uncurry_apply_pair, go_on, go_off, go_back]
  · exact spec_bind (L'.send _ _ _ _ _ false m (F m (.inl rfl)) W.spent) fun ⟨_, _⟩ h => (spec_ok _).2 ⟨rfl, _, rfl, rfl, h⟩
  · refine spec_bind (L'.send _ _ _ _ _ false m (F m (.inr ⟨_, rfl⟩)) W.spent) fun ⟨v, l⟩ h => ?_
    have on : l.on = true := by
      unfold Leaves at h; split at h
      exacts [h.2.1.1, (congrArg (·.on) h.2).trans W.1]
    cases u with
    | none => simp only [uncurry_apply_pair, core.option.Option.is_none, sealed.party.Layer.is_on, on, Option.isNone_none, if_true, bind_tc_ok]; exact (spec_ok _).2 ⟨rfl, _, rfl, rfl, h⟩
    | some u => simp only [uncurry_apply_pair, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false, bind_tc_ok]; exact (spec_ok _).2 ⟨rfl, _, rfl, rfl, h⟩
  · exact (spec_ok _).2 ⟨rfl, rfl⟩
/-- An old party that only tags moves the hash on and seals an empty message, the last one in round 6. -/
theorem moved_idles (L : LayerClaim R i keys hedge) {inner list d} (S : Seated R s.inner.ch olds news i keys) (hl : R.listed = olds ++ news) (id : s.idle = true)
    (W : Waits s.layer (some d)) (rd : s.inner.ch.round.val < 2 ^ 32) (T : Tested R i keys hedge (some d) (bytes incoming.val) (.inr (inner, list))) : letI := R.X.ext
    let last := decide (s.inner.ch.round.val = 5)
    ∃ out c l, s.step incoming = ok (.Ok (if last then .Done none out else .Send out), ⟨{ s.inner with ch := c }, l, !last⟩) ∧
      c = { s.inner.ch with tail := c.tail, view := c.view, round := c.round } ∧ c.round.val = s.inner.ch.round.val + 1 ∧
      digest c.view = R.X.hashOf "view" [bytes s.inner.ch.view.val, (unframe inner).1, list] ∧ Seals R i keys hedge c olds news last [] (bytes out.val) s.layer l := by
  let _ := R.X.ext
  have el : decide (s.inner.ch.round = 5#usize) = decide (s.inner.ch.round.val = 5) := decide_eq_decide.2 ⟨fun u => by rw [u]; rfl, fun u => UScalar.eq_of_val_eq u⟩
  obtain ⟨⟨r, l, c⟩, e, out, rfl, a₁, -, a₂, a₃, a₄⟩ := spec_imp_exists (L.idle _ _ _ _ _ (s.inner.ch.round = 5#usize) incoming _ S hl W rd T)
  refine ⟨out, c, l, ?_, a₁, a₂, a₃, el ▸ a₄⟩
  unfold moulin_helped.sealed.Reshare.step
  simp only [id, if_true, e, bind_tc_ok, uncurry_apply_pair, go_on, ← el]
  by_cases u : s.inner.ch.round = 5#usize <;> simp [u]

theorem loop_same (it old new b) : moulin_helped.sealed.Reshare.task_loop0 it old new b = sealed.party.Reshare.task_loop0 it old new b := rfl
/-- A resharing takes two committees of this form with no key in common, and a task with the part sealed. -/
theorem moved_task (L : LayerClaim R i keys hedge) (task : Slice U8) {old : committee.Shared} {new n n'} (h : KeysIn old.committee n) (h' : KeysIn new n') (o₁ : Ours old.committee) (o₂ : Ours new) :
    letI := R.X.ext; let apart := ∀ a ∈ Finset.Icc 1 n', ∀ b ∈ Finset.Icc 1 n, keyOf new a ≠ keyOf old.committee b
    (¬ apart ∨ ¬ encode [text "sealed"] <:+ bytes task.val → moulin_helped.sealed.Reshare.task task old new = ok (.Err .Task)) ∧
    ∀ (inner : Slice U8) o, apart → bytes task.val = bytes inner.val ++ encode [text "sealed"] → committee.Task.read_reshare inner old new = .ok o →
      moulin_helped.sealed.Reshare.task task old new = o.elim (.ok (.Err .Task)) fun t => .Ok <$> sealed.sealed_task t := by
  intro apart
  obtain ⟨m, em, hm⟩ := spec_imp_exists (n_raw new (by have := h'.2.1; omega))
  rw [h'.2.2] at hm
  have l' : n' < 256 := h'.2.2 ▸ Fin.isLt _
  obtain ⟨m1, e1, h1⟩ := spec_imp_exists (show (m + 1#usize : Result Usize) ⦃ r => r.val = n' + 1 ⦄ by step as ⟨r, e⟩; omega)
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (apart_loop h h' true h1)
  have no : moulin_majority.require false .Task = ok (.Err .Task) := rfl
  have yes : moulin_majority.require true .Task = ok (.Ok ()) := rfl
  unfold moulin_helped.sealed.Reshare.task
  simp only [Own.ours_eq, decide_eq_true o₁, decide_eq_true o₂, if_true, bind_tc_ok, em, e1, loop_same, eb]
  refine ⟨fun c => ?_, fun inner o c e ho => ?_⟩
  · by_cases d : apart
    · simp only [hb.2 ⟨rfl, d⟩, yes, task_err L (c.resolve_left (· d)), bind_tc_ok, go_on, go_off, go_back]
    · simp only [Bool.eq_false_iff.2 fun u => d (hb.1 u).2, no, bind_tc_ok, go_off, go_back]
  · simp only [hb.2 ⟨rfl, c⟩, yes, task_ok L e, bind_tc_ok, go_on, ho]
    cases o
    · rfl
    · exact bind_pure_comp _ _
/-- An old party draws as such, must stand at the place of its share, and hands the share to the inner session. -/
theorem moved_give (L : LayerClaim R i keys hedge) {share new kem task x u o} (hw : moulin_helped.committee.whole share = ok true) : letI := R.X.ext
    moulin_helped.sealed.Reshare.task task share.public new = .ok o → match o with
    | .Err a => moulin_helped.sealed.Reshare.give share new kem task x ⦃ r => r = .Err a ⦄
    | .Ok t => ∀ held (drawn : Octets) q, Sized R.X.K → SourceIs x hedge u → R.key i = (R.X.K.gen (digest kem)).1 → R.purpose = [kindByte t.group.kind, 0] →
      bytes drawn.val = drawnBytes R i keys hedge u → prepare.placed share t.group = .ok held →
      pairs.Greeting.sealed t share.public.committee new false kem held drawn.deref = .ok q → match q with
      | .Err a => moulin_helped.sealed.Reshare.give share new kem task x ⦃ r => r = .Err a ⦄
      | .Ok z => ∀ b, t.group.point z.1.me = .ok b → ∀ p m, b = share.index → moulin_helped.reshare.Reshare.new t share.public new z = .ok (p, m) →
          moulin_helped.sealed.Reshare.give share new kem task x ⦃ r => ∃ y, r = .Ok (⟨{ p with held := (share.mod_p, share.mod_q) }, y, false⟩, m) ∧ Waits y none ⦄ := by
  intro ho
  unfold moulin_helped.sealed.Reshare.give
  rw [hw, bind_tc_ok, show moulin_majority.require true .Task = ok (.Ok ()) from rfl, bind_tc_ok, go_on, bind_tc_ok]
  dsimp only
  rw [ho]
  rcases o with t | a
  · intro held drawn q hK hx hk hp hd hh hq
    obtain ⟨v, ev, hv⟩ := kem_eq hK kem
    simp only [bind_tc_ok, go_on, hh, ev, draw_eq L (joins := false) hx (hv.trans hk.symm) hp hd, Moulin.secret_deref, Moulin.secret_new, hq]
    rcases q with ⟨c, g, f⟩ | a
    · intro b hb p m e hn
      simp only [go_on, bind_tc_ok, uncurry_apply_pair, show t.group.point c.me = ok b from hb]
      rw [decide_eq_true e, show moulin_majority.require true .Task = ok (.Ok ()) from rfl]
      simp only [go_on, bind_tc_ok, uncurry_apply_pair, hn]
      refine spec_bind (to_vec' _ (fun _ => rfl) _) fun a ea => spec_bind (to_vec' _ (fun _ => rfl) _) fun c ec => ?_
      obtain rfl : a = share.mod_p := alloc.vec.Vec.ext _ _ (ea.trans (deref_val _))
      obtain rfl : c = share.mod_q := alloc.vec.Vec.ext _ _ (ec.trans (deref_val _))
      simp only [sealed.party.Layer.new, empty_eq, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, rfl⟩
    · simp only [go_off, go_back, bind_tc_ok]; exact (spec_ok _).2 rfl
  · simp only [go_off, go_back, bind_tc_ok]; exact (spec_ok _).2 rfl
/-- A new party draws under the other purpose. -/
theorem moved_take (L : LayerClaim R i keys hedge) {old new kem task x u o} : letI := R.X.ext
    moulin_helped.sealed.Reshare.task task old new = .ok o → match o with
    | .Err a => moulin_helped.sealed.Reshare.take old new kem task x ⦃ r => r = .Err a ⦄
    | .Ok t => ∀ (drawn : Octets) q, Sized R.X.K → SourceIs x hedge u → R.key i = (R.X.K.gen (digest kem)).1 → R.purpose = [kindByte t.group.kind, 1] →
      bytes drawn.val = drawnBytes R i keys hedge u → pairs.Greeting.sealed t old.committee new true kem (alloc.vec.Vec.new U8) drawn.deref = .ok q → match q with
      | .Err a => moulin_helped.sealed.Reshare.take old new kem task x ⦃ r => r = .Err a ⦄
      | .Ok z => ∀ p m, moulin_helped.reshare.Reshare.new t old new z = .ok (p, m) →
          moulin_helped.sealed.Reshare.take old new kem task x ⦃ r => ∃ y, r = .Ok (⟨p, y, false⟩, m) ∧ Waits y none ⦄ := by
  intro ho
  unfold moulin_helped.sealed.Reshare.take
  rw [ho]
  rcases o with t | a
  · intro drawn q hK hx hk hp hd hq
    obtain ⟨v, ev, hv⟩ := kem_eq hK kem
    simp only [bind_tc_ok, go_on, ev, draw_eq L (joins := true) hx (hv.trans hk.symm) hp hd, Moulin.secret_deref, empty_eq, hq]
    rcases q with z | a
    · intro p m hn
      simp only [go_on, bind_tc_ok, uncurry_apply_pair, hn, sealed.party.Layer.new, empty_eq]
      exact (spec_ok _).2 ⟨_, rfl, rfl, rfl⟩
    · simp only [go_off, go_back, bind_tc_ok]; exact (spec_ok _).2 rfl
  · simp only [go_off, go_back, bind_tc_ok]; exact (spec_ok _).2 rfl
end Refine.HelpedLayer
