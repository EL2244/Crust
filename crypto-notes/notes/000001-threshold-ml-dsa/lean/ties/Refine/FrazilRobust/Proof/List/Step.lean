import Refine.FrazilRobust.Proof.List.Release
/-! # Release and Step -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.sources (Want Expanded)
open frazil_robust.holder (Holder)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof.Lists (mem_rising rising_sorted rising_nodup umax shl_one grown push_at deref_mut_spec mapM_take nats_at copy_eq
  try_inj bind_some pure_some pure_ok)
open Refine.Frazil.Shelf (index_eq index_eq' index_mut_eq index_mut_eq' slice_index_eq vec_ext bytes_eq ident_inj)
set_option linter.unusedSectionVars false

open frazil_robust.list (Seeds Pass)
open Refine.Frazil.Proof.Lists (Spot spot kSpots pSpots flat_split flat_length kSpots_length pSpots_length nats_take_succ kitAt_lt seedAt_spec
  keeperKeyAt_spec keeperBlindAt_spec bit_spec slice_mid own_pair isSix_at elK_at)

theorem bind_first {α β : Type} {x : Try α} {f : α → Try β} {z} (e : (x >>= f) = some z) : ∃ y, x = some y := by
  obtain ⟨_, e, -⟩ | ⟨_, e, -⟩ := bind_some.1 e <;> exact ⟨_, e⟩
theorem ok_bind {α β : Type} (a : α) (f : α → Try β) : @bind Try _ _ _ (some (.ok a)) f = f a := rfl
theorem error_bind {α β : Type} (e : Abort) (f : α → Try β) : @bind Try _ _ _ (some (.error e)) f = some (.error e) := rfl
/-- The terms for keepers, the tag and the bodies. -/
def released (aes : Cipher) (h : Holder) (m : Shelf) (o : Opened) (told : List ℕ) : Try (Opened × Bytes) := do
  let v ← o.keepers aes h
  let b ← v.1.inTurn (fun o _ => o.body aes h m) told
  pure (b.1, v.2 ++ b.2)
theorem message_eq (aes h m) (o o' : Opened) (c told) : message aes h m o o' c told = (do
    let u ← (if o.bodies.length = 0 ∧ told ≠ [] then o'.coinKeys h else pure (o', []))
    let w ← (if told ≠ [] then released aes h m u.1 told else pure (u.1, []))
    let x ← w.1.masks h o.picks.length c
    pure (u.2 ++ w.2 ++ x.2, x.1, o.marked m o.picks.length c)) := by
  by_cases q : told = []
  · simp [message, q, Opened.inTurn]
  · simp [message, q, released]
theorem grow {a b c k : ℕ} (h1 : a ≤ c + 2532 * k) (h2 : b ≤ a + 2532) : b ≤ c + 2532 * (k + 1) := by
  rw [Nat.mul_succ, ← Nat.add_assoc]; exact h2.trans (Nat.add_le_add_right h1 _)
theorem held_next {m : Shelf} {o o' : Opened} {n k : ℕ} (h : Held m o n) (hk : k < n) (e : o'.positions = o.positions) (e' : o'.bodies.length = o.bodies.length + k) :
    Held m o' 1 := fun x hx => h x (by
  rw [e, e', ← List.drop_drop] at hx
  obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 hx
  simp only [List.length_drop] at hi
  exact List.mem_take_iff_getElem.2 ⟨k + i, by simp; omega, by simp [Nat.add_assoc]⟩)

theorem held_markKit (m : Shelf) (x : Ident) (k) (first : Bytes) : ((m.markKit x k).held first).map (·.attempts) = (m.held first).map (·.attempts) := by
  have e (f : stock.Held → stock.Held) (hf : ∀ h, (f h).digest = h.digest ∧ (f h).attempts = h.attempts) (b : ℕ) :
      (Shelf.held (m.modify b f) first).map (·.attempts) = (m.held first).map (·.attempts) := by
    have d : (m.modify b f).map (fun h => bytes h.digest.val) = m.map fun h => bytes h.digest.val := List.ext_getElem? fun i => by
      simp only [List.getElem?_map, List.getElem?_modify, Option.map_eq_map, Option.map_map]
      congr 1; funext h; by_cases c : b = i <;> simp [c, (hf h).1]
    have : Shelf.batch (m.modify b f) first = m.batch first := by
      have g (l : Shelf) : l.batch first = (l.map fun h => bytes h.digest.val).findIdx? fun d => first <+: d := by rw [List.findIdx?_map]; rfl
      rw [g, g, d]
    rw [Shelf.held, Shelf.held, this]
    rcases m.batch first with _ | i
    · rfl
    · simp only [Option.bind_some, List.getElem?_modify, Option.map_eq_map, Option.map_map]
      congr 1; funext h; by_cases c : b = i <;> simp [c, (hf h).2]
  unfold Shelf.markKit Shelf.change
  rcases m.batch x.1 with _ | b
  exacts [rfl, e (kitTo k x.2) (fun _ => ⟨rfl, rfl⟩) b]
theorem marked_mark (m : Shelf) (o : Opened) (i c : ℕ) (x : Ident) : (o.marked m i c).attemptMark x = m.attemptMark x := by
  unfold Opened.marked
  generalize (o.positions.drop i).take c = L
  induction L generalizing m with
  | nil => rfl
  | cons y L ih =>
    have a (l : Shelf) : l.attemptMark x = ((l.held x.1).map (·.attempts)).bind fun v => v.val[x.2]?.join.map (·.mark) := by
      unfold Shelf.attemptMark Shelf.attempt; cases l.held x.1 <;> simp [Function.comp_def]
    rw [List.foldl_cons, ih, a, a, held_markKit]
theorem markKit_fit {g} {m : Shelf} (h : FitShelf g m) (x : Ident) (k) : FitShelf g (m.markKit x k) := by
  unfold Shelf.markKit Shelf.change
  rcases m.batch x.1 with _ | b
  · exact h
  have mem {y} (hy : y ∈ m.modify b (kitTo k x.2)) : ∃ z ∈ m, y = z ∨ y = kitTo k x.2 z := by
    obtain ⟨i, e⟩ := List.mem_iff_getElem?.1 hy
    rw [List.getElem?_modify] at e
    obtain ⟨z, ez, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨z, List.mem_of_getElem? ez, by split <;> simp⟩
  refine ⟨by simpa using h.1, fun y hy => ?_, ?_, fun a ha c hc => ?_⟩
  · obtain ⟨z, hz, rfl | rfl⟩ := mem hy
    · exact h.2.1 _ hz
    have f := h.2.1 _ hz
    refine ⟨f.source, f.attempts, ⟨by simpa [kitTo] using f.kits.1, fun a ha => ?_⟩, f.coins⟩
    obtain ⟨i, e⟩ := List.mem_iff_getElem?.1 ha
    simp only [kitTo, Frazil.Shelf.alter_val, List.getElem?_modify] at e
    obtain ⟨u, eu, e⟩ := Option.map_eq_some_iff.1 e
    split at e
    · obtain ⟨w, rfl, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
      exact f.kits.2 w (List.mem_of_getElem? eu)
    · exact f.kits.2 a (e ▸ List.mem_of_getElem? eu)
  · have : (m.modify b (kitTo k x.2)).map (fun h => (bytes h.digest.val).take 8) = m.map fun h => (bytes h.digest.val).take 8 := List.ext_getElem? fun i => by
      simp only [List.getElem?_map, List.getElem?_modify, Option.map_eq_map, Option.map_map]
      congr 1; funext h; by_cases c : b = i <;> simp [c, kitTo]
    exact this ▸ h.2.2.1
  · obtain ⟨u, hu, e | e⟩ := mem ha <;> obtain ⟨v, hv, e' | e'⟩ := mem hc <;> rw [e, e'] <;> exact h.2.2.2 u hu v hv
theorem marked_fit {g} {m : Shelf} (h : FitShelf g m) (o : Opened) (i c : ℕ) : FitShelf g (o.marked m i c) := by
  unfold Opened.marked
  generalize (o.positions.drop i).take c = L
  induction L generalizing m with
  | nil => exact h
  | cons y L ih => exact ih (markKit_fit h _ _)

variable [X : Ext]
theorem release_spec {aes} (W : Words64) {h : Holder} (hh : FitHolder h) (st : stock.Stock) (l : list.List) (seeds : Slice Seeds) (out : alloc.vec.Vec U8)
    {told x} (hm : FitShelf h.share.group st.val) (m : Mid h.share.group h.keys.me.val l) (hs : Seeded' aes h (tale l.story) l.bodies.val.length seeds.val)
    (h0 : 0 < seeds.val.length) (ht : told.length = seeds.val.length) (hn : l.story.numbers.val.length = l.bodies.val.length + seeds.val.length)
    (hl : l.story.numbers.val.length ≤ l.numbers.val.length) (held : Held st.val (raw l) seeds.val.length) (ho : out.val.length < 2 ^ 47)
    (hp : ∀ x ∈ (raw l).sent[2]?, x.p.length < 2 ^ 30) (e : released aes h st.val (raw l) told = some x) :
    list.List.release l h st seeds out ⦃ r l' out' => r = .Ok () ∧ ∃ y, x = .ok y ∧ raw l' = y.1 ∧ bytes out'.val = bytes out.val ++ y.2 ∧
      Mid h.share.group h.keys.me.val l' ∧ (l'.picks = l.picks ∧ l'.positions = l.positions) ∧ (raw l').sent[4]? = (raw l).sent[4]? ∧ out'.val.length ≤ out.val.length + 50000 ⦄ := by
  have := m.picks.1; have := m.seats; have := m.numbers.1; have := umax W
  obtain ⟨v, ev⟩ := bind_first e
  unfold list.List.release
  refine spec_bind (d_spec W _) fun d hd => spec_bind (keepers_spec W hh l seeds out m hs h0 hn hl (by omega) hp ev) fun ⟨l1, o1⟩ ⟨y, b, ey, a1, a2, a3, a4, a5⟩ => ?_
  have s4' : (raw l1).sent[4]? = (raw l).sent[4]? := by
    rw [ey] at ev
    obtain ⟨z, -, q⟩ := drawn_bind ev
    rw [a1, show y = _ from congrArg Prod.fst (pure_ok.1 q)]; simp [Opened.show']
  rw [released, ev, ey, ok_bind, ← a1] at e
  have same : l1.story = l.story ∧ l1.bodies = l.bodies ∧ l1.positions = l.positions ∧ l1.picks = l.picks ∧ l1.numbers = l.numbers := by
    rw [a2]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have m1 : Mid h.share.group h.keys.me.val l1 := by
    rw [a2] at a3 ⊢; exact ⟨⟨m.red.1, a3⟩, m.signers, m.stocked, m.seats, m.points, m.picks, m.numbers, m.shown, m.told⟩
  have := grown a4
  simp only [uncurry_apply_pair, me_eq, bind_tc_ok, lift]
  refine spec_bind ((tags_holds W d d _ _ 0#usize 0#usize _).1 _) fun t et => spec_bind (extend_spec _ _ (by simp; omega)) fun o2 e2 =>
    spec_bind (SeedEngine.Proof.small_spec _ hh.seeded.valid) fun sm hsm => spec_bind (SeedEngine.Proof.powers_spec sm hsm) fun z hz => ?_
  rw [hh.terms.2.2.2.2] at hz
  obtain ⟨w, ew⟩ := bind_first e
  unfold list.List.release_loop
  let I (k : ℕ) (s : list.List × alloc.vec.Vec U8 × core.result.Result Unit Abort) : Prop := s.2.2 = .Ok () ∧
    s.1 = { l1 with chain := s.1.chain, bodies := s.1.bodies } ∧ s.1.bodies.val.length = l.bodies.val.length + k ∧ s.2.1.val.length ≤ o2.val.length + 2532 * k ∧
    ∃ c, bytes s.2.1.val = bytes o2.val ++ c ∧ turns (fun o _ => o.body aes h st.val) (raw s.1, c) (told.drop k) = some w
  refine index_loop _ I _ _ _ _ (by simp) ⟨rfl, rfl, by rw [same.2.1]; rfl, by simp, [], by simp, ew⟩ ?_ ?_
  · rintro k it it' ⟨l', o, r⟩ hk n ⟨rfl, s1, s2, s3, c, s4, s5⟩
    have hk : k.val < seeds.val.length := by simpa using hk
    dsimp only at s1 s2 s3 s4 s5
    obtain ⟨u, e3, e4⟩ := turns_next (ht ▸ hk) s5
    have same' : l'.story = l.story ∧ l'.positions = l.positions ∧ l'.picks = l.picks := by rw [s1]; exact ⟨same.1, same.2.2.1, same.2.2.2.1⟩
    have m' : Mid h.share.group h.keys.me.val l' := by
      rw [s1]; exact ⟨m1.red, m1.signers, m1.stocked, m1.seats, m1.points, m1.picks, m1.numbers, m1.shown, m1.told⟩
    have l2 : o2.val.length = o1.val.length + 16 := by simp [e2]
    simp only [list.List.release_loop.body, n, bind_tc_ok, uncurry_apply_pair, core.result.Result.is_ok, if_true, slice_index_eq seeds k hk]
    refine spec_bind (body_spec W hh st l' _ z d o hm m' (by rw [same'.2.2]; omega) (by rw [same'.1]; omega) (by omega) hz (same'.1 ▸ hd)
      (by rw [same'.1, s2]; exact hs _ hk) (held_next held hk (by simp only [raw, same'.2.1]) (by simp [raw, s2])) e3)
      fun ⟨r, l'', o'⟩ ⟨r1, y', r2, r3, r4, r5, r6, r7⟩ => (spec_ok _).2 ⟨_, rfl, r1, by rw [r5, s1], by dsimp only at r6 ⊢; omega,
        grow s3 r7,
        c ++ y'.2, by rw [r4, s4, List.append_assoc], ?_⟩
    subst r2; rwa [r3]
  · rintro it it' ⟨l', o, r⟩ n ⟨rfl, s1, s2, s3, c, s4, s5⟩
    dsimp only at s1 s2 s3 s4 s5
    rw [List.drop_of_length_le (by simp [ht])] at s5
    cases pure_some.1 s5
    rw [ew, ok_bind] at e
    simp only [list.List.release_loop.body, n, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, rfl, _, pure_some.1 e, rfl, ?_, ?_, by rw [s1]; exact ⟨same.2.2.2.1, same.2.2.1⟩, by rw [← s4', s1]; rfl, ?_⟩
    · rw [s4, e2, bytes_append, a4, Array.val_to_slice, et, hd]; simp [story.CHAIN, same.2.1, raw]
    · rw [s1]; exact ⟨m1.red, m1.signers, m1.stocked, m1.seats, m1.points, m1.picks, m1.numbers, m1.shown, m1.told⟩
    · simp [e2] at s3 ⊢; omega

theorem mid_of {g j} {l : list.List} (o : l.held = false ∧ Reduced l) (h : FitList g j (raw l)) {v : alloc.vec.Vec U8} (hv : v.val.length = 64) :
    Mid g j { l with story := { l.story with shown := v } } := by
  obtain ⟨w1, w2, w3, w4, -⟩ := h.work (by simp [raw, o.1])
  have t := h.tale.1
  have := t.seats.1
  refine ⟨o, signing_of t.toSized h.tale.2.1, ⟨fun s hs => (t.signers.2.2 s hs).1, t.counts.1, fun s hs => (t.seats.2 s hs).2⟩,
    by simpa [raw, tale, Desk.pairs] using h.seats, by simpa [raw, elsK] using w1, ⟨?_, fun y hy => ?_⟩,
    ⟨by simpa [raw] using w2.1.trans w3.symm, Large.redP_of_nats w2.2⟩, hv, Large.redP_of_nats t.numbers.2⟩
  · rw [← w3, h.seats.1] at this; simpa [raw, Desk.pairs] using this
  · obtain ⟨x, e, fit⟩ := w4 _ (List.mem_map_of_mem hy)
    exact ⟨x, (taken_iff _ _).1 e, fit⟩
theorem sent_small {g j o} (hg : Sizes g.profile) (h : FitList g j o) : (o.bodies.length = 0 → ∀ x ∈ o.sent[1]?, x.k = []) ∧
    (∀ x ∈ o.sent[2]?, x.p.length < 2 ^ 30) ∧ ∀ x ∈ o.sent[4]?, x.p.length < 2 ^ 30 := by
  obtain ⟨-, k1, -, -, k2, -, k4, -⟩ := kinds o.tale g.profile 0
  obtain ⟨-, c1, c2⟩ := small_counts h.tale.1.toSized
  have := Nat.mul_le_mul c2 (show g.profile.f.val + 1 ≤ 9 by have := hg.f; omega)
  obtain ⟨x1, e1, l1⟩ := sent_kind h (k := 1) (by omega)
  obtain ⟨x2, e2, l2⟩ := sent_kind h (k := 2) (by omega)
  obtain ⟨x4, e4, l4⟩ := sent_kind h (k := 4) (by omega)
  simp only [e1, e2, e4, Option.mem_def, Option.some.injEq, forall_eq']
  rw [← l2] at k2; rw [k4] at l4
  refine ⟨fun z => ?_, by omega, by simp at l4; omega⟩
  rw [k1, ← h.bodies.1, z] at l1
  simpa using congrArg Prod.fst l1

theorem steps : Steps := by
  intro aes hX h hh l o st c reply out
  dsimp only
  intro hl ho hf hm hc c8 lo x e
  obtain ⟨open', rfl⟩ := raw_of hl ho
  have W := hX.words
  have := umax W; have := hh.sizes.t; have := hh.sizes.f
  obtain ⟨w1, w2, w3, -⟩ := hf.work ho
  obtain ⟨c1, c2, c3⟩ := small_counts hf.tale.1.toSized
  have d1 := hf.bodies.1
  have d2 := hf.tale.1.hashes.1
  have d3 := hf.tale.1.numbers.1
  have lb : (raw l).bodies.length = l.bodies.val.length := by simp [raw]
  have lp : (raw l).picks.length = l.picks.val.length := by simp [raw]
  have e' := e
  rw [step_eq] at e
  unfold list.List.step
  simp only [group_eq, bind_tc_ok]
  refine spec_bind (told_spec W l c reply c8 (by omega) (by omega)) fun r hr => ?_
  generalize et : toldOf (raw l) c.val (bytes reply.val) = t at e hr
  rcases r with told | e1 <;> rcases t with e2 | t <;> first | exact hr.elim | skip
  swap
  · cases try_inj.1 e
    simp only [branch_err, bind_tc_ok, residual_eq]
    exact (spec_ok _).2 ⟨hr, rfl, rfl, _, hl, ho, rfl⟩
  obtain rfl : nats told.val = t := hr
  obtain ⟨⟨t1, t2, t3⟩, t4, t5⟩ := toldOf_ok hf ho et
  rw [nats_length] at t4
  simp only [branch_ok, bind_tc_ok, alloc.vec.Vec.is_empty, List.isEmpty_iff]
  refine spec_bind (Pₘ := fun v => bytes v.val = (shownAt (raw l) (bytes reply.val)).tale.shown ∧ v.val.length = 64) ?_ fun v ⟨ev, lv⟩ => ?_
  · have z : (raw l).tale.steps = [] ↔ l.story.steps.val = [] := by simp [raw, tale]
    split <;> rename_i c0
    · exact spec_mono (to_vec_spec reply) fun v hv => ⟨by rw [hv, shownAt, if_pos (z.2 c0)], by simpa [hv, z.2 c0] using t1⟩
    · exact (spec_ok _).2 ⟨by rw [shownAt, if_neg (mt z.1 c0)]; rfl, by simpa [raw, tale] using hf.tale.2.2.2 (mt z.1 c0)⟩
  generalize el : list.List.mk l.coin l.positions l.held l.born { l.story with shown := v } _ _ _ _ _ _ _ _ _ = l0
  have m0 : Mid h.share.group h.keys.me.val l0 := el ▸ mid_of ⟨open', hl.2⟩ hf lv
  have e0 : raw l0 = shownAt (raw l) (bytes reply.val) := by rw [shownAt, ← show _ = ite _ _ _ from ev, ← el]; rfl
  have p0 : l0.picks = l.picks ∧ l0.positions = l.positions ∧ l0.bodies = l.bodies := by rw [← el]; exact ⟨rfl, rfl, rfl⟩
  have stop {l1 : list.List} (s : l1 = { l0 with picks := l1.picks, numbers := l1.numbers }) : ∃ o', IsList l1 o' ∧ ¬ o'.held ∧ o'.shut = (raw l).shut := by
    refine ⟨raw l1, isList_raw (by rw [s]; exact m0.red.1) (by rw [s]; exact m0.red.2), by rw [s]; simpa [raw] using m0.red.1, ?_⟩
    rw [show (raw l1).shut = (raw l0).shut by rw [s]; rfl, e0]
    by_cases q : (raw l).tale.steps = [] <;> simp [shownAt, Opened.shut, q]
  erw [ok_bind, ← e0, lp, ← p0.1] at e
  obtain ⟨a, ea⟩ := bind_first e
  refine spec_bind (pick_spec hX hh st l0 c hm (by rw [e0]; exact hc) m0 (by simpa [p0.1, p0.2.1, raw, Desk.pairs] using t2) ea) fun ⟨r, l1⟩ ⟨same, hr⟩ => ?_
  rw [ea] at e
  rcases r with b | e1 <;> rcases a with e2 | a <;> first | exact hr.elim | skip
  swap
  · cases try_inj.1 e
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_eq]
    exact (spec_ok _).2 ⟨hr, rfl, rfl, stop same⟩
  obtain ⟨a1, a2, m1, a3⟩ := hr
  have p1 : l1.positions = l.positions ∧ l1.bodies = l.bodies ∧ l1.story.steps = l.story.steps ∧ l1.story.hashes = l.story.hashes ∧
      l1.story.numbers = l.story.numbers ∧ l1.sent = l.sent := by rw [same, ← el]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have := m1.picks.1; have := m1.seats; have := m1.numbers.1
  rw [p0.1] at a3
  have hd : Held st.val (raw l1) told.val.length ↔ Held st.val (raw l) told.val.length := by simp only [Held, raw, p1.1, p1.2.1]
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine spec_bind (seeds_spec hX hh l1 st told.len m1 (by simp [p1.2.1]; omega)) fun r hr => ?_
  rw [ok_bind, nats_length] at e
  simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, hd] at hr
  split at hr <;> rename_i held
  swap
  · rw [need_neg held] at e
    cases try_inj.1 e
    simp only [hr, branch_err, bind_tc_ok, residual_eq]
    exact (spec_ok _).2 ⟨rfl, rfl, rfl, stop same⟩
  obtain ⟨seeds, rfl, s1, s2⟩ := hr
  have c4 : l.story.steps.val.length ≤ 32 ∧ l.story.hashes.val.length ≤ 16 ∧ l.story.numbers.val.length = l.bodies.val.length := by
    rw [← lb, d1, ← d3]; simpa [raw, tale] using And.intro c3 (d2.le.trans c2)
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (note_spec W l1 c _ reply _ (raw l) (by omega) (by rw [p1.2.2.1]; omega) (by rw [p1.2.2.2.1]; omega) (by rw [p1.2.2.2.2.1]; omega)
    (by simp; omega) (by omega)) fun l2 ⟨n1, n2, n3⟩ => ?_
  erw [need_pos held, ok_bind, ← a1, ← a2, message_eq] at e
  rw [deref_val, deref_val] at n1
  rw [← n1, lb, lp] at e
  have m2 : Mid h.share.group h.keys.me.val l2 := by
    refine n3 ▸ ⟨m1.red, m1.signers, m1.stocked, m1.seats, m1.points, m1.picks, m1.numbers, m1.shown, fun x hx => ?_⟩
    exact (List.mem_append.1 (n2 ▸ hx)).elim (m1.told x) fun q => Large.redP_of_nats t5 x (by simpa using q)
  have p2 : l2.positions = l.positions ∧ l2.bodies = l.bodies ∧ l2.picks = l1.picks ∧ l2.numbers = l1.numbers ∧ (raw l2).sent = (raw l).sent := by
    rw [n3]; exact ⟨p1.1, p1.2.1, rfl, rfl, by simp only [raw, p1.2.2.2.2.2]⟩
  have s3 : Seeded' aes h (tale l2.story) l2.bodies.val.length seeds.val := by rw [n3]; exact s2
  obtain ⟨q1, q2, q4⟩ := p2.2.2.2.2 ▸ sent_small hh.sizes hf
  have body : bodyBytes h.share.group.profile ≤ 4000 := by
    have := hh.sizes.bundles
    simp only [bodyBytes, termsBytes, if_pos hh.sizes.three]; omega
  refine spec_bind (Usize.mul_spec (by simp; omega)) fun i1 f1 => spec_bind (Frazil.Proof.body_bytes_on _ W hh.sizes.served) fun i3 f3 =>
    spec_bind (Usize.add_spec (by simp [f3]; omega)) fun i4 f4 => ?_
  have := Nat.mul_le_mul (show told.len.val ≤ 16 by simp; omega) (show i4.val ≤ 4032 by simp [f3] at f4; omega)
  refine spec_bind (Usize.mul_spec (by omega)) fun i5 f5 => spec_bind (Usize.add_spec (by simp at f1; omega)) fun i6 f6 =>
    spec_bind (Usize.mul_spec (by simp; omega)) fun i7 f7 => spec_bind (Usize.add_spec (by simp at f1 f7; omega)) fun i8 f8 =>
    spec_bind (Usize.add_spec (by simp at f1 f7 ⊢; omega)) fun i9 f9 => spec_bind (alloc.vec.Vec.reserve_spec _ out i9 (by simp at f1 f7 f9; omega)) fun o1 g1 => ?_
  subst g1
  have nil : nats told.val = [] ↔ told.val = [] := by simp [nats]
  refine spec_bind (Pₘ := fun (z : list.List × alloc.vec.Vec U8) => ∃ u, (if l.bodies.val.length = 0 ∧ nats told.val ≠ [] then (raw l2).coinKeys h
      else pure (raw l2, [])) = some (.ok (raw z.1, u)) ∧ bytes z.2.val = bytes o1.val ++ u ∧ u.length ≤ 544 ∧ z.1 = { l2 with sent := z.1.sent } ∧
      Reduced z.1 ∧ (raw z.1).sent[2]? = (raw l2).sent[2]? ∧ (raw z.1).sent[4]? = (raw l2).sent[4]?) ?_ fun ⟨l3, o2⟩ ⟨u, u1, u2, u3, u4, u5, u6, u7⟩ => ?_
  · have z : l.bodies.len = 0#usize ↔ l.bodies.val.length = 0 := by simp [UScalar.eq_equiv]
    split <;> rename_i c0
    · split <;> rename_i c1
      · exact (spec_ok _).2 ⟨[], by rw [if_neg fun q => q.2 (nil.2 c1)]; rfl, by simp, by simp, rfl, m2.red.2, rfl, rfl⟩
      · refine spec_mono (keys_spec W hh l2 o1 m2.signers m2.points m2.shown (by omega) (q1 (lb.trans (z.1 c0))) m2.red.2)
          fun ⟨l3, r⟩ ⟨k, k1, k2, k3, k4, k5, k6⟩ => ⟨k.flatMap kBytes, ?_, k6, by rw [flatK_length]; omega, k3, k4, ?_, ?_⟩
        · rw [if_pos ⟨z.1 c0, mt nil.1 c1⟩, k2, k5]; simp [Opened.show', Both.bytes]
        all_goals rw [k5]; simp [Opened.show']
    · exact (spec_ok _).2 ⟨[], by rw [if_neg fun q => c0 (z.2 q.1)]; rfl, by simp, by simp, rfl, m2.red.2, rfl, rfl⟩
  dsimp only at u1 u2 u4 u5 u6 u7
  have m3 : Mid h.share.group h.keys.me.val l3 := by rw [u4] at u5 ⊢; exact ⟨⟨m2.red.1, u5⟩, m2.signers, m2.stocked, m2.seats, m2.points, m2.picks, m2.numbers, m2.shown, m2.told⟩
  have p3 : l3.positions = l2.positions ∧ l3.bodies = l2.bodies ∧ l3.picks = l2.picks ∧ l3.numbers = l2.numbers ∧ l3.story = l2.story := by
    rw [u4]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have := grown u2
  rw [u1, ok_bind] at e
  have last (l4 : list.List) (o3 : alloc.vec.Vec U8) (w) (ew : (if nats told.val ≠ [] then released aes h st.val (raw l3) (nats told.val)
      else pure (raw l3, [])) = some (.ok (raw l4, w))) (b1 : bytes o3.val = bytes o2.val ++ w) (m4 : Mid h.share.group h.keys.me.val l4) (b2 : l4.picks = l3.picks)
      (b3 : (raw l4).sent[4]? = (raw l3).sent[4]?) (b4 : o3.val.length ≤ o2.val.length + 50000) (b5 : l4.positions = l3.positions) : (do
        let (self5, stock2, out4) ← list.List.masks l4 h st l.picks.len o3
        ok (core.result.Result.Ok (), self5, stock2, out4)) ⦃ r l' st' out' => match (generalizing := false) r, x with
      | .Ok (), .ok y => bytes out'.val = bytes o1.val ++ y.1 ∧ y.1.length < 2 ^ 17 ∧ IsList l' y.2.1 ∧ st'.val = y.2.2 ∧
          FitList h.share.group h.keys.me.val y.2.1 ∧ FitShelf h.share.group y.2.2 ∧ Committed y.2.2 y.2.1
      | .Err e, .error e' => e = e' ∧ st' = st ∧ out' = o1 ∧ ∃ o', IsList l' o' ∧ ¬ o'.held ∧ o'.shut = (raw l).shut
      | _, _ => False ⦄ := by
    rw [ew, ok_bind] at e
    obtain ⟨z, ez⟩ := bind_first e
    refine spec_bind (masks_spec W hh st l4 l.picks.len c.val o3 (x := z) m4 (by rw [b2, p3.2.2.1, p2.2.2.1]; simpa using a3) (by omega) (by rw [b3, u7]; exact q4)
      (by simpa using ez)) fun ⟨l5, st', o4⟩ ⟨y, y1, y2, y3, y4, y5, y6⟩ => (spec_ok _).2 ?_
    rw [ez, y1, ok_bind] at e
    cases pure_some.1 e
    obtain ⟨k1, k2⟩ := step_fit hh hf ho e'
    have y7 : st'.val = (raw l).marked st.val l.picks.val.length c.val := by
      rw [y5]; simp only [Opened.marked, raw, b5, p3.1, p2.1, alloc.vec.Vec.len_val, alloc.vec.Vec.length]
    exact ⟨by rw [y6, b1, u2]; simp, k2, y2 ▸ isList_raw y3 y4, y7, k1, marked_fit hm _ _ _, fun x hx => by
      rw [marked_mark]; exact hc x ((Prod.mk.inj (Prod.mk.inj (keeps _ _ _ _ _ _ _ hf ho e').1).2).1 ▸ hx)⟩
  simp only [uncurry_apply_pair]
  split <;> rename_i c0
  · exact last l3 o2 [] (by rw [if_neg (by simpa using nil.2 c0)]; rfl) (by simp) m3 rfl rfl (by omega) rfl
  · rw [if_pos (mt nil.1 c0)] at last
    obtain ⟨w, ew⟩ := bind_first (if_pos (mt nil.1 c0) ▸ e)
    have pos := List.length_pos_iff.2 c0
    refine spec_bind (release_spec W hh st l3 seeds.deref o2 hm m3 (by rw [p3.2.2.2.2, p3.2.1, deref_val]; exact s3) (by simp; omega) (by simp [s1])
      (by simp [p3.2.2.2.2, p3.2.1, n2, p1.2.2.2.2.1, p2.2.1, s1]; omega) (by simp [p3.2.2.2.2, p3.2.2.2.1, n2, p1.2.2.2.2.1, p2.2.2.2.1]; omega)
      (by simpa only [Held, raw, p3.1, p3.2.1, p2.1, p2.2.1, deref_val, s1] using held) (by omega) (u6 ▸ q2) ew)
      fun ⟨r, l4, o3⟩ ⟨r1, y, r2, r3, r4, r5, r6, r7, r8⟩ => ?_
    subst r1 r2
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact last l4 o3 y.2 (r3 ▸ ew) r4 r5 r6.1 r7 r8 r6.2

end Refine.FrazilRobust.Proof.Lists
