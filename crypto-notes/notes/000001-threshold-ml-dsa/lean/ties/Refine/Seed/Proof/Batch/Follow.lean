import Refine.Seed.Proof.Batch.Middle

/-! # Gather, decide, wait and follow -/

namespace Refine.Seed.Batch.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Batch Classical
open Finset Rust Result ControlFlow
open Refine.Seed.Proof hiding slice_val
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Member Step Ctx Got Body active nameOf runOf frameOf countedOf seedOf context)
open _root_.Refine.Seed.Session (Wide wide rising parties present following packF unpackF keyBytes keyIn digIn setOfPoints
  decode words octets numbers sourceOf)
open _root_.Refine.Seed.Session.Proof hiding World Outcome Inv FrameIs Fits Came
attribute [local irreducible] rising
attribute [local irreducible] keysWidth ranks squaresList

variable {H : Calls} {st : setup.Setup} {γ : Ground} {π : Process} {c : session.Carry} {m : Member F (types st)} {t : Trail}
  {r : varve_keys.batch.Member}

open _root_.Seed.Phase (votes decoded follow listOf Slot)

/-- A step before the keys that changes the last post and the squares alone. -/
theorem Holds.move (h : Holds H st γ π m c t r) (hn : last st m < 25) (u : Option Step) (hu : (u.map number).getD 0 < 25)
    (l : Option varve_keys.batch.Step) (hl : stepNumber l = (u.map number).getD 0) (ctx : Std.Array U8 48#usize)
    (sq : Option (Slot (types st) → F)) (wt : Bool) (sv : alloc.vec.Vec U16) (p : Option Step)
    (hc : dig ctx = (u.map fun s => contextOf st (context (planOf H st γ m) { m with squares := sq } s)).getD
      (nameOf (planOf H st γ m) m))
    (hv : words sv = (sq.map fun y => residues (squaresList y)).getD [])
    (h1 : p = some .deal ↔ t.posted = some .deal) (h2 : p = some .state ↔ t.posted = some .state) :
    Holds H st γ π { m with last := u, squares := sq, went := wt } c { t with posted := p }
      { r with last := l, context := ctx, squares := sv } := by
  rw [holds_iff] at h ⊢
  simp only [context_flat] at hc
  rw [show nameOf (planOf H st γ m) m = nameOf (flat H st γ m) m from name_width ..] at hc
  obtain ⟨a1, -, -, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, -, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26⟩ := h
  have e : last st { m with last := u, squares := sq, went := wt } = (u.map number).getD 0 := rfl
  rw [if_pos hn] at a8 a22 a23
  rw [if_neg (by omega)] at a16 a17 a26
  rw [if_pos (by omega)] at a24
  simp only [hn, and_true] at a14
  refine ⟨a1, hl, hc.trans (by cases u; rfl; rename_i s; cases s <;> rfl), a4, a5, a6, a7, a8.trans (if_pos hu).symm, a9, a10,
    a11.trans (if_congr h1.symm rfl rfl), a12.trans (if_congr h2.symm rfl rfl), a13,
    a14.trans (if_congr (and_iff_left hu).symm rfl rfl), hv, a16.trans (if_neg (by omega)).symm,
    a17.trans (if_neg (by omega)).symm, a18, a19, a20, a21, a22.trans (if_pos hu).symm, a23.trans (if_pos hu).symm,
    a24.trans (if_pos (by omega)).symm, a25, (if_neg (by omega)).mpr a26⟩

theorem lacking_spec (A : Slice U16) (s : varve_keys.batch.Step) (ps : Slice log.Post) :
    varve_keys.batch.lacking A s ps ⦃ y => y = true ↔ ps.val.length < A.val.length ∨
      number (toStep s) ∈ [18, 20, 25] ∧ ∃ p ∈ ps.val, 1 < p.parts.val.length ∧ p.part = none ⦄ := by
  unfold varve_keys.batch.lacking varve_keys.batch.lacking_loop
  refine index_loop _ (fun i (y : Bool) => y = true ↔ ps.val.length < A.val.length ∨
    number (toStep s) ∈ [18, 20, 25] ∧ ∃ p ∈ ps.val.take i, 1 < p.parts.val.length ∧ p.part = none) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · rintro i it it' y hi e a
    have hi : i.val < ps.val.length := by simpa using hi
    unfold varve_keys.batch.lacking_loop.body
    simp only [e, bind_tc_ok, parted_eq, take_succ _ hi, List.mem_append, List.mem_singleton, or_and_right, exists_or,
      exists_eq_left, and_or_left, ← or_assoc, ← a]
    split
    · rename_i d; exact ret ⟨_, rfl, by simp [d]⟩
    rename_i d
    split
    · rename_i g
      step as ⟨p, hp⟩
      split
      · step as ⟨p1, hp1⟩
        exact ⟨_, rfl, by
          rw [← hp, show p1 = p from hp1.trans hp.symm]
          simp only [d, false_or, of_decide_eq_true g, true_and, core.option.Option.is_none, Option.isNone_iff_eq_none,
            Bool.false_eq_true]
          exact (and_iff_right (by scalar_tac)).symm⟩
      · exact ret ⟨_, rfl, by
          rw [← hp]; simp only [d, false_or, Bool.false_eq_true, false_iff]; exact fun x => by have := x.2.1; scalar_tac⟩
    · rename_i g
      exact ret ⟨_, rfl, by
        simp only [d, false_or, Bool.false_eq_true, false_iff]; exact fun x => g (decide_eq_true x.1)⟩
  · rintro it it' y e a
    unfold varve_keys.batch.lacking_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at a⟩

section
variable {q : _root_.Seed.Phase.Plan F (types st)} {e : _root_.Seed.Phase.Env F (types st)} {X : Step → F → Option (Got F (types st))}
  (hT : ¬ q.T ≤ votes q m X none)
include hT
theorem follow_go {a y} (ha : m.values = some a) (hy : (m.squares <|> decoded q m X) = some y) :
    follow q e m X = if q.T ≤ votes q m X (some (q.go (countedOf q m) y)) then
      _root_.Seed.Phase.post q { m with squares := some y, went := true } .digits (.digits fun l => a (q.digit l))
      else _root_.Seed.Phase.pause { m with squares := some y } := by
  rw [follow, if_neg hT]
  split
  · rename_i e1 e2
    obtain rfl := Option.some.inj (ha.symm.trans e1)
    obtain rfl := Option.some.inj (hy.symm.trans e2)
    rfl
  · rename_i k; exact (k _ _ ha hy).elim
theorem follow_pause (h : m.values = none ∨ (m.squares <|> decoded q m X) = none) : follow q e m X = _root_.Seed.Phase.pause m := by
  rw [follow, if_neg hT]
  split
  · rename_i e1 e2
    rcases h with h | h
    · rw [h] at e1; cases e1
    · rw [h] at e2; cases e2
  · rfl
end

theorem flat_filterMap {α β δ : Type} (l : List α) (f : α → Option β) (g : β → List δ) :
    (l.filterMap f).flatMap g = l.flatMap fun a => ((f a).map g).getD [] := by
  induction l with
  | nil => rfl
  | cons a l ih => cases e : f a <;> simp [List.filterMap_cons, e, ih]

theorem after_same (h : Inv H st γ π c m t) {m' : Member F (types st)} (e : m'.last = m.last) : after t m' = t := by
  unfold after; rw [e]
  split
  · rfl
  · rw [← h.posted ‹_›]

variable [varve_keys.Ext] {id : setup.Identity} {k : ext.SigningKey} {b : Slice U8} {ps : Slice log.Post}
  (w : World H st γ π c m t r) (hk : signer H st π = some k)
include w

theorem World.counted (hv : m.values.isSome) : dig r.counted = countedOf (planOf H st γ m) m := by
  have := w.holds.2.2.2.2.2.2.2.2.2.2.2.2.1; rwa [if_pos hv] at this
theorem World.squares : words r.squares = (m.squares.map fun y => residues (squaresList y)).getD [] :=
  w.holds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem go_spec (hv : m.values.isSome) (sv : alloc.vec.Vec U16) {y} (h : words sv = residues (squaresList y)) :
    varve_keys.batch.Member.go { r with squares := sv } ⦃ d =>
      dig d = (planOf H st γ m).go (countedOf (planOf H st γ m) m) y ⦄ := by
  have := w.keys_pos
  have := w.big
  unfold varve_keys.batch.Member.go
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (packed_is sv.slice h (by rw [squares_length]; unfold packedLen; omega)) ?_; rintro v hv'
  exact spec_mono (w.calls.2.2.1 _ _) fun d hd => by rw [hd, w.counted hv, slice_val, hv']; rfl

/-- The values that a member holds before it erases them. -/
theorem World.values (hn : last st m < 25) : (m.values = none → r.values.val.val = []) ∧ ∀ a ∈ m.values,
    ∃ rest, Is r.values.val.val (List.ofFn (n := keys st * 8268) a ++ rest) := by
  have e := w.holds.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨fun a => by rw [if_neg (by simp [a])] at e; exact List.map_eq_nil_iff.1 e, fun a ha => ?_⟩
  rw [if_pos ⟨by rw [Option.mem_def.1 ha]; rfl, hn⟩] at e
  have l : keys st * 8268 ≤ yield st #(activeOf st m) * len st false #(activeOf st m) := by
    have := yield_pos (st := st) #(activeOf st m)
    have := Nat.div_add_mod (keys st * 8268 + yield st #(activeOf st m) - 1) (yield st #(activeOf st m))
    have := Nat.mod_lt (keys st * 8268 + yield st #(activeOf st m) - 1) (show yield st #(activeOf st m) > 0 by omega)
    simp only [len, Bool.false_eq_true, if_false]; omega
  refine ⟨_, Eq.trans e (congrArg residues ((List.take_append_drop (keys st * 8268) _).symm.trans
    (congrArg (· ++ _) ?_)))⟩
  have ev : ∀ v, a v = _root_.Seed.Phase.extract (τ := types st) (activeOf st m) m.shares false
      (placeOf st false (activeOf st m) v.val) := fun v => by rw [(w.inv.values a ha).1]; rfl
  refine List.ext_getElem (by rw [List.length_take, List.length_map, List.length_range, List.length_ofFn]; omega) fun i _ _ => ?_
  rw [List.getElem_take, List.getElem_map, List.getElem_range, List.getElem_ofFn, ev]

include hk

/-- A post with no parts, after a change of the squares. -/
theorem World.say (hn : last st m < 25) (s : varve_keys.batch.Step) (hs : number (toStep s) < 25)
    (sq : Option (Slot (types st) → F)) (wt : Bool) (sv : alloc.vec.Vec U16)
    (hv : words sv = (sq.map fun y => residues (squaresList y)).getD []) (ctx : Std.Array U8 48#usize) (y : Body F (types st))
    (hc : dig ctx = contextOf st (context (planOf H st γ m) { m with squares := sq } (toStep s))) (body : Slice U8)
    (h5 : nats body.val = bodyBytes st π { m with last := some (toStep s), squares := sq, went := wt } y)
    (hy : ∀ k a d, partsBytes st { m with last := some (toStep s), squares := sq, went := wt } (k, y, a, d) = [])
    (hb : body.val.length ≤ 2 ^ 50) (hp : toStep s = .reveal ∨ t.posted ≠ some .deal ∧ t.posted ≠ some .state ∧
      toStep s ≠ .deal ∧ toStep s ≠ .state) (e) :
    varve_keys.batch.Member.post { r with squares := sv } id s ctx body (Std.Array.empty _).to_slice ⦃ o =>
      Outcome H st γ π c t r id k (_root_.Seed.Phase.post (planOf H st γ m) { m with squares := sq, went := wt } (toStep s) y)
        e o ⦄ := by
  refine spec_mono (w.post hk id { m with last := some (toStep s), squares := sq, went := wt }
    (context (planOf H st γ m) { m with squares := sq, went := wt } (toStep s), y, fun _ => none, fun _ => none)
    { r with squares := sv } s ctx body _ ⟨rfl, rfl⟩ rfl rfl rfl (.inr (by omega)) rfl (hc.trans (by cases s <;> rfl)) h5
    (by rw [no_parts, hy]; rfl) hb (by rw [no_parts]; simp) (by rintro rfl; exact absurd hs (by decide)))
    fun o ho => outcome_post ?_ ho.2
  rw [ho.1]
  refine Holds.move w.holds hn (some (toStep s)) hs (some s) (number_toStep s).symm ctx sq wt sv _ hc hv ?_ ?_ <;>
    rcases hp with a | a
  · simp [a]
  · split <;> simp [a]
  · simp [a]
  · split <;> simp [a]

theorem reveal_step (hn : last st m < 25) (e) : varve_keys.batch.Member.reveal r id ⦃ o => Outcome H st γ π c t r id k
    (_root_.Seed.Phase.reveal (planOf H st γ m) (env H st π) m) e o ⦄ := by
  have sd := w.holds.2.2.2.2.2.2.2.1
  rw [if_pos hn] at sd
  unfold varve_keys.batch.Member.reveal source.Source.impl.seed
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice.index, bind_tc_ok]
  exact w.say hk hn .Reveal (by decide) m.squares m.went r.squares w.squares r.base _ w.base _
    (by rw [to_slice_val, ← keyBytes_key, show key _ = _ from congrArg (·.1) sd]; rfl) (fun _ _ _ => rfl) (by simp) (.inl rfl) e

theorem void_late (hn : last st m < 25) (hp : t.posted ≠ some .deal ∧ t.posted ≠ some .state) (e) :
    varve_keys.batch.Member.void r id ⦃ o => Outcome H st γ π c t r id k (_root_.Seed.Phase.void (planOf H st γ m) m) e o ⦄ := by
  unfold varve_keys.batch.Member.void
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  exact w.say hk hn .Decide (by decide) m.squares m.went r.squares w.squares r.base _ w.base _
    (by rw [no_bytes]; rfl) (fun _ _ _ => rfl) (by simp [no_bytes]) (.inr ⟨hp.1, hp.2, nofun, nofun⟩) e

omit hk in
theorem pause_same (e) : Outcome H st γ π c t r id k (_root_.Seed.Phase.pause m) e (.Err e, r) :=
  ⟨by rw [after_same w.inv rfl]; exact w.holds, rfl⟩

/-- With values and squares, the digits leave on T goes. -/
theorem digits_step (hn : last st m ≤ 22) {x} (h : Sees st (activeOf st m) b ps.val x) {X : Step → F → Option (Got F (types st))}
    (hX : X .decide = fun j => (x j).map (bodyOf H st π m .decide j)) {a} (ha : m.values = some a) (sv : alloc.vec.Vec U16) {y}
    (hv : words sv = residues (squaresList y)) :
    (do let a ← varve_keys.batch.Member.go { r with squares := sv }
        let i1 ← log.count ps b a.to_slice
        if i1 < st.t then ok (.Err Abort.TooFew, { r with squares := sv }) else
          let i2 ← varve_keys.secret.SQUARES
          let fr ← st.plan.count * i2
          let i3 ← st.plan.count * varve_keys.secret.DIGITS
          let i4 ← fr + i3
          let s2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U16) r.values.val { start := fr, «end» := i4 }
          let body ← open.packed s2
          let a1 ← varve_keys.batch.Member.go { r with squares := sv }
          varve_keys.batch.Member.post { r with squares := sv } id .Digits a1 body.slice (Std.Array.empty _).to_slice) ⦃ o =>
      Outcome H st γ π c t r id k (if (planOf H st γ m).T ≤ votes (planOf H st γ m) m X
          (some ((planOf H st γ m).go (countedOf (planOf H st γ m) m) y)) then
        _root_.Seed.Phase.post (planOf H st γ m) { m with squares := some y, went := true } .digits
          (.digits fun l => a ((planOf H st γ m).digit l))
        else _root_.Seed.Phase.pause { m with squares := some y }) .TooFew o ⦄ := by
  have hv' : m.values.isSome := by rw [ha]; rfl
  have hD : varve_keys.secret.DIGITS.val = 44 := by unfold varve_keys.secret.DIGITS; rfl
  have := w.keys_pos
  have := w.big
  have : keys st = st.plan.count.val := rfl
  (try dsimp only); refine spec_bind (go_spec w hv' sv hv) ?_; rintro g hg
  (try dsimp only); refine spec_bind (votes_is (γ := γ) w.ok w.big h hX (some _) g.to_slice (by rw [to_slice_val, ← bytesOf_dig, hg]; rfl)) ?_; rintro n hn'
  split
  · rw [if_neg (by show ¬ st.t.val ≤ _; scalar_tac)]
    refine ret ⟨?_, rfl⟩
    rw [after_same (m' := { m with squares := some y }) w.inv rfl]
    refine Holds.move w.holds (by omega) m.last (by show last st m < 25; omega) r.last w.holds.2.1 r.context (some y) m.went sv
      t.posted (w.holds.2.2.1.trans ?_) hv Iff.rfl Iff.rfl
    unfold last at hn
    rcases e : m.last with _ | s
    · rfl
    · rw [e] at hn; cases s <;> first | rfl | exact absurd hn (by decide)
  rw [if_pos (by show st.t.val ≤ _; scalar_tac)]
  obtain ⟨rest, hr⟩ := (w.values (by omega)).2 a ha
  have l := hr.len
  rw [List.length_append, List.length_ofFn] at l
  step as ⟨i2, hi2⟩
  step as ⟨fr, hfr⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨s2, e1, e2⟩
  have f1 : fr.val = keys st * 8224 := by rw [hfr, hi2]
  have f2 : i4.val = keys st * 8268 := by rw [hi4, hi3, hD, f1]; omega
  have i : Is s2.val (List.ofFn fun l : Fin (keys st * 44) => a (digit st l)) := by
    have := hr.slice fr.val i4.val
    rw [← e1, f1, f2] at this
    refine Eq.trans this (congrArg residues ?_)
    refine List.ext_getElem (by
      rw [List.length_take, List.length_drop, List.length_append, List.length_ofFn, List.length_ofFn]; omega) fun i _ h1 => ?_
    have : i < keys st * 44 := by rwa [List.length_ofFn] at h1
    rw [List.getElem_take, List.getElem_drop, List.getElem_append_left (by rw [List.length_ofFn]; omega), List.getElem_ofFn,
      List.getElem_ofFn]
    rfl
  (try dsimp only); refine spec_bind (packed_is s2 i (by rw [List.length_ofFn]; unfold packedLen; omega)) ?_; rintro body hb
  (try dsimp only); refine spec_bind (go_spec w hv' sv hv) ?_; rintro g1 hg1
  have lb := congrArg List.length hb
  rw [Rust.nats_length, packF_length, List.length_ofFn, packedLen] at lb
  exact w.say hk (by omega) .Digits (by decide) (some y) true sv hv g1 (.digits fun l => a (digit st l)) hg1 body.slice hb (fun _ _ _ => rfl) (by rw [slice_val]; omega)
    (.inr ⟨(w.inv.values a ha).2.1, (w.inv.values a ha).2.2, nofun, nofun⟩) _

theorem follow_step (hn : last st m ≤ 22) (hb : Log.entriesFrom (nats b.val) 0 ≠ none)
    (h : Sees st (activeOf st m) b ps.val (postOf H st π m c (nats b.val) (context (planOf H st γ m) m .decide) .decide)) :
    varve_keys.batch.Member.follow r st id ps b ⦃ o => Outcome H st γ π c t r id k
      (follow (planOf H st γ m) (env H st π) m (heard H st γ π c m (nats b.val))) .TooFew o ⦄ := by
  obtain ⟨v1, v2⟩ := w.values (by omega)
  have := w.keys_pos
  unfold varve_keys.batch.Member.follow
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (votes_is (γ := γ) (X := heard H st γ π c m (nats b.val)) w.ok w.big h rfl none _ (by rw [no_bytes]; rfl)) ?_; rintro n hn'
  split
  · rw [follow, if_pos (by show st.t.val ≤ _; scalar_tac)]
    exact reveal_step w hk (by omega) _
  have hT : ¬ (planOf H st γ m).T ≤ votes (planOf H st γ m) m (heard H st γ π c m (nats b.val)) none := by
    show ¬ st.t.val ≤ _; scalar_tac
  obtain ha | ⟨a, ha⟩ := Option.eq_none_or_eq_some m.values
  · rw [if_pos (by simp [v1 ha]), follow_pause hT (.inl ha)]
    exact ret (pause_same w _)
  obtain ⟨rest, hr⟩ := v2 a ha
  have l := hr.len
  rw [List.length_append, List.length_ofFn] at l
  rw [if_neg (by rw [List.isEmpty_iff_length_eq_zero]; omega)]
  have sq := w.squares
  obtain ⟨y, hs⟩ | hs := (Option.eq_none_or_eq_some m.squares).symm
  · rw [hs] at sq
    have l := Is.len sq
    rw [squares_length] at l
    rw [if_neg (by rw [List.isEmpty_iff_length_eq_zero]; omega), follow_go hT ha (by rw [hs]; rfl)]
    exact digits_step (X := heard H st γ π c m (nats b.val)) w hk hn h rfl ha r.squares sq
  · rw [hs] at sq
    rw [if_pos (by simpa using List.map_eq_nil_iff.1 sq)]
    unfold varve_keys.batch.Member.late_squares
    simp only [bind_assoc]
    (try dsimp only); refine spec_bind (w.read r rfl rfl rfl r.counted (k := context (planOf H st γ m) m .gather) (w.counted (by rw [ha]; rfl)) .Gather b) ?_; rintro o ho
    rw [if_neg hb] at ho
    obtain ⟨qs, rfl, q1, -⟩ := ho
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    simp only [bind_assoc]
    refine squares_is (γ := γ) (X := heard H st γ π c m (nats b.val)) w.ok w.big q1 rfl _ _ fun o ho => ?_
    cases hd : decoded (planOf H st γ m) m (heard H st γ π c m (nats b.val)) with
    | none =>
      rw [hd] at ho
      obtain rfl : o = none := by simpa using ho
      simp only [varve_keys.batch.need]
      simp only [wraps, bind_tc_ok, uncurry_apply_pair]
      rw [follow_pause hT (.inr (by rw [hs, hd]; rfl))]
      exact ret (pause_same w _)
    | some y =>
      rw [hd] at ho
      obtain ⟨sv, rfl, e⟩ := Option.map_eq_some_iff.1 ho
      simp only [varve_keys.batch.need]
      simp only [wraps, bind_tc_ok, uncurry_apply_pair]
      rw [follow_go hT ha (by rw [hs, hd]; rfl)]
      exact digits_step (X := heard H st γ π c m (nats b.val)) w hk hn h rfl ha sv e

theorem wait_step (hn : last st m ≤ 22) (hb : Log.entriesFrom (nats b.val) 0 ≠ none) :
    varve_keys.batch.Member.wait r st id b ⦃ o => Outcome H st γ π c t r id k
      (follow (planOf H st γ m) (env H st π) m (heard H st γ π c m (nats b.val))) .TooFew o ⦄ := by
  unfold varve_keys.batch.Member.wait
  (try dsimp only); refine spec_bind (w.read r rfl rfl rfl r.base (k := context (planOf H st γ m) m .decide) w.base .Decide b) ?_; rintro o ho
  rw [if_neg hb] at ho
  obtain ⟨qs, rfl, q1, -⟩ := ho
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  exact follow_step w hk hn hb q1

theorem decide_step (hl : m.last = some .gather) (hb : Log.entriesFrom (nats b.val) 0 ≠ none)
    (h : Sees st (activeOf st m) b ps.val (postOf H st π m c (nats b.val) (context (planOf H st γ m) m .gather) .gather)) :
    varve_keys.batch.Member.decide r st id ps b ⦃ o => Outcome H st γ π c t r id k
      (_root_.Seed.Phase.decide (planOf H st γ m) (env H st π) m (heard H st γ π c m (nats b.val))) .TooFew o ⦄ := by
  have n : last st m = 21 := last_some hl
  have p : t.posted = some .gather := (w.inv.posted (by simp [hl])).trans hl
  have hv := w.inv.valued (.inr (.inl n))
  unfold varve_keys.batch.Member.decide
  refine squares_is (γ := γ) (X := heard H st γ π c m (nats b.val)) w.ok w.big h rfl _ _ fun o ho => ?_
  unfold _root_.Seed.Phase.decide
  cases hd : decoded (planOf H st γ m) m (heard H st γ π c m (nats b.val)) with
  | none =>
    rw [hd] at ho
    obtain rfl : o = none := by simpa using ho
    have v := void_late (id := id) w hk (by omega) (by simp [p]) .TooFew
    dsimp only
    split
    · rename_i a
      rw [if_neg fun d => d.1 a]; exact v
    rename_i a
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    (try dsimp only); refine spec_bind (lacking_spec r.active.slice .Gather ps) ?_; rintro y hy
    rw [show r.active.slice.val.length = _ from w.active_length, h.short w.ok.2.1] at hy
    have e : y = true ↔ ∃ j ∈ active (planOf H st γ m) m, heard H st γ π c m (nats b.val) .gather j = none := by
      simp [hy, toStep, number, active_planOf, heard]
    split
    · rename_i d
      rw [if_pos ⟨a, e.1 d⟩]; exact wait_step w hk (by omega) hb
    · rename_i d
      rw [if_neg fun g => d (e.2 g.2)]; exact v
  | some y =>
    rw [hd] at ho
    obtain ⟨sv, rfl, e⟩ := Option.map_eq_some_iff.1 ho
    (try dsimp only); refine spec_bind (go_spec w hv sv e) ?_; rintro g hg
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    exact w.say hk (by omega) .Decide (by decide) (some y) m.went sv e r.base (.decide (some _)) w.base _
      (by rw [to_slice_val, ← bytesOf_dig, hg]; rfl) (fun _ _ _ => rfl) (by simp) (.inr ⟨by simp [p], by simp [p], nofun, nofun⟩) _

omit w hk in
theorem read_digest_spec (hH : CallsAre H) (hl : ps.val.length ≤ 128) :
    varve_keys.blame.read_digest ps ⦃ d => dig d = H.read (ps.val.flatMap fun p => Log.bytesOf (dig p.id)) ⦄ := by
  have big := usize_big
  unfold varve_keys.blame.read_digest varve_keys.blame.read_digest_loop
  refine spec_bind (index_loop _ (fun i (v : alloc.vec.Vec U8) => v.val.length = 48 * i ∧
    nats v.val = (ps.val.take i).flatMap fun p => Log.bytesOf (dig p.id))
    (fun v => nats v.val = ps.val.flatMap fun p => Log.bytesOf (dig p.id)) _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_) fun v hv => ?_
  · rintro i it it' v hi e ⟨a1, a2⟩
    have hi : i.val < ps.val.length := by simpa using hi
    unfold varve_keys.blame.read_digest_loop.body
    simp only [e]
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    step as ⟨p, hp⟩
    step as ⟨v1, hv⟩
    refine ⟨_, rfl, by simp [hv]; omega, ?_⟩
    rw [hv, take_succ _ hi, List.flatMap_append, ← a2, ← hp, List.flatMap_singleton, bytesOf_dig, Rust.nats_append, to_slice_val]
  · rintro it it' v e ⟨-, a2⟩
    unfold varve_keys.blame.read_digest_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at a2⟩
  · exact spec_mono (hH.2.2.2.1 _) fun d hd => by rw [hd, deref_eq, slice_val, hv]

omit w hk in
theorem all_parts_spec (A : Slice U16) (hA : ∀ p ∈ ps.val, p.sender.val ∈ nats A.val) :
    varve_keys.blame.all_parts A ps ⦃ y => y = true ↔
      (ps.val.countP fun p => p.part.isSome) = A.val.length ∧ ps.val.length = A.val.length ⦄ := by
  unfold varve_keys.blame.all_parts varve_keys.blame.all_parts_loop
  refine spec_bind (index_loop _ (fun i (n : Usize) => n.val ≤ i ∧ n.val = (ps.val.take i).countP fun p => p.part.isSome)
    (fun n => n.val = ps.val.countP fun p => p.part.isSome) _ _ _ (by simp) ⟨le_rfl, rfl⟩ ?_ ?_) fun n hn => ?_
  · rintro i it it' n hi e ⟨a1, a2⟩
    have hi : i.val < ps.val.length := by simpa using hi
    unfold varve_keys.blame.all_parts_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨p, hp⟩
    rw [take_succ _ hi, List.countP_append, ← a2, ← hp]
    cases e : p.part with
    | none => exact ret ⟨_, rfl, by omega, by simp [e]⟩
    | some z =>
      simp only [core.option.Option.is_some, Option.isSome_some, if_true]
      step as ⟨p1, hp1⟩
      (try dsimp only); refine spec_bind (place_spec A _) ?_; rintro o ho
      have := place_isSome ho
      rw [decide_eq_true (hA p1 (hp1 ▸ List.getElem_mem _))] at this
      simp only [this, if_true]
      step as ⟨n1, hn1⟩
      exact ⟨_, rfl, by omega, by simp [e, hn1]⟩
  · rintro it it' n e ⟨-, a2⟩
    unfold varve_keys.blame.all_parts_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at a2⟩
  · rw [← hn]
    dsimp only
    split
    · exact ret (by simp only [decide_eq_true_eq]; scalar_tac)
    · exact ret (by simp only [Bool.false_eq_true, false_iff]; scalar_tac)

omit hk in
theorem digest_mine {l : List Dig} {d : Dig} (h : l[π.me - 1]? = some d) : digestsOf H st l π.me = d := by
  rw [digestsOf, Session.digestsOf, if_pos (List.mem_toFinset.1 (w.many.1 w.mine)), w.me_val, List.getD_eq_getElem?_getD, h]; rfl

omit hk in
/-- With n parts named, the slice came exactly if the part came. -/
theorem came_iff (hw : m.went = false) (j : F) {y : Log.Message} (hl : y.parts.length = st.n.val)
    (hf : ∀ z ∈ y.part, y.parts[π.me - 1]? = some (H.S.part z) ∧ ∀ u ∈ z, u < 256) :
    ∃ z a s, bodyOf H st π m .spread j y = (.spread z, a, s) ∧
      (_root_.Seed.Phase.Came (planOf H st γ m) (z π.me) a s ↔ y.part.isSome) ∧
      (y.part.isSome → s = (y.part.bind (unpackF · (width st))).map (columns st)) := by
  have ne : (π.me : F) ≠ 0 := w.many.ne_zero w.ok w.mine
  have sl : ∀ s, (planOf H st γ m).slice s = .inl (H.S.part (sliceBytes (width st) s)) := fun s => by
    rw [planOf, hw]; rfl
  simp only [bodyOf, hl, ne_eq, not_true, if_false, _root_.Seed.Phase.Came, sl]
  cases e : y.part with
  | none =>
    refine ⟨_, _, _, rfl, ?_, nofun⟩
    simp only [ne, false_and, if_false, Option.isSome_none, Bool.false_eq_true, and_false, or_false, iff_false, Sum.inl.injEq]
    split
    · rename_i a
      rw [a, sliceBytes, Option.map_some, Option.getD_some, List.take_of_length_le (by simp)]
      exact fun d => w.ready.2.2.2.2.2.2 (by rw [← d, ← List.ofFn_const]; rfl)
    · rename_i a; exact fun d => a d.symm
  | some z =>
    obtain ⟨f1, f2⟩ := hf z e
    have d := digest_mine w f1
    cases u : unpackF z (width st) with
    | none =>
      simp only [Option.map_some, u]
      exact ⟨_, _, _, rfl, by simp only [ne, false_and, if_false, d]; exact iff_of_true (.inr ⟨trivial, rfl, z, u, rfl⟩) rfl,
        fun _ => by simp [u]⟩
    | some l =>
      simp only [Option.map_some, u]
      exact ⟨_, _, _, rfl, by
        simp only [ne, false_and, if_false, d, sliceBytes_columns le_rfl f2 u]; exact iff_of_true (.inl trivial) rfl,
        fun _ => by simp [u]⟩

theorem gather_step (hl : m.last = some .spread)
    (h : Sees st (activeOf st m) b ps.val (postOf H st π m c (nats b.val) (context (planOf H st γ m) m .spread) .spread)) :
    varve_keys.batch.Member.gather r st id ps b ⦃ o =>
      Fitted H st π.me (postOf H st π m c (nats b.val) (context (planOf H st γ m) m .spread) .spread) →
      Outcome H st γ π c t r id k
        (_root_.Seed.Phase.gather (planOf H st γ m) (env H st π) m (heard H st γ π c m (nats b.val))) .TooFew o ⦄ := by
  have n : last st m = 20 := last_some hl
  have p : t.posted = some .spread := (w.inv.posted (by simp [hl])).trans hl
  have hv := w.inv.valued (.inl n)
  have hw : m.went = false := by rw [w.inv.went, n]; rfl
  have hn := w.ok.2.1
  have big := w.big
  obtain ⟨a1, a2, a3, a4, -⟩ := w.many.sizes w.ok
  obtain ⟨b1, -, -⟩ := width_le' w.ok
  have hX : heard H st γ π c m (nats b.val) .spread = fun j =>
    (postOf H st π m c (nats b.val) (context (planOf H st γ m) m .spread) .spread j).map (bodyOf H st π m .spread j) := rfl
  have nt := fun j y => postOf_noted (H := H) (π := π) (m := m) (c := c) (k := context (planOf H st γ m) m .spread)
    (s := .spread) (j := j) (x := y) (nats_lt b.val)
  generalize postOf H st π m c (nats b.val) (context (planOf H st γ m) m .spread) .spread = x at *
  generalize heard H st γ π c m (nats b.val) = X at *
  obtain ⟨_, _, _, _, g⟩ := h.reads
  have say := fun (y : Option (Dig × Option (Columns st → F))) (body : alloc.vec.Vec U8) h5 hb =>
    w.say (id := id) hk (by omega) .Gather (by decide) m.squares m.went r.squares w.squares r.counted (.gather y) (w.counted hv)
      body.slice h5 (fun _ _ _ => rfl) hb (.inr ⟨by simp [p], by simp [p], nofun, nofun⟩) .TooFew
  unfold varve_keys.batch.Member.gather _root_.Seed.Phase.gather
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (all_parts_spec (ps := ps) r.active.slice fun q hq => by
    rw [slice_val, show nats r.active.val = _ from w.active, mem_numbers (by have := g.range q hq; omega)]; exact h.active q hq) ?_; rintro y hy
  have c1 := h.count hn fun y => y.part.isSome
  have c2 := h.count hn fun _ => True
  simp only [msgOf, Option.isSome_map, Bool.decide_eq_true, and_true, decide_true, List.countP_true] at c1 c2
  rw [show r.active.slice.val.length = _ from w.active_length, ← c1, ← c2] at hy
  simp only [card_filter_eq_iff] at hy
  replace hy : y = true ↔ ∀ j ∈ activeOf st m, ∃ z ∈ x j, z.part.isSome :=
    hy.trans ⟨fun a => a.1, fun a => ⟨a, fun j hj => (a j hj).imp fun _ d => d.1⟩⟩
  have cond : Fitted H st π.me x →
      ((∀ j ∈ active (planOf H st γ m) m, ∃ y a c, X .spread j = some (.spread y, a, c) ∧
        _root_.Seed.Phase.Came (planOf H st γ m) (y (env H st π).me) a c) ↔ y = true) := fun f => by
    rw [hy, active_planOf, hX]
    refine forall₂_congr fun j _ => ⟨fun ⟨z, a, s, e1, e2⟩ => ?_, fun ⟨u, e1, e2⟩ => ?_⟩
    · obtain ⟨u, eu, e1⟩ := Option.map_eq_some_iff.1 e1
      have l : u.parts.length = st.n.val := by
        by_contra d; simp only [bodyOf, ne_eq, d, not_false_eq_true, if_true] at e1; cases e1
      obtain ⟨z', a', s', e3, e4, -⟩ := came_iff w hw j l fun z hz => ⟨f.1 j u eu z hz, (h.bytes hn eu).2.2 z hz⟩
      cases e1.symm.trans e3
      exact ⟨u, eu, e4.1 e2⟩
    · obtain ⟨z', a', s', e3, e4, -⟩ := came_iff w hw j (f.2 j u e1 e2) fun z hz => ⟨f.1 j u e1 z hz, (h.bytes hn e1).2.2 z hz⟩
      exact ⟨z', a', s', by beta_reduce; rw [Option.mem_def.1 e1, Option.map_some, e3], e4.2 e2⟩
  split
  swap
  · rename_i d
    simp only [bind_tc_ok]
    exact spec_mono (say none (alloc.vec.Vec.new U8) rfl (by simp)) fun o ho f => by rw [if_neg fun a => d ((cond f).1 a)]; exact ho
  rename_i d
  simp only [bind_assoc]
  (try dsimp only); refine spec_bind (width_spec w.ok) ?_; rintro i hi
  (try dsimp only); refine spec_bind (of_parts_is g hn i (by unfold packedLen; omega)) ?_; rintro pts hp
  (try dsimp only); refine spec_bind (read_digest_spec w.calls ((g.length hn).trans hn)) ?_; rintro rd hr
  step as ⟨body, hb⟩
  step as ⟨i1, hi1⟩
  rw [hi] at hp
  let Y (j : F) : Option (Columns st → F) := ((x j).bind fun y => y.part.bind (unpackF · (width st))).map (columns st)
  (try dsimp only); refine spec_bind (open_result w.ok w.many pts Y (fun j a => by
      obtain ⟨z, e, -⟩ := Option.bind_eq_some_iff.1 (Option.isSome_iff_exists.1 (by simpa [Y] using a)).choose_spec
      exact (h.bytes hn e).1) (by
      convert hp using 2 with j
      simp only [Y, Option.map_map]
      cases e : (x j).bind fun y => y.part.bind (unpackF · (width st)) with
      | none => rfl
      | some l =>
        obtain ⟨_, -, u⟩ := Option.bind_eq_some_iff.1 e
        obtain ⟨_, -, u⟩ := Option.bind_eq_some_iff.1 u
        exact congrArg some (ofFn_whole (unpackF_some u).2.1)) i1 r.active.len (by omega) (by simpa using w.active_length)) ?_; rintro o ho
  have eb : nats body.val = Log.bytesOf (dig rd) := by rw [hb, to_slice_val, bytesOf_dig]
  have lb : body.val.length = 48 := by simp [hb]
  refine spec_bind (Pₘ := fun v => nats v.val = Log.bytesOf (dig rd) ++ sliceBytes (width st)
    (_root_.Seed.Phase.result (τ := types st) (activeOf st m) Y) ∧ v.val.length ≤ 2 ^ 50) ?_ fun v ⟨v1, v2⟩ => ?_
  · cases e : _root_.Seed.Phase.result (τ := types st) (activeOf st m) Y with
    | none =>
      rw [e] at ho
      obtain rfl : o = none := by simpa using ho
      exact ret ⟨by rw [eb]; simp [sliceBytes], by omega⟩
    | some z =>
      rw [e] at ho
      obtain ⟨vs, rfl, ev⟩ := Option.map_eq_some_iff.1 ho
      refine spec_mono (pack_is vs.slice body ev (by rw [List.length_ofFn]; unfold packedLen; omega)) fun v hv => ?_
      have := congrArg List.length hv
      rw [List.length_append, Rust.nats_length, Rust.nats_length, packF_length, List.length_ofFn, packedLen] at this
      exact ⟨by rw [hv, eb, sliceBytes, Option.map_some, Option.getD_some, List.take_of_length_le (by simp)], by omega⟩
  refine spec_mono (say (some (dig rd, _)) v v1 v2) fun o ho f => ?_
  have all := hy.1 d
  have sp : ∀ j u, x j = some u → ∃ z a s, bodyOf H st π m .spread j u = (.spread z, a, s) ∧
      s = (u.part.bind (unpackF · (width st))).map (columns st) := fun j u e => by
    obtain ⟨u', e', d⟩ := all j (h.bytes hn e).1
    cases e.symm.trans e'
    obtain ⟨z, a, s, e3, -, e4⟩ := came_iff w hw j (f.2 j u e d) fun z hz => ⟨f.1 j u e z hz, (h.bytes hn e).2.2 z hz⟩
    exact ⟨z, a, s, e3, e4 d⟩
  rw [if_pos ((cond f).2 d)]
  refine Eq.mpr (congrArg (fun z => Outcome H st γ π c t r id k (_root_.Seed.Phase.post (planOf H st γ m) m .gather
    (.gather (some z))) .TooFew o) (Prod.ext ?_ ?_)) ho
  · rw [hr]
    let G (j : F) (u : Log.Message) : Option (F → Dig ⊕ Dig) := match bodyOf H st π m .spread j u with
      | (.spread z, _) => some z | _ => none
    refine congrArg H.read (Eq.trans (congrArg (List.flatMap _) (Eq.trans (congrArg (present _) (funext fun j => ?_))
      (g.present hn (parties_rises hn) G))) ?_)
    · rw [hX, active_planOf]
      dsimp only
      cases e : x j with
      | none => split <;> rfl
      | some u =>
        obtain ⟨z, a, s, e3, -⟩ := sp j u e
        rw [if_pos (h.bytes hn e).1]
        simp only [Option.map_some, Option.bind_some, G, e3]
    · rw [flat_filterMap]
      refine List.flatMap_congr fun q hq => ?_
      have e := g.at hn hq
      obtain ⟨z, a, s, e3, -⟩ := sp _ _ e
      rw [if_pos ((mem_parties hn).2 (g.party hn hq))]
      simp only [G, e3, Option.map_some]
      have := noted_spread w.ok (nt _ _ e).2 (congrArg (·.1) e3)
      exact congrArg Log.bytesOf this.symm
  · dsimp only
    rw [active_planOf]
    refine congrArg (_root_.Seed.Phase.result (τ := types st) (activeOf st m)) (funext fun j => ?_)
    rw [hX]
    dsimp only [Y]
    cases e : x j with
    | none => rfl
    | some u =>
      obtain ⟨z, a, s, e3, e4⟩ := sp j u e
      simp only [Option.map_some, Option.bind_some, e3, e4]

end Refine.Seed.Batch.Proof
