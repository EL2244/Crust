import Refine.Gyre.Proof.ConductBase
/-! # conduct.rs: the openings of a set of attempts -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust Classical
open _root_.Gyre _root_.Gyre.Engine
open gyre.coordinator (Coordinator Stage)
variable [ofRecord : OfRecord] [gyre.Ext] {O : Party.Oracles} {c : Coordinator} {d : Party.Lead}

/-- What follows an opening after the lock. -/
def afterOpen (d : Party.Lead) (own : List Bytes) : Plan Fq → Party.Event × Party.Lead
  | .stop => (.exhausted (d.tried + d.set.length), { d with tried := d.tried + d.set.length, mode := .over })
  | .show v note P => ((if note = [] then d else { d with tried := d.tried + d.set.length }).enter H E (.show v note P)).send [6] own .running
  | P => ({ d with tried := d.tried + d.set.length }.enter H E P).send [6] own .running
theorem shares_some {a v g o own d1} (e : d.opening O decoder a (List.length v) = some (o, own, d1)) (hl : d.locked = true)
    (hg : ∀ P, g o ≠ .lock P) :
    d.shares O H E decoder v g a = afterOpen { d1 with set := Party.Lead.feed (d.shown = 1) d1.set o } own (g o) := by
  unfold Party.Lead.shares
  rw [e]
  dsimp only
  generalize g o = P at hg
  cases P
  case stop => exact if_pos hl
  case lock => exact absurd rfl (hg _)
  all_goals rfl
theorem shares_none {a v g} (e : d.opening O decoder a (List.length v) = none) (hl : d.locked = true) :
    d.shares O H E decoder v g a = (d.formed a 5 v.length (32 * (d.members.length - 1))).fail := by
  unfold Party.Lead.shares
  rw [e]; exact if_pos hl
theorem left_spec (h : (core c).Count) : conduct.Coordinator.attempts_left c ⦃ n => n.val = (core c).rest.length ⦄ := by
  unfold conduct.Coordinator.attempts_left
  have : c.first.val ≤ c.d.val.length := h.1
  step as ⟨n, hn⟩
  simp [Core.rest, core, hn]
theorem size_spec (h : (core c).Count) : conduct.Coordinator.set_size c ⦃ n => n.val = (core c).setOf.length ⦄ := by
  unfold conduct.Coordinator.set_size
  refine spec_bind (left_spec h) fun i hi => ?_
  have e : (core c).setOf.length = min c.task.at_once.val i.val := by rw [hi]; exact List.length_take
  split
  · exact spec_mono (left_spec h) fun n hn => by rw [e, hn, ← hi, min_eq_right (by scalar_tac)]
  · rw [spec_ok, e, min_eq_left (by scalar_tac)]
theorem swap_zero {T : Type} (v : alloc.vec.Vec T) (j : Usize) {x} (h : v.val[j.val]? = some x) :
    core.slice.Slice.swap v.slice 0#usize j ⦃ s => (⟨s⟩ : alloc.vec.Vec T).val[0]? = some x ⦄ := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 h
  have hj' : j.val < v.slice.val.length := hj
  unfold core.slice.Slice.swap
  step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨s1, h1⟩; step as ⟨s2, h2⟩
  show s2.val[0]? = some v.slice.val[j.val]
  rw [h2, h1, ha, hb]
  by_cases e : j.val = 0
  · simp [e]
  · simp only [Slice.set_val_eq]
    rw [List.getElem?_set_ne e]
    exact List.getElem?_set_self (by show 0 < _; omega)
theorem verdict_done (hW : Words64) (hi : Mirrors c d) {own} (hn : Noting O d (strings own)) (hl : d.log.length < 2 ^ 57) (lk : d.locked = true)
    (hk : c.task.kind = .Sign) (hc : (core c).Count) (ht : d.tried ≤ c.first.val) {s} (hs : c.task.sharing = some s) {j : Usize} {sg n P}
    (h : Chose (core c) (node d) s.key j.val sg n P d.set) (hf : ∀ ch, c.challenges.val[j.val]? = some ch → j.val < (core c).setOf.length →
      match c.task.form with
      | .Short => n = 640 ∧ sg = finish.signature s.key ch c.psi.deref
      | .Wide => n = 1280 ∧ ∃ b, c.doubts.val[0]? = some b ∧ sg = finish.Doubt.signature b s.key ch) :
    (∀ Q, P ≠ .lock Q) ∧ conduct.Coordinator.verdict c j own ⦃ e c' => Done O (afterOpen d (strings own) P) e c' ⦄ := by
  obtain ⟨l1, -, A, B, hB, h⟩ := h
  obtain ⟨o1, o8, s', y, hs', hy, hsy⟩ := signing hi.task hn.valid hk
  obtain rfl : s = s' := Option.some.inj (hs.symm.trans hs')
  have big := words_max hW
  have c1 : c.first.val ≤ c.d.val.length := hc.1
  have c2 : c.d.val.length ≤ 64 := hc.2
  have tr := hi.tried
  have es : (core c).setOf.length = min c.task.at_once.val (c.d.val.length - c.first.val) := by simp [Core.setOf, Core.rest, core]
  have rest {i : Usize} (e : i.val = c.first.val + (core c).setOf.length) : c.d.val.drop i.val = (core c).rest.drop c.task.at_once.val := by
    rw [Core.rest, List.drop_drop, e, es]
    dsimp only [core]
    rcases le_total c.task.at_once.val (c.d.val.length - c.first.val) with q | q
    · rw [min_eq_left q]
    · rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]
  have shape : (∃ v, P = .tell v A) ∨ P = .stop ∨ ∃ v n g, P = .show v n g := by
    split at h
    · exact .inl (h.1.imp fun _ h => h.1)
    obtain ⟨-, m, hm, hB⟩ := hB
    rw [h]
    by_cases e : (core c).rest.drop c.task.at_once.val = []
    · exact .inr (.inl (Rest.nil (e ▸ hB)))
    · obtain ⟨v, n, g, -, -, e, -⟩ := hB.begin e (hi.task.atOnce ▸ o1) hi.task.wide hm fun _ h => Option.mem_unique h hy ▸ hsy
      exact .inr (.inr ⟨_, _, _, e⟩)
  refine ⟨by rintro Q rfl; simp at shape, ?_⟩
  unfold conduct.Coordinator.verdict
  refine spec_bind (size_spec hc) fun size hsize => ?_
  step as ⟨i, ei⟩; step as ⟨i1, ei1⟩
  rw [hsize] at ei ei1
  have cnt {x y} : (core { c with first := i, tried := x, challenges := y }).Count := ⟨by show i.val ≤ c.d.val.length; omega, c2⟩
  have i2 {x st P' sh} : Mirrors { c with first := i, tried := i1, challenges := x }
      { d with tried := d.tried + d.set.length, plan := P', shown := sh, set := st } :=
    { hi with tried := by dsimp only; omega, attempts := ⟨by show i.val ≤ c.d.val.length; omega, c2⟩ }
  have t2 {st P' sh} : Noting O { d with tried := d.tried + d.set.length, plan := P', shown := sh, set := st } (strings own) :=
    { hn with toFirm := { hn.toFirm with } }
  split
  · rename_i lt
    have lt : j.val < (core c).setOf.length := by rw [← hsize]; exact lt
    obtain ⟨⟨v, rfl, hv⟩, ch, hch, hS⟩ := (if_pos lt).mp h
    simp only [alloc.vec.Vec.deref_mut]
    rw [lift, bind_tc_ok]
    refine spec_bind (swap_zero c.challenges _ hch) fun w hw => ?_
    refine opened_done (next := .Settle) hW i2 t2 hl rfl (by simp [Summing]) nofun
      ⟨lk, hk, cnt, v, A, ch, rfl, by rw [Core.rest]; exact (rest ei).symm ▸ hB.1, hw, fun s' h' => ?_⟩
    obtain rfl : s = s' := Option.some.inj (hs.symm.trans h')
    have := hf ch hch lt
    dsimp only [core, node]
    split <;> rename_i e <;> rw [e] at this
    · obtain ⟨rfl, rfl⟩ := this; exact ⟨hv, hS⟩
    · obtain ⟨rfl, b, hb, rfl⟩ := this; exact ⟨hv, b, hb, hS⟩
  rename_i lt
  obtain rfl : P = B := (if_neg (by rw [← hsize]; exact lt)).mp h
  refine spec_bind (left_spec (c := { c with first := i, tried := i1 }) cnt) fun i3 hi3 => ?_
  rw [Core.rest, show (core { c with first := i, tried := i1 }).d = c.d from rfl, show (core { c with first := i, tried := i1 }).first = i from rfl,
    rest ei] at hi3
  obtain ⟨-, m, hm, hB⟩ := hB
  split
  · rename_i more
    have ne : (core c).rest.drop c.task.at_once.val ≠ [] := by rw [← List.length_pos_iff, ← hi3]; exact more
    obtain ⟨v, note, g, A', B', rfl, nn, b1, b2⟩ := hB.begin ne (hi.task.atOnce ▸ o1) hi.task.wide hm fun _ h => Option.mem_unique h hy ▸ hsy
    rw [afterOpen, if_neg nn, enter_new (by exact lk) nn]
    have er : (core { c with first := i, tried := i1 }).rest = (core c).rest.drop c.task.at_once.val := rest ei
    have ea : (node d).task.atOnce = c.task.at_once.val := hi.task.atOnce
    rw [ea] at b1 b2
    replace er : (core { c with first := i, tried := i1 }).rest = (core c).rest.drop (core c).task.at_once.val := er
    rw [← er] at b1 b2
    refine opened_done (next := .First) hW i2 t2 hl rfl (by simp [Summing]) nofun ⟨lk, rfl, .inr ⟨hk, cnt, er ▸ ne, by dsimp only [core, node]; omega, rfl,
      A', B', b1, fun s' h' => ?_⟩⟩
    obtain rfl : s = s' := Option.some.inj (hs.symm.trans h')
    exact b2
  · rename_i more
    have e : (core c).rest.drop c.task.at_once.val = [] := by rw [← List.length_eq_zero_iff, ← hi3]; scalar_tac
    obtain rfl : P = .stop := Rest.nil (e ▸ hB)
    rw [afterOpen]
    exact (spec_ok _).2 ⟨by show i1.val = _; omega, { hi with mode := rfl, tried := by dsimp only; omega, attempts := ⟨by show i.val ≤ c.d.val.length; omega, c2⟩ },
      Firm.over (d := { d with tried := d.tried + d.set.length }) { hn.toFirm with }, trivial⟩
theorem vec_slice {o : Words} {u : List Fq} (ho : Holds o.val u) {a b : Usize} {i n : ℕ} (ha : a.val = i) (hb : b.val = i + n)
    (hl : i + n ≤ u.length) : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U32) o ⟨a, b⟩ ⦃ z =>
      Holds z.val ((u.drop i).take n) ⦄ := by
  have := ho.length
  step as ⟨z, hz, _⟩
  rw [hz, List.slice, ha, hb, Nat.add_sub_cancel_left]
  exact (ho.drop i).take n
theorem vec_nth {T : Type} {v : alloc.vec.Vec T} {i : Usize} {a : T} (h : v.val[i.val]? = some a) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ z => z = a ⦄ := by
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact vec_get v i hl
theorem pushed {T : Type} {P : ℕ → T → Prop} {l : List T} {x : T} (h : ∀ i a, l[i]? = some a → P i a) (hx : P l.length x) :
    ∀ i a, (l ++ [x])[i]? = some a → P i a := fun i a e => by
  rcases lt_or_ge i l.length with c | c
  · exact h i a (by rwa [List.getElem?_append_left c] at e)
  · rw [List.getElem?_append_right c, List.getElem?_singleton] at e
    split at e <;> cases e
    rwa [show i = l.length by omega]
theorem values_2816 : finish.RESPONSE_VALUES ⦃ n => n.val = 2816 ⦄ := by
  have := N1_val; have := N2_val
  unfold finish.RESPONSE_VALUES; step*
theorem challenges_loop {k : Core} (h8 : k.setOf.length ≤ 8) (h64 : k.first.val ≤ 64) {values : Words} {u} (ho : Holds values.val u)
    (hu : u.length = k.setOf.length * 308) {P : ℕ → finish.Challenge → Prop} (hP : ∀ i dv, k.setOf[i]? = some dv → ∀ o : Slice U32,
      Holds o.val ((u.drop (i * 308)).take 308) → finish.challenge k.mu dv.deref o ⦃ P i ⦄) {n : Usize} (hn : n.val = k.setOf.length) :
    conduct.Coordinator.first_opening_loop ⟨0#usize, n⟩ k.d k.first k.mu (alloc.vec.Vec.new _) values ⦃ chs =>
      chs.val.length = k.setOf.length ∧ ∀ i ch, chs.val[i]? = some ch → P i ch ⦄ := by
  unfold conduct.Coordinator.first_opening_loop
  have : finish.DIGIT_VALUES.val = 308 := by unfold finish.DIGIT_VALUES; rfl
  have big := @usize_big
  refine index_loop _ (fun j (l : alloc.vec.Vec finish.Challenge) => l.val.length = j ∧ ∀ i ch, l.val[i]? = some ch → P i ch) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro j it it' l hj e ⟨h1, h2⟩
    simp only [conduct.Coordinator.first_opening_loop.body, e, bind_tc_ok]
    obtain ⟨dv, hd⟩ : ∃ dv, k.setOf[j.val]? = some dv := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    step as ⟨i1, e1⟩; step as ⟨i2, e2⟩; step as ⟨i3, e3⟩
    refine spec_bind (vec_slice ho (i := j.val * 308) (n := 308) (by rw [e1, this]) (by rw [e3, e2, this]; omega) (by omega)) fun z hz => ?_
    step as ⟨i4, e4⟩
    refine spec_bind (vec_nth (e4 ▸ k.set_at hd)) fun _ e5 => e5 ▸ spec_bind (hP _ _ hd z hz) fun ch hch => ?_
    step as ⟨l', hl⟩
    exact ⟨_, rfl, by simp [hl, h1], hl ▸ pushed h2 (h1 ▸ hch)⟩
  · intro it it' l e h
    simp only [conduct.Coordinator.first_opening_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ h⟩
theorem doubts_loop {k : Core} (h8 : k.setOf.length ≤ 8) (h64 : k.first.val ≤ 64) (hc : k.challenges.val.length = k.setOf.length)
    {values : Words} {u} (ho : Holds values.val u) (hu : u.length = k.setOf.length * 2816) {s : gyre.task.Sharing} {P : ℕ → finish.Doubt → Prop}
    (hP : ∀ i dv ch, k.setOf[i]? = some dv → k.challenges.val[i]? = some ch → ∀ o : Slice U32,
      Holds o.val ((u.drop (i * 2816)).take 2816) → finish.Doubt.new s.key ch dv.deref o ⦃ P i ⦄) {n : Usize} (hn : n.val = k.setOf.length) :
    conduct.Coordinator.responses_loop ⟨0#usize, n⟩ s k.d k.first k.challenges (alloc.vec.Vec.new _) values ⦃ s' ds =>
      s' = s ∧ ds.val.length = k.setOf.length ∧ ∀ i b, ds.val[i]? = some b → P i b ⦄ := by
  unfold conduct.Coordinator.responses_loop
  have big := @usize_big
  refine index_loop _ (fun j (l : alloc.vec.Vec finish.Doubt) => l.val.length = j ∧ ∀ i ch, l.val[i]? = some ch → P i ch) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro j it it' l hj e ⟨h1, h2⟩
    simp only [conduct.Coordinator.responses_loop.body, e, bind_tc_ok]
    obtain ⟨dv, hd⟩ : ∃ dv, k.setOf[j.val]? = some dv := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨ch, hch⟩ : ∃ ch, k.challenges.val[j.val]? = some ch := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    refine spec_bind values_2816 fun i0 e0 => ?_
    step as ⟨i1, e1⟩; step as ⟨i2, e2⟩
    refine spec_bind values_2816 fun i0' e0' => ?_
    step as ⟨i3, e3⟩
    refine spec_bind (vec_slice ho (i := j.val * 2816) (n := 2816) (by rw [e1, e0]) (by rw [e3, e2, e0']; omega) (by omega)) fun z hz =>
      spec_bind (vec_nth hch) fun _ e6 => ?_
    step as ⟨i4, e4⟩
    refine spec_bind (vec_nth (e4 ▸ k.set_at hd)) fun _ e5 => e5 ▸ e6 ▸ spec_bind (hP _ _ _ hd hch z hz) fun b hb => ?_
    step as ⟨l', hl⟩
    exact ⟨_, rfl, by simp [hl, h1], hl ▸ pushed h2 (h1 ▸ hb)⟩
  · intro it it' l e h
    simp only [conduct.Coordinator.responses_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, hn ▸ h⟩
end Refine.Gyre
