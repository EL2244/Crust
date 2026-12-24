import Refine.MoulinHelpedSealed.Inner.Stands
open Common MoulinMajority MoulinHelped
/-! # The reply to round 2 of a sealed batch

The channel holds one more field than in an unsealed batch, for the hashes of the seeds. It goes to the coordinator alone,
so it adds no byte to either part of the reply. -/
noncomputable section
namespace Refine.Helped.Shut
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Prep
variable {G : Setup} {X : Tables} {key : KeyInfo} {d d0 : wire.Landed} {H : Here G}

/-- d is d0 with one more field before the last two, which holds no byte of either part. -/
structure Wider (d0 d : wire.Landed) : Prop where
  two : 2 ≤ d0.fields.val.length
  fields : ∃ f, d.fields.val = d0.fields.val.insertIdx (d0.fields.val.length - 2) f
  common : ∃ s y, s.length = d0.fields.val.length ∧ CutIs d0.common s y ∧ CutIs d.common (s.insertIdx (d0.fields.val.length - 2) 0) y
  own : ∃ s y, s.length = d0.fields.val.length ∧ CutIs d0.private s y ∧ CutIs d.private (s.insertIdx (d0.fields.val.length - 2) 0) y

theorem sum_take_insert (s : List ℕ) (m n : ℕ) (hm : m ≤ s.length) : ((s.insertIdx m 0).take n).sum = (s.take (if n ≤ m then n else n - 1)).sum := by
  induction s generalizing m n with
  | nil =>
    obtain rfl : m = 0 := by simpa using hm
    cases n <;> simp
  | cons a s ih =>
    cases m with
    | zero => cases n <;> simp
    | succ m =>
      cases n with
      | zero => simp
      | succ n =>
        rw [List.insertIdx_succ_cons, List.take_succ_cons, List.sum_cons, ih m n (by simpa using hm)]
        by_cases c : n ≤ m
        · rw [if_pos c, if_pos (by omega), List.take_succ_cons, List.sum_cons]
        · rw [if_neg c, if_neg (by omega), show n + 1 - 1 = n - 1 + 1 by omega, List.take_succ_cons, List.sum_cons]
theorem slice_low {s : List ℕ} {m n : ℕ} (hm : m ≤ s.length) (h : n < m) (y : Bytes) : sliceAt (s.insertIdx m 0) n y = sliceAt s n y := by
  rw [sliceAt, sliceAt, sum_take_insert s m n hm, if_pos h.le, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_insertIdx_of_lt h]
theorem slice_high {s : List ℕ} {m n : ℕ} (hm : m ≤ s.length) (h : m ≤ n) (y : Bytes) : sliceAt (s.insertIdx m 0) (n + 1) y = sliceAt s n y := by
  rw [sliceAt, sliceAt, sum_take_insert s m (n + 1) hm, if_neg (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_insertIdx_of_gt (by omega)]; rfl
theorem same_slice {p q : Result (Slice U8)} {z : Bytes} (h : p ⦃ r => bytes r.val = z ⦄) (h' : q ⦃ r => bytes r.val = z ⦄) : p = q := by
  obtain ⟨a, ea, e⟩ := spec_imp_exists h
  obtain ⟨b, eb, e'⟩ := spec_imp_exists h'
  rw [ea, eb, show a = b from Slice.ext _ _ (bytes_inj.1 (e.trans e'.symm))]
theorem Wider.length (h : Wider d0 d) : d.fields.val.length = d0.fields.val.length + 1 := by
  obtain ⟨f, e⟩ := h.fields
  rw [e, List.length_insertIdx_of_le_length (by omega)]
theorem Wider.all_eq (h : Wider d0 d) : d.common.all = d0.common.all := by
  obtain ⟨s, y, -, a, b⟩ := h.common
  exact same_slice b.all_spec a.all_spec
/-- The last piece of the common part. -/
theorem Wider.last_eq (h : Wider d0 d) {i i0 : Usize} (e : i.val + 1 = d.fields.val.length) (e0 : i0.val + 1 = d0.fields.val.length) :
    d.common.at i = d0.common.at i0 := by
  obtain ⟨s, y, l, a, b⟩ := h.common
  have := h.length; have := h.two
  refine same_slice (b.at_spec (by rw [List.length_insertIdx_of_le_length (by omega)]; omega)) (spec_mono (a.at_spec (by omega)) fun r u => ?_)
  rw [u, show i.val = i0.val + 1 by omega, slice_high (by omega) (by omega)]
theorem Wider.own_at (h : Wider d0 d) {n : Usize} (hn : n.val + 2 < d0.fields.val.length) : d.private.at n = d0.private.at n := by
  obtain ⟨s, y, l, a, b⟩ := h.own
  refine same_slice (b.at_spec (by rw [List.length_insertIdx_of_le_length (by omega)]; omega)) (spec_mono (a.at_spec (by omega)) fun r u => ?_)
  rw [u, slice_low (by omega) (by omega)]
theorem Wider.field_at (h : Wider d0 d) {n : Usize} (hn : n.val + 2 < d0.fields.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field) d.fields n =
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field) d0.fields n := by
  have := h.length
  obtain ⟨f, e⟩ := h.fields
  rw [vec_at _ _ (by omega), vec_at _ _ (by omega)]
  congr 1
  simp only [e]
  exact List.getElem_insertIdx_of_lt (by omega) _
theorem Wider.piece (h : Wider d0 d) {n : Usize} (hn : n.val + 2 < d0.fields.val.length) (s b) : d.piece n s b = d0.piece n s b := by
  unfold wire.Landed.piece; rw [h.own_at hn]

/-! ## The step on the reply -/
section Frame
variable [E : moulin_majority.Ext]
theorem Wider.points {F : Type} (h : Wider d0 d) {n : Usize} (hn : n.val + 2 < d0.fields.val.length) (I : field.Scalar F) (a ch own start piece) :
    deal.Deal.points I a ch own d n start piece = deal.Deal.points I a ch own d0 n start piece := by
  have l (it count dealers sources length held seeded seeded_at sent sent_at) :
      deal.Deal.points_loop I ch it own d.fields d.common d.private n start piece count dealers sources length held seeded seeded_at sent sent_at =
      deal.Deal.points_loop I ch it own d0.fields d0.common d0.private n start piece count dealers sources length held seeded seeded_at sent sent_at := by
    have p := h.piece hn
    obtain ⟨f, c, q⟩ := d; obtain ⟨f0, c0, q0⟩ := d0
    unfold deal.Deal.points_loop
    congr 1
    funext ⟨_, _, _, _, _, _⟩
    simp only [deal.Deal.points_loop.body, p]
  unfold deal.Deal.points
  simp only [h.field_at hn, l]
theorem Wider.take (h : Wider d0 d) {n : Usize} (hn : n.val + 2 < d0.fields.val.length) (a ch own) :
    deal.Deal.take a ch own d n = deal.Deal.take a ch own d0 n := by
  unfold deal.Deal.take
  simp only [h.points hn]
theorem Wider.squares (h : Wider d0 d) (hn : 4 ≤ d0.fields.val.length) (a ch) : engine.Engine.squares a ch d = engine.Engine.squares a ch d0 := by
  unfold engine.Engine.squares
  simp only [h.take (n := 0#usize) (by simp; omega), h.take (n := 1#usize) (by simp; omega)]
omit E in
theorem Wider.packed_take {F : Type} (h : Wider d0 d) (hn : 3 ≤ d0.fields.val.length) (I : field.Scalar F) (ch l v into) :
    packed.take I ch l d 2#usize v into = packed.take I ch l d0 2#usize v into := by
  unfold packed.take
  simp only [show ¬ (2#usize : Usize) = 7#usize by decide, if_false, bind_tc_ok, h.field_at (n := 0#usize) (by simp; omega), h.own_at (n := 0#usize) (by simp; omega)]
end Frame
theorem third_frame (h : Wider d0 d) {p : prepare.Either} {e : prepare.Early} (hr : e.ch.round = 3#usize)
    (hm : (if p matches .Plain _ then 4 else 3) ≤ d0.fields.val.length) :
    prepare.Either.Insts.Moulin_majorityPrepareProgram.step (X := X.ext) p e d = prepare.Either.Insts.Moulin_majorityPrepareProgram.step (X := X.ext) p e d0 := by
  have r3 : e.ch.round.val = 3 := by rw [hr]; rfl
  unfold prepare.Either.Insts.Moulin_majorityPrepareProgram.step
  cases p with
  | Plain q =>
    have : plain.Plain.step (X := X.ext) q e d = plain.Plain.step (X := X.ext) q e d0 := by
      unfold plain.Plain.step plain.Plain.third
      simp only [r3, h.squares (E := X.ext) (by simpa using hm)]
    simp only [this]
  | Packed q =>
    have : packed.Packed.step (X := X.ext) q e d = packed.Packed.step (X := X.ext) q e d0 := by
      unfold packed.Packed.step packed.Packed.third
      simp only [r3, h.packed_take (by simpa using hm)]
    simp only [this]
theorem second_fields {t : MoulinHelped.Task G} (h : IsBatch t key) : (t.rounds.getD 1 []).length = (if t.slots = 0 then 4 else 3) ∧
    ∀ f ∈ t.rounds.getD 1 [], routeOf f ≠ .List ∧ routeOf f ≠ .Echo ∧ routeOf f ≠ .Spread ∧ ¬ isListed f ∧ ¬ isTagged f := by
  obtain ⟨S, ⟨K, k, w⟩, rfl⟩ := h
  cases k <;> simp [Task.rounds, Task.slots, routeOf, isListed, isTagged]
/-- The count of fields that third_frame asks for. -/
theorem third_count {x common} (hd : LandedIs .live H.l d0 x common) (hb : IsBatch H.l.task key) (hn : H.l.n = 1) (h0 : H.l.attempts = 0)
    {p : prepare.Either} (hp : (p matches .Plain _) → H.l.task.slots = 0) : (if p matches .Plain _ then 4 else 3) ≤ d0.fields.val.length := by
  rw [hd.count, Link.fields, if_pos h0, hn, (second_fields hb).1]
  cases p with
  | Plain q => rw [if_pos rfl, if_pos (hp rfl)]
  | Packed q => rw [if_neg (by simp)]; split <;> omega

/-! ## The test of the reply -/
/-- Landed::cut on fields whose parts have the forms cs and ps. -/
theorem cut_lists (mx : Usize.max = 2 ^ 64 - 1) {g : group.Group} {p z : Usize} (hz : g.size = ok z) (hp : p.val < z.val) {fields : alloc.vec.Vec wire.Field}
    {cs ps : List (List (Form × ℕ))} (few : fields.val.length ≤ 16)
    (hc : List.Forall₂ (fun (c : wire.Field) m => c.common ⦃ r => Shaped r.val m ∧ r.val.length ≤ 2 ^ 20 ⦄) fields.val cs)
    (ho : List.Forall₂ (fun (c : wire.Field) m => c.private g p ⦃ r => Shaped r.val m ∧ r.val.length ≤ 2 ^ 20 ⦄) fields.val ps)
    (z1 : sizeOf' cs.flatten ≤ 2 ^ 56) (z2 : sizeOf' ps.flatten ≤ 2 ^ 56) (incoming : Slice U8) :
    wire.Landed.cut fields g p incoming ⦃ r => let y := unframe (bytes incoming.val)
      if (cutBy cs.flatten y.1).isSome ∧ (cutBy ps.flatten y.2).isSome then ∃ d, r = some d ∧ d.fields = fields ∧
        CutIs d.common (cs.map sizeOf') y.1 ∧ CutIs d.private (ps.map sizeOf') y.2 else r = none ⦄ := by
  have n := hc.length_eq; have n' := ho.length_eq
  let P (v : alloc.vec.Vec pack.Vector) (m : List (Form × ℕ)) := Shaped v.val m ∧ v.val.length ≤ 2 ^ 20
  unfold wire.Landed.cut wire.Landed.cut_loop unframe
  refine spec_bind (parts_spec incoming mx) fun a ⟨s, e, ha, hs', he⟩ => ?_
  step as ⟨s1, h1⟩
  step as ⟨e1, h2⟩
  have h1 : s1 = s := by simpa [ha] using h1
  have h2 : e1 = e := by simpa [ha] using h2
  subst h1 h2
  refine spec_bind (index_loop _ (fun k (z : alloc.vec.Vec (alloc.vec.Vec pack.Vector) × alloc.vec.Vec (alloc.vec.Vec pack.Vector)) =>
      List.Forall₂ P z.1.val (cs.take k) ∧ List.Forall₂ P z.2.val (ps.take k))
    (fun z => List.Forall₂ P z.1.val cs ∧ List.Forall₂ P z.2.val ps)
    0#usize fields.len _ (by simp) ⟨.nil, .nil⟩ ?_ ?_) ?_
  · rintro i it it' ⟨u, v⟩ hi w ⟨h1, h2⟩
    have hi' : i.val < fields.val.length := by simpa using hi
    have F := hc.get hi' (n ▸ hi'); have F' := ho.get hi' (n' ▸ hi')
    simp only [List.get_eq_getElem] at F F'
    have l1 := h1.length_eq; have l2 := h2.length_eq
    simp at l1 l2
    simp only [wire.Landed.cut_loop.body, w, bind_tc_ok, hz]
    step as ⟨c, ec⟩
    subst ec
    refine spec_bind F fun o ho => ?_
    step as ⟨u', hu⟩
    rw [List.take_succ_eq_append_getElem (n ▸ hi'), List.take_succ_eq_append_getElem (n' ▸ hi')]
    rw [if_pos (by scalar_tac)]
    step as ⟨c, ec⟩
    subst ec
    refine spec_bind F' fun o' ho' => ?_
    step as ⟨v', hv⟩
    exact ⟨_, rfl, hu ▸ List.rel_append h1 (.cons ho .nil), hv ▸ List.rel_append h2 (.cons ho' .nil)⟩
  · rintro it it' ⟨u, v⟩ w hz
    simp only [wire.Landed.cut_loop.body, w, bind_tc_ok]
    rw [List.take_of_length_le (by simp [n]), List.take_of_length_le (by simp [n'])] at hz
    exact (spec_ok _).2 ⟨_, rfl, hz⟩
  rintro ⟨u, v⟩ ⟨h1, h2⟩
  set k := integer ((bytes incoming.val).take 4)
  step as ⟨y1, hy1, _⟩
  have c1 : bytes y1.val = ((bytes incoming.val).drop 4).take k := by
    rw [hy1, bytes_slice, he, hs', Nat.add_sub_cancel_left]
    rcases le_total incoming.val.length 4 with c | c
    · rw [List.drop_of_length_le (by simp; omega), List.drop_of_length_le (by simpa)]; simp
    · rw [min_eq_right c, List.take_eq_take_iff]; simp
  refine spec_bind (of_spec mx u.deref (by rwa [deref_val]) (by omega) z1 y1) fun o1 ho1 => ?_
  rw [c1] at ho1
  split at ho1
  swap
  · rename_i no
    subst ho1
    simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
    rw [if_neg fun z => no z.1]; trivial
  rename_i yes
  obtain ⟨c, rfl, hc⟩ := ho1
  simp only [branch_some, bind_tc_ok]
  step as ⟨y2, hy2, _⟩
  have c2 : bytes y2.val = ((bytes incoming.val).drop 4).drop k := by
    rw [hy2, bytes_drop, he, hs', List.drop_drop]
    rcases le_total incoming.val.length 4 with c | c
    · rw [List.drop_of_length_le (by simp; omega), List.drop_of_length_le (by simp; omega)]
    · rw [min_eq_right c]
      rcases le_total k (incoming.val.length - 4) with c' | c'
      · rw [min_eq_left c']
      · rw [List.drop_of_length_le (by simp; omega), List.drop_of_length_le (by simp; omega)]
  refine spec_bind (of_spec mx v.deref (by rwa [deref_val]) (by omega) z2 y2) fun o2 ho2 => ?_
  rw [c2] at ho2
  split at ho2
  · rename_i z
    obtain ⟨c', rfl, hc'⟩ := ho2
    simp only [branch_some, bind_tc_ok, spec_ok]
    rw [if_pos ⟨yes, z⟩]
    exact ⟨_, rfl, rfl, hc, hc'⟩
  · rename_i z
    subst ho2
    simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
    rw [if_neg fun u => z u.2]; trivial
/-- Fields that are neither listed nor tagged pass the tests of the loop. -/
theorem test_loop_quiet [E : moulin_majority.Ext] (h : ∀ f ∈ d.fields.val, f.route ≠ .List ∧ f.route ≠ .Echo ∧ f.route ≠ .Spread) (g i a a1 i1 s v s1 v1 v2 listed z) :
    channel.Channel.test_loop ⟨0#usize, d.fields.len⟩ g i a a1 i1 s v s1 v1 v2 listed d true z ⦃ r => r = (d, true, z) ⦄ := by
  unfold channel.Channel.test_loop
  refine index_loop _ (fun _ s => s = (true, z)) (fun s => s = (d, true, z)) 0#usize d.fields.len _ (by simp) rfl ?_ ?_
  · rintro n it it' _ hn u rfl
    have hn' : n.val < d.fields.val.length := by simpa using hn
    obtain ⟨q1, q2, q3⟩ := h _ (List.getElem_mem hn')
    simp only [channel.Channel.test_loop.body, u, bind_tc_ok, vec_at _ n hn', route_eq, q1, q2, q3, decide_false, Bool.false_eq_true, if_false,
      uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  · rintro it it' _ u rfl
    simp only [channel.Channel.test_loop.body, u, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
theorem forall₂_insert {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') {a b} (r : R a b) (m : ℕ) :
    List.Forall₂ R (l.insertIdx m a) (l'.insertIdx m b) := by
  induction h generalizing m with
  | nil => cases m; exacts [.cons r .nil, .nil]
  | cons x t ih => cases m; exacts [.cons r (.cons x t), .cons x (ih _)]
theorem flatten_insert {α : Type} (l : List (List α)) (m : ℕ) : (l.insertIdx m []).flatten = l.flatten := by
  induction l generalizing m with
  | nil => cases m <;> rfl
  | cons a l ih => cases m; exacts [rfl, by rw [List.insertIdx_succ_cons, List.flatten_cons, ih, List.flatten_cons]]
theorem map_insert {α β : Type} (φ : α → β) (l : List α) (m : ℕ) (a : α) : (l.insertIdx m a).map φ = (l.map φ).insertIdx m (φ a) := by
  induction l generalizing m with
  | nil => cases m <;> rfl
  | cons b l ih => cases m; exacts [rfl, by rw [List.insertIdx_succ_cons, List.map_cons, ih, List.map_cons, List.insertIdx_succ_cons]]
/-- The field for the hashes of the seeds adds nothing to a reply. -/
theorem Told.quiet {t : MoulinHelped.Task G} {f : wire.Field} (h : Told t f) (T : Sound t) (hb : IsBatch t key) {g} (hg : GroupIs g t) {j} (hj : j ∈ partyList t)
    {p : Usize} (e : p.val = placeOf t j) : f.route = .Tell ∧ f.common ⦃ r => Shaped r.val [] ∧ r.val.length ≤ 2 ^ 20 ⦄ ∧
      f.private g p ⦃ r => Shaped r.val [] ∧ r.val.length ≤ 2 ^ 20 ⦄ := by
  obtain ⟨l, rfl, n0, F⟩ := h
  let l0 : Link G := { l with attempts := 0 }
  have F0 : FieldIs l0 f (.octets (l.task.rounders.sort (· ≤ ·))) := ⟨F.route, trivial, F.senders, F.entry, F.targets, F.given⟩
  have ok : RoundOk l0 := roundOk_session T rfl (.inl hb.new)
  have lock : 0 < lockAt l.task := by unfold lockAt; split <;> omega
  have m : MoulinHelped.Field.octets (l.task.rounders.sort (· ≤ ·)) ∈ l0.fields := by
    rw [Link.fields, if_pos rfl, show l0.n = 0 from n0, show l0.task = l.task from rfl, (rounds_facts hb 0 lock).2.2.1 rfl]; simp
  refine ⟨F.route, spec_mono (F0.common_spec ok m) fun r u => ⟨u.1, by omega⟩, spec_mono (F0.private_spec ok m hg hj e) fun r u => ⟨?_, by omega⟩⟩
  simpa [MoulinHelped.Field.sources, MoulinHelped.Field.targets] using u.1
theorem test_second {s s' : prepare.Prepare prepare.Either} (hl : Less H.l.task 1 s s') (hw : Waiting' X .live key (bare s').early H) (hn : H.l.n = 1)
    (y : Slice U8) : channel.Channel.test (X := X.ext) s.early.ch y ⦃ r => let c := unframe (bytes y.val)
      r.2 = { s.early.ch with fields := alloc.vec.Vec.new _, listed := alloc.vec.Vec.new _ } ∧ match H.testAt X c.1 c.2 with
        | .error (a, w) => ∃ b, r.1 = .Err b ∧ ∀ l : Line, Names b a (w.elim l fun v => { l with left := some (some v) })
        | .ok x => ∃ d d0, r.1 = .Ok d ∧ LandedIs .live H.l d0 x c.1 ∧ Wider d0 d ⦄ := by
  obtain ⟨f, e, fs, es, ht, two, -, ef, -, rfl⟩ := (if_pos rfl).mp hl
  have hc := hw.ch; have ok := hw.flies.ok; have S := ok.sound; have mx := S.max
  have hg : GroupIs s.early.ch.group H.l.task := hc.group
  have me : s.early.ch.me.val = placeOf H.l.task H.l.party := hc.me_eq (by simp)
  have hf : FieldsAre H.l fs.val := hw.waits.1.fields
  have n := hf.length_eq; have few := ok.few
  have sf := second_fields hw.batch
  rw [← hn, ← hw.fields] at sf
  obtain ⟨t1, t2, t3⟩ := ht.quiet S hw.batch hg hc.member me
  obtain ⟨z, ez, hz⟩ := spec_imp_exists hg.size_spec
  have lt := placeOf_lt hc.member
  have ln : s.early.ch.fields.val.length = fs.val.length + 1 := by rw [ef, List.length_insertIdx_of_le_length (by omega)]
  obtain ⟨o0, -, ho0⟩ := spec_imp_exists (cut_spec (role := .live) ok hg hc.member hf (by rw [if_neg (by simp)]; exact me) y)
  change CutsAs .live H.l (unframe (bytes y.val)) o0 at ho0
  have each {R : wire.Field → MoulinHelped.Field G → Prop} (h : ∀ c f, f ∈ H.l.fields → FieldIs H.l c f → R c f) : List.Forall₂ R fs.val H.l.fields :=
    List.forall₂_iff_get.2 ⟨n, fun i a b => h _ _ (List.get_mem _ _) ((List.forall₂_iff_get.1 hf).2 i a b)⟩
  have cut := cut_lists mx ez (p := s.early.ch.me) (by omega) (fields := s.early.ch.fields)
    (cs := (H.l.fields.map (·.common H.l.task)).insertIdx (fs.val.length - 2) [])
    (ps := (H.l.fields.map fun f => (f.sources H.l.task H.l.party).map (f.pieceAt H.l.task ·)).insertIdx (fs.val.length - 2) []) (by omega)
    (by rw [ef]; refine forall₂_insert (List.forall₂_map_right_iff.2 (each fun c f m F => ?_)) (by exact t2) _; exact spec_mono (F.common_spec ok m) fun r u => ⟨u.1, by omega⟩)
    (by rw [ef]; refine forall₂_insert (List.forall₂_map_right_iff.2 (each fun c f m F => ?_)) (by exact t3) _
        exact spec_mono (F.private_spec ok m hg hc.member me) fun r u => ⟨u.1, by omega⟩)
    (by rw [flatten_insert]; exact size_flat ok fun f m => size_common ok m) (by rw [flatten_insert]; exact size_flat ok fun f m => size_private ok m _) y
  simp only [flatten_insert, ← List.flatMap_def, map_insert, List.map_map, ← cut_isSome] at cut
  unfold channel.Channel.test
  simp only [take_vec, bind_tc_ok]
  step as ⟨b, hb⟩
  have : b = false := by rw [hb, decide_eq_false_iff_not, ← ne_eq, ← List.length_pos_iff]; omega
  simp only [this, require_eq, bind_tc_ok, Bool.false_eq_true, not_false_eq_true, decide_true, if_true, core.result.Result.Insts.CoreOpsTry.branch]
  refine spec_bind cut fun o ho => ?_
  generalize unframe (bytes y.val) = c at ho ho0
  unfold CutsAs at ho0
  rw [if_neg (by simp)] at ho0
  cases hx : H.l.cut c.1 c.2 with
  | none =>
    rw [hx, if_neg (by simp)] at ho
    subst ho
    refine (spec_ok _).2 ⟨rfl, ?_⟩
    simp only [Here.testAt, hx]; exact ⟨_, rfl, fun _ => rfl⟩
  | some x =>
    rw [hx, if_pos (by simp)] at ho
    rw [hx] at ho0
    obtain ⟨d, rfl, df, dc, dp⟩ := ho
    obtain ⟨d0, -, D⟩ := ho0
    have pass : H.testAt X c.1 c.2 = .ok x := by
      rw [testAt_cases hw.flies hx (r := (partyList H.l.task).length) ⟨.inl rfl, le_rfl, fun j hj => by
        obtain ⟨f, m, -, u⟩ := (mem_spoiled ok hx).1 hj
        have := (sf.2 f m).2.2.2.2
        cases f <;> first | exact u.elim | exact absurd rfl this⟩,
        if_neg (not_not.2 fun f m u => absurd u (sf.2 f m).2.2.2.1), List.getElem?_eq_none le_rfl]
    have k := hc.keys
    rw [if_pos rfl] at k
    have k1 : (show alloc.vec.Vec U8 from s.early.ch.pair_keys).val.length = 64 * (partyList H.l.task).length := k.1
    dsimp only
    unfold channel.Channel.pair_keys_due
    simp only [ez, Moulin.secret_deref, bind_tc_ok]
    step as ⟨b', hb'⟩
    have : b' = false := by rw [hb', decide_eq_false_iff_not, ← ne_eq, ← List.length_pos_iff]; exact k1 ▸ by omega
    simp only [this, Bool.false_eq_true, not_false_eq_true, decide_true, if_true, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (test_loop_quiet (E := X.ext) (fun g m => ?_) ..) ?_
    · rw [df, ef] at m
      rcases List.eq_or_mem_of_mem_insertIdx m with rfl | m
      · simp [t1]
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
        have F := (List.forall₂_iff_get.1 hf).2 i hi (n ▸ hi)
        have := sf.2 _ (List.get_mem _ ⟨i, n ▸ hi⟩)
        simp only [List.get_eq_getElem] at F this
        rw [F.route]; exact ⟨this.1, this.2.1, this.2.2.1⟩
    rintro _ rfl
    simp only [uncurry_apply_pair, if_true, bind_tc_ok, pass]
    obtain ⟨q, -, u⟩ := D.cut
    have sum := sum_take_insert (H.l.fields.map fun f => sizeOf' ((f.sources H.l.task H.l.party).map (f.pieceAt H.l.task ·))) (fs.val.length - 2)
      (fs.val.length + 1) (by simp; omega)
    rw [if_neg (by omega), List.take_of_length_le (by rw [List.length_insertIdx_of_le_length (by simp; omega)]; simp [n]),
      List.take_of_length_le (by simp [n])] at sum
    have own : CutIs ⟨d.private.bytes, d0.private.starts⟩ (H.l.fields.map fun f => sizeOf' ((f.sources H.l.task H.l.party).map (f.pieceAt H.l.task ·))) c.2 :=
      ⟨dp.1, (u (by simp)).2.1, dp.2.2.trans sum⟩
    exact (spec_ok _).2 ⟨rfl, d, ⟨fs, d0.common, ⟨d.private.bytes, d0.private.starts⟩⟩, rfl, ⟨D.ok, hf, D.shared, ⟨c.2, hx, fun _ => own⟩, D.short, nofun⟩,
      two, ⟨f, df ▸ ef⟩, ⟨_, _, by simp [n], D.shared, dc⟩, ⟨_, _, by simp [n], own, dp⟩⟩
end Refine.Helped.Shut
