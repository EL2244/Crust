import Refine.FrazilRobust.Proof.List.Seeds
/-! # The tests on a Step, Pick, the note and Mask -/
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

/-- Turns from a state on. -/
def turns {α : Type} (f : Opened → α → Try (Opened × Bytes)) (a : Opened × Bytes) (l : List α) : Try (Opened × Bytes) :=
  l.foldlM (init := a) fun a x => do let b ← f a.1 x; pure (b.1, a.2 ++ b.2)
theorem turns_next {α : Type} {f : Opened → α → Try (Opened × Bytes)} {a} {l : List α} {k : ℕ} (hk : k < l.length) {z}
    (e : turns f a (l.drop k) = some z) : ∃ x, f a.1 l[k] = some x ∧ match x with
      | .ok b => turns f (b.1, a.2 ++ b.2) (l.drop (k + 1)) = some z
      | .error e => z = .error e := by
  rw [turns, List.drop_eq_getElem_cons hk, List.foldlM_cons] at e
  obtain ⟨_, e1, rfl⟩ | ⟨_, e1, e2⟩ := bind_some.1 e <;> obtain ⟨_, e3, e4⟩ | ⟨_, e3, e4⟩ := bind_some.1 e1
  · cases e4; exact ⟨_, e3, rfl⟩
  · cases pure_some.1 e4
  · cases e4
  · cases pure_ok.1 e4; exact ⟨_, e3, e2⟩
theorem taken_iff (r : moulin_core.pick.Pick) (x : Chosen) : taken r = takenOf x ↔ IsPick r x := by
  simp only [taken, takenOf, Taken.mk.injEq, IsPick, Below, IntsAre]
theorem position_at (l : list.List) {i : ℕ} (h : i < l.positions.val.length) :
    (raw l).positions[i]! = (ident l.positions.val[i].1, ident l.positions.val[i].2) := by simp [raw, Desk.pairs, h]
theorem held_mem {m : Shelf} {first h} (e : m.held first = some h) : h ∈ m := by
  obtain ⟨b, -, e⟩ := Option.bind_eq_some_iff.1 e
  exact List.mem_of_getElem? e
theorem attempt_fit {g} {m : Shelf} (hm : FitShelf g m) {x a} (e : m.attempt x = some a) : FitReady a.1 := by
  obtain ⟨h, eh, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨y, ey, rfl⟩ := Option.map_eq_some_iff.1 e
  exact (hm.2.1 h (held_mem eh)).attempts.2 y (Frazil.Proof.Lists.join_some ey).2
theorem kit_fit {g} {m : Shelf} (hm : FitShelf g m) {x a} (e : m.kit x = some a) : FitKit g.profile a.1.1 := by
  obtain ⟨h, eh, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨y, ey, rfl⟩ := Option.map_eq_some_iff.1 e
  exact (hm.2.1 h (held_mem eh)).kits.2 y (Frazil.Proof.Lists.join_some ey).2
theorem coeff_of {a : Array U64 6#usize} {v : Fp} (h : IsSix a (inSix v)) : IsP (a.val[0]'(by simp)) v := by
  have e : nats a.val = [v.val, 0, 0, 0, 0, 0] := Large.sixFrom_inj (Large.nats_length_Six a) rfl (Large.natsP_lt h.1)
    (by simpa [Large.P_pos] using ZMod.val_lt v) (by rw [← Large.elSix_eq, h.2]; simp [sixFrom, Finset.sum_range_succ, ← Large.inSix_nat, Large.inSix_zero])
  have : (a.val[0]'(by simp)).val = v.val := by simpa [nats] using List.getElem_of_eq e (i := 0) (by simp)
  exact ⟨this ▸ ZMod.val_lt _, by rw [resP, this, ZMod.natCast_zmod_val]⟩
/-- Padded constants are constants. -/
theorem padded_const {h} {o : Opened} {i v y} (e : o.padded h 4 i ⟨[], [inSix v]⟩ = some y) : ∃ w, y = ⟨[], [inSix w]⟩ := by
  unfold Opened.padded at e
  generalize o.others h = L at e
  induction L generalizing v with
  | nil => cases e; exact ⟨_, rfl⟩
  | cons a L ih =>
    rw [List.foldlM_cons] at e
    obtain ⟨z, u, r⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨w, s, rfl⟩ := Option.map_eq_some_iff.1 u
    obtain ⟨⟨l, j⟩, s', rfl⟩ := Option.map_eq_some_iff.1 (show (manyBelowP _ 1 0).map _ = some w from s)
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 (Large.manyWide_far s').1
    refine ih (v := if h.keys.me.val < a then v + x else v - x) ?_
    rw [← r]; congr 1
    split <;> simp [Large.inSix_add, Large.inSix_sub, *]

variable [X : Ext]
theorem told_spec (W : Words64) (l : list.List) (c : Usize) (reply : Slice U8) (hc : c.val < 256)
    (ha : l.bodies.val.length ≤ l.picks.val.length) (hp : l.picks.val.length ≤ 16) :
    list.List.told l c reply ⦃ r => Matches (fun v t => nats v.val = t) r (toldOf (raw l) c.val (bytes reply.val)) ⦄ := by
  have := umax W
  have z : (raw l).tale.steps = [] ↔ l.story.steps.val = [] := by simp [raw, tale]
  have len : Lengths (raw l) c.val (bytes reply.val) ↔ (reply.val.length = if l.story.steps.val = [] then 64 else
      ((l.picks.val.length - l.bodies.val.length) * 49 + 7) / 8) ∧ l.picks.val.length + c.val ≤ l.positions.val.length ∧
      0 < c.val + (l.picks.val.length - l.bodies.val.length) := by simp [Lengths, raw, tale, Desk.pairs]
  unfold list.List.told toldOf
  simp only [alloc.vec.Vec.is_empty, bind_tc_ok, List.isEmpty_iff]
  refine spec_bind (Pₘ := fun n => n.val = if l.story.steps.val = [] then 64 else ((l.picks.val.length - l.bodies.val.length) * 49 + 7) / 8) ?_
    fun n hn => ?_
  · split <;> rename_i h
    · simp
    · step as ⟨i, hi⟩
      refine spec_mono (SeedEngine.Proof.Wide.bytes_spec W i 49#usize (by simp at hi; omega) (by simp)) fun r hr => ?_
      rw [hr, hi]; simp
  rw [← hn] at len
  split <;> rename_i c1
  · rw [need_neg (by rw [len]; scalar_tac)]; exact (spec_ok _).2 rfl
  step as ⟨i1, h1⟩
  split <;> rename_i c2
  · rw [need_neg (by rw [len]; scalar_tac)]; exact (spec_ok _).2 rfl
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  split <;> rename_i c3
  · rw [need_neg (by rw [len]; scalar_tac)]; exact (spec_ok _).2 rfl
  rw [need_pos (by rw [len]; scalar_tac)]
  split <;> rename_i c4
  · rw [if_pos (z.2 c4)]; exact (spec_ok _).2 rfl
  · rw [if_neg (mt z.1 c4)]
    step as ⟨i5, h5⟩
    refine spec_mono (Large.takeP_spec W reply i5 (by simp at h5; omega)) fun r hr => ?_
    rw [show (raw l).picks.length - (raw l).bodies.length = i5.val by simp [raw, h5]]; exact hr

theorem number_spec (W : Words64) {h : Holder} (hh : FitHolder h) (r : moulin_core.pick.Pick) (x : Chosen) (a : items.Attempt) (kit : items.Kit)
    (hr : IsPick r x) (hx : MoulinTables.Fit x.pick.c) (ha : Sized 256 P a.u.val) (hk : kit.mask.val < P) :
    list.number h r a kit ⦃ v => IsP v (formOn x.pick.c ((nats a.u.val)[·]!) ((nats h.share.gamma.val)[·]!) + kit.mask.val) ⦄ := by
  have hg := hh.holds.share.vectors.gamma
  unfold list.number
  simp only [lift, bind_tc_ok, frazil.key.Share.points, uncurry_apply_pair]
  step as ⟨g, eg, _⟩
  · simp [frazil.profile.GAMMA, hg.1]
  have eg : g.val = h.share.gamma.val := by rw [eg]; simp [frazil.profile.GAMMA, List.slice, hg.1]
  refine spec_bind ((forms_holds W).1 _ _ _ g _ (by simpa using hr.2.2.2.1) hx.2 (by simpa using ha) (.inl ⟨by simpa using hr.2.2.2.2, eg ▸ hg⟩)) fun v hv => ?_
  rw [eg, deref_val] at hv
  exact Large.addP _ _ hv (Large.isP_self hk)

theorem pick_at_spec {aes} (hX : Sound aes) {h : Holder} (hh : FitHolder h) (st : stock.Stock) (l : list.List) (i : Usize) (out : alloc.vec.Vec U8) {x}
    (hm : FitShelf h.share.group st.val) (hc : Committed st.val (raw l)) (mid : Mid h.share.group h.keys.me.val l) (hi : i.val = l.picks.val.length)
    (lt : i.val < l.positions.val.length) (ho : out.val.length < 2 ^ 50) (e : (raw l).pickAt h st.val i.val = some x) :
    list.List.pick_at l h st i out ⦃ r l' out' => match r, x with
      | .Ok (), .ok y => raw l' = y.1 ∧ bytes out'.val = bytes out.val ++ y.2 ∧ out'.val.length = out.val.length + 52 ∧ Mid h.share.group h.keys.me.val l' ∧
          l' = { l with picks := l'.picks, numbers := l'.numbers } ∧ l'.picks.val.length = l.picks.val.length + 1
      | .Err e, .error e' => e = e' ∧ l' = l
      | _, _ => False ⦄ := by
  have W := hX.words
  have := mid.seats; have := mid.numbers.1
  have sent := hc _ (show (raw l).positions[i.val]! ∈ _ by rw [getElem!_pos _ _ (by simpa [raw, Desk.pairs] using lt)]; exact List.getElem_mem _)
  rw [Opened.pickAt] at e
  rw [position_at l lt] at e sent
  unfold list.List.pick_at
  simp only [index_eq _ i lt]
  generalize l.positions.val[i.val] = names at e sent
  obtain ⟨an, kn⟩ := names
  simp only [bind_tc_ok, uncurry_apply_pair, attempt_eq, kit_eq, Shelf.attemptMark] at sent ⊢
  generalize ea : Shelf.attempt st.val (ident an) = o at e sent
  rcases o with _ | ⟨ready, held⟩
  · cases try_inj.1 e; exact (spec_ok _).2 ⟨rfl, rfl⟩
  generalize ek : Shelf.kit st.val (ident kn) = o at e
  rcases o with _ | ⟨⟨kit, mark⟩, batch⟩
  · cases try_inj.1 e; exact (spec_ok _).2 ⟨rfl, rfl⟩
  have fit := attempt_fit hm ea
  have hw := fit.w
  rw [if_neg (by simpa using sent)] at hw
  obtain ⟨y, e2, e⟩ := drawn_bind e
  have dig : IsDigits ready.w.deref.val fun k => ((nats ready.w.val)[k.val]! : ℕ) := by rw [deref_val]; exact Frazil.Proof.Lists.digits_of hw
  refine spec_bind (Pₘ := fun t => t.val = l.story.shown.val) ((spec_ok _).2 rfl) fun κ hκ => ?_
  simp only [group_eq, bind_tc_ok]
  refine spec_bind (Frazil.Proof.picked_spec hX _ (hh.holds.share.group.mono hh.sizes.served) h.table l.mu l.story.first κ i _ _ y hh.table dig
    (by rw [hκ]; exact e2)) fun r hr => ?_
  change must .Test (chosen _ (bytes l.mu.val) _ y) >>= _ = _ at e
  generalize ec : chosen _ (bytes l.mu.val) _ y = c at e hr
  cases hr with
  | none => cases try_inj.1 e; exact (spec_ok _).2 ⟨rfl, rfl⟩
  | @some r z hr =>
    cases pure_some.1 e
    have good := Frazil.Proof.chosen_fit ec
    refine spec_bind (number_spec W hh r.pick z ready.data kit hr.2 good fit.data.2.1 (kit_fit hm ek).1) fun v hv =>
      spec_bind (push_at W _ _ (by omega)) fun ns en => spec_bind (Frazil.Proof.challenge_spec r.pick z out W hr.2 (by omega)) fun o ⟨eo, lo'⟩ =>
      spec_bind (push_at W _ _ (by omega)) fun ps ep => (spec_ok _).2 ⟨by simp [raw, en, ep, (taken_iff _ _).2 hr.2, nats, hv.val], eo, lo',
        ⟨mid.red, mid.signers, mid.stocked, mid.seats, mid.points, ⟨by simp [ep]; omega, fun y hy => ?_⟩, ⟨by simp [en, ep, this], fun y hy => ?_⟩,
          mid.shown, mid.told⟩, rfl, by simp [ep]⟩
    · rcases List.mem_append.1 (ep ▸ hy) with h | h
      · exact mid.picks.2 y h
      · exact ⟨z, List.mem_singleton.1 h ▸ hr.2, good⟩
    · rcases List.mem_append.1 (en ▸ hy) with h | h
      · exact mid.numbers.2 y h
      · exact List.mem_singleton.1 h ▸ hv.1

theorem pick_spec {aes} (hX : Sound aes) {h : Holder} (hh : FitHolder h) (st : stock.Stock) (l : list.List) (c : Usize) {x}
    (hm : FitShelf h.share.group st.val) (hc : Committed st.val (raw l)) (mid : Mid h.share.group h.keys.me.val l)
    (le : l.picks.val.length + c.val ≤ l.positions.val.length)
    (e : (raw l).inTurn (Opened.pickAt h st.val) (List.range' l.picks.val.length c.val) = some x) :
    list.List.pick l h st c ⦃ r l' => l' = { l with picks := l'.picks, numbers := l'.numbers } ∧ match r, x with
      | .Ok v, .ok y => raw l' = y.1 ∧ bytes v.val = y.2 ∧ Mid h.share.group h.keys.me.val l' ∧ l'.picks.val.length = l.picks.val.length + c.val
      | .Err e, .error e' => e = e'
      | _, _ => False ⦄ := by
  have := umax hX.words
  have := mid.seats
  unfold list.List.pick
  step as ⟨n, hn⟩
  step as ⟨b, hb⟩
  have hb : b.val = l.picks.val.length + c.val := by simpa using hb
  unfold list.List.pick_loop
  let I (k : ℕ) (s : list.List × alloc.vec.Vec U8 × core.result.Result Unit Abort) : Prop :=
    s.1 = { l with picks := s.1.picks, numbers := s.1.numbers } ∧ l.picks.val.length ≤ k ∧ match s.2.2 with
      | .Ok () => turns (Opened.pickAt h st.val) (raw s.1, bytes s.2.1.val) ((List.range' l.picks.val.length c.val).drop (k - l.picks.val.length)) = some x ∧
          Mid h.share.group h.keys.me.val s.1 ∧ s.1.picks.val.length = k ∧ s.2.1.val.length ≤ 52 * k
      | .Err e => x = .error e
  refine spec_bind (index_loop _ I (I b.val) _ b _ (by simp; omega) ⟨rfl, by simp, by simpa [turns, Opened.inTurn] using e, mid, by simp, by simp⟩ ?_ ?_) ?_
  · rintro i it it' ⟨l', out, r⟩ hi n ⟨s1, s2, s3⟩
    simp only [list.List.pick_loop.body, n, bind_tc_ok, uncurry_apply_pair]
    cases r with
    | Err e =>
      simp only [core.result.Result.is_ok, bind_tc_ok, Bool.false_eq_true, if_false]
      exact (spec_ok _).2 ⟨_, rfl, s1, by omega, s3⟩
    | Ok u =>
      obtain ⟨t1, t2, t3, t4⟩ := s3
      dsimp only at s1 t1 t2 t3 t4
      obtain ⟨y, e1, e2⟩ := turns_next (by simp; omega) t1
      rw [List.getElem_range', one_mul, Nat.add_sub_cancel' s2] at e1
      have p : l'.positions = l.positions := by rw [s1]
      simp only [core.result.Result.is_ok, bind_tc_ok, if_true]
      refine spec_bind (pick_at_spec hX hh st l' i out hm (by simpa only [Committed, raw, p] using hc) t2 t3.symm (by rw [p]; omega) (by omega) e1) ?_
      rintro ⟨r, l'', out'⟩ t
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rcases r with _ | _ <;> rcases y with _ | y <;> first | exact t.elim | skip
      · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := t
        refine ⟨by rw [a5, s1], by omega, ?_, a4, by dsimp only; omega, by dsimp only; omega⟩
        rwa [a1, a2, show i.val + 1 - l.picks.val.length = i.val - l.picks.val.length + 1 by omega]
      · exact ⟨t.2 ▸ s1, by omega, t.1 ▸ e2⟩
  · rintro it it' ⟨l', out, r⟩ n s
    simp only [list.List.pick_loop.body, n, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, s⟩
  · rintro ⟨l', out, r⟩ ⟨s1, -, s3⟩
    cases r with
    | Err e =>
      cases (s3 : x = _)
      simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_eq]
      exact (spec_ok _).2 ⟨s1, rfl⟩
    | Ok u =>
      obtain ⟨t1, t2, t3, -⟩ := s3
      rw [List.drop_of_length_le (by simp; omega)] at t1
      cases pure_some.1 t1
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      exact (spec_ok _).2 ⟨s1, rfl, rfl, t2, hb ▸ t3⟩

theorem note_spec (W : Words64) (l : list.List) (c : Usize) (b reply : Slice U8) (told : Slice U64) (o : Opened)
    (hc : l.picks.val.length = o.picks.length + c.val) (h1 : l.story.steps.val.length ≤ 32) (h2 : l.story.hashes.val.length ≤ 16) (h3 : l.story.numbers.val.length ≤ 16)
    (h4 : told.val.length ≤ 16) (h5 : l.picks.val.length ≤ 16) : list.List.note l c b reply told ⦃ l' =>
      raw l' = noted o (raw l) c.val (bytes b.val) (bytes reply.val) (nats told.val) ∧ l'.story.numbers.val = l.story.numbers.val ++ told.val ∧
      l' = { l with story := { l.story with steps := l'.story.steps, hashes := l'.story.hashes, numbers := l'.story.numbers } } ⦄ := by
  have := umax W
  unfold list.List.note list.List.note_loop
  refine spec_bind (d_spec W _) fun a ha => spec_bind (Frazil.Proof.step_spec _ _ _ _) fun d hd => spec_bind (push_at W _ _ (by omega)) fun v ev => ?_
  step as ⟨i, hi⟩
  have hi : i.val = o.picks.length := by simp at hi; omega
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec (Array U8 48#usize)) => i.val ≤ k ∧ v.val = l.story.hashes.val ++
    ((l.picks.val.take k).drop i.val).map (·.ctilde)) (fun v => v.val = l.story.hashes.val ++ (l.picks.val.drop i.val).map (·.ctilde)) _ _ _
    (by simp; omega) ⟨le_rfl, by simp⟩ ?_ ?_) fun w ew => ?_
  · rintro k it it' v hk e ⟨q1, q2⟩
    have hk : k.val < l.picks.val.length := by simpa using hk
    simp only [list.List.note_loop.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ k hk]
    refine spec_bind (push_at W _ _ (by simp [q2]; omega)) fun w ew => (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
    rw [ew, q2, List.take_succ_eq_append_getElem hk, List.drop_append_of_le_length (by simp; omega)]; simp
  · rintro it it' v e ⟨-, q⟩
    simp only [list.List.note_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using q⟩
  refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by omega)) fun u eu => (spec_ok _).2 ⟨?_, eu, rfl⟩
  simp [raw, noted, tale, ev, ew, eu, hd, ha, ← hi, ← List.map_drop, taken, Function.comp_def]

end Refine.FrazilRobust.Proof.Lists
