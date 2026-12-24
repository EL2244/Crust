import Sylvanite.Proof.Impl.BridgeHolderJobs
import Sylvanite.Proof.Impl.Erase
import Sylvanite.Spec.Lemmas.Code.SchemeNames
import Sylvanite.Proof.Impl.ApiLenCode
import Sylvanite.Proof.Impl.BridgeSystem
import Sylvanite.Spec.Code.SchemeDefs
/-! The calls of code/bridge/src/holder.rs. -/
open Aeneas Aeneas.Std sylvanite_bridge Result holder

namespace Sylvanite.Impl.Hold
open Bridge (le Buf Ends)
variable {S K St Sk E R : Type} {I : sylvanite_core.scheme.Scheme S K St Sk E} {J : sylvanite_core.error.Rand R}
  {h : Holder K St} {x : Record}

@[simp] theorem deref_val {α} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]

theorem wipe {α} (xs : alloc.vec.Vec Buf) (f : Result α) : (do
    let (s, _) ← lift (alloc.vec.Vec.deref_mut xs)
    let _ ← sylvanite_core.erase.strings s
    f) = f := by
  obtain ⟨_, e, -⟩ := WP.spec_imp_exists (Api.erase_strings_spec xs.deref_mut.1)
  simp only [lift, bind_tc_ok]
  exact (congrArg (· >>= _) e).trans (bind_tc_ok ..)

/-- A well-formed object that waits for nothing. -/
structure Idle (h : Holder K St) : Prop extends WF h where
  idle : h.wait = .Nothing

theorem WF.set (w : WF h) (i : h.wait = .Nothing) {v : alloc.vec.Vec (Option (Job St))} (l : v.length ≤ 64) (o : Once v.val)
    (k : live v.val ≠ [] → h.key.isSome) : WF { h with jobs := v } :=
  { w with
    slots := l, once := o, check := fun _ _ _ e => nomatch i.symm.trans e
    jobs := fun j m => have m : j ∈ live v.val := by simpa using m
      ⟨k (List.ne_nil_of_mem m), (find_some o).2 ⟨m, rfl⟩⟩ }

theorem WF.key (w : WF h) {c j} (e : job h c = some j) : h.key.isSome :=
  (w.jobs j (by simpa using ((find_some w.once).1 e).1)).1

theorem WF.idle (w : WF h) : Idle { h with wait := .Nothing } :=
  ⟨{ w with check := nofun, wait := fun n => (n rfl).elim }, rfl⟩

theorem taken (w : Idle h) {c j} {v : alloc.vec.Vec (Option (Job St))} (e : job h c = some j) (l : v.length = h.jobs.length)
    (p : (live h.jobs.val).Perm (j :: live v.val)) : WF { h with jobs := v } ∧ Puts h c none { h with jobs := v } := by
  obtain ⟨o, a, -, b⟩ := find_perm p w.once
  obtain rfl : j.number = c := ((find_some w.once).1 e).2
  refine ⟨w.set w.idle (l ▸ w.slots) o fun _ => w.key e, rfl, fun d => ?_, ?_⟩
  · split
    · subst d; exact a
    · exact (b d ‹_›).symm
  · simp [opened, count_live, e, p.length_eq]

theorem Idle.keyed (w : Idle h) (k : K) : WF { h with key := some k } :=
  { w.toWF with jobs := fun j m => ⟨rfl, (w.jobs j m).2⟩ }

theorem give_up_spec (w : Idle h) (rec : Option Record) (c) (rng : R) :
    give_up h c ⦃ y h' => WF h' ∧ Begins I J h rng rec (.Cancel c) (.End y) h' rng ⦄ := by
  unfold give_up
  step with take_spec as ⟨o, v, eo, l, z, p⟩
  have eo : job h c = o := eo.symm
  cases o with
  | none => simp only [WP.spec_ok, z rfl, Begins, eo, if_true]; exact ⟨w.toWF, rfl, rfl, rfl⟩
  | some j =>
    obtain ⟨w', st⟩ := taken w eo l p
    simp only [Begins, eo, reduceCtorEq, if_false, WP.spec_ok]
    exact ⟨w', rfl, st, trivial⟩

theorem validate_spec (w : Idle h) (rec) (pk : Buf) (rng : R) (rt : Returns I J h rng (.Validate pk)) :
    validate I h pk.deref ⦃ y h' => WF h' ∧ Begins I J h rng rec (.Validate pk) (.End y) h' rng ⦄ := by
  obtain ⟨y, ey, sh⟩ := rt
  unfold validate
  by_cases a : h.key.isSome
  · simp only [Begins, if_pos a]
    erw [if_pos a]; exact (WP.spec_ok _).2 ⟨w.toWF, rfl, rfl, rfl⟩
  simp only [Begins, if_neg a]
  erw [if_neg a]
  simp only [ey, bind_tc_ok]
  cases y with
  | Err _ => exact (WP.spec_ok _).2 ⟨w.toWF, _, rfl, rfl, rfl, rfl⟩
  | Ok k =>
    obtain ⟨z, ez⟩ := sh k rfl
    by_cases t : h.trusted
    · simp only [if_pos t, ez, bind_tc_ok]
      exact (WP.spec_ok _).2 ⟨w.keyed k, _, rfl, z, rfl, rfl, rfl, rfl⟩
    · simp only [if_neg t]
      exact (WP.spec_ok _).2 ⟨w.keyed k, _, rfl, rfl, rfl, rfl⟩

theorem load_spec (w : Idle h) (rec) (sh : Buf) (rng : R) (rt : Returns I J h rng (.Load sh)) :
    load I h sh.deref ⦃ y h' => WF h' ∧ Begins I J h rng rec (.Load sh) (.End y) h' rng ⦄ := by
  obtain ⟨y, ey⟩ := rt
  unfold load
  by_cases t : h.trusted
  swap
  · simp only [Begins, if_neg t, if_pos (Bool.eq_false_iff.2 t)]; exact (WP.spec_ok _).2 ⟨w.toWF, rfl, rfl, rfl⟩
  simp only [Begins, if_pos t, if_neg (show ¬ h.trusted = false by simp [t])]
  by_cases a : h.key.isSome
  · simp only [if_pos a]
    erw [if_pos a]; exact (WP.spec_ok _).2 ⟨w.toWF, rfl, rfl, rfl⟩
  simp only [if_neg a]
  erw [if_neg a]
  simp only [ey, bind_tc_ok]
  cases y with
  | Err _ => exact (WP.spec_ok _).2 ⟨w.toWF, _, rfl, rfl, rfl, rfl⟩
  | Ok k => exact (WP.spec_ok _).2 ⟨w.keyed k, _, rfl, rfl, rfl, rfl⟩

theorem Renews.idle {t y g} (r : Renews h x t y g) (w : Idle h) : Idle g := by
  rw [r.2]; split
  · exact ⟨{ w.toWF with spent := Nat.zero_le _, wait := fun n => (n w.idle).elim }, w.idle⟩
  · exact w

theorem renewed_spec (w : WF h) (t : U64) : renewed h x t ⦃ y g => Renews h x t y g ⦄ := by
  have := w.period
  unfold renewed Renews current
  step as ⟨m, hm⟩
  have := Nat.mod_le t.val h.period.val
  step as ⟨p, hp⟩
  rw [show t.val / h.period.val * h.period.val = p.val by have := Nat.div_add_mod' t.val h.period.val; omega]
  by_cases c : x.period < p
  · rw [if_pos c, if_pos (show x.period.val < p.val from c)]
    by_cases e : h.era < p <;> have e' := e <;> rw [UScalar.lt_equiv] at e' <;> simp [e, e']
  · rw [if_neg c, if_neg (show ¬ x.period.val < p.val from c)]
    by_cases e : h.era < x.period <;> have e' := e <;> rw [UScalar.lt_equiv] at e' <;> simp [e, e']

theorem spent_spec (y : Record) : holder.spent h y ⦃ b => b = true ↔ Spent h y ⦄ := by
  unfold holder.spent Spent
  split <;> simp only [WP.spec_ok, decide_eq_true_eq, true_iff] <;> scalar_tac

theorem at_spec (h : Holder K St) (c) : job_at h.jobs.deref c ⦃ i => i.val ≤ h.jobs.val.length ∧
    (i.val < h.jobs.val.length ↔ job h c ≠ none) ⦄ :=
  WP.spec_mono (job_at_spec _ _) fun _ e => by
    rw [deref_val] at e; rw [e]; exact ⟨List.findIdx_le_length, job_lt⟩

open Classical in
theorem refusal_spec (y : Record) (c : U64) (t : Buf) (xs : alloc.vec.Vec Buf) : refusal h y c t.deref xs.deref ⦃ o => o =
    if ¬ Fit h.shape t xs then some .Input else if h.key = none ∨ job h c ≠ none then some .Unknown
    else if Spent h y ∨ 64 ≤ opened h then some .Limit else none ⦄ := by
  unfold refusal MAX_JOBS
  step with fits_spec as ⟨a, ha⟩
  split
  swap; · rw [if_pos fun e => ‹¬ _› (ha.2 e)]; simp
  rw [if_neg (not_not.2 (ha.1 ‹_›))]
  split
  · rw [if_pos (.inl (Option.isNone_iff_eq_none.1 ‹_›))]; simp
  have m : h.key ≠ none := mt Option.isNone_iff_eq_none.2 ‹_›
  step with at_spec as ⟨i, _, j⟩
  split
  · rw [if_pos (.inr (j.1 (by scalar_tac)))]; simp
  rw [if_neg (not_or.2 ⟨m, fun e => by have := j.2 e; scalar_tac⟩)]
  step with spent_spec as ⟨b, hb⟩
  split
  · rw [if_pos (.inl (hb.1 ‹_›))]; simp
  have ns : ¬ Spent h y := mt hb.2 ‹_›
  step with open_spec as ⟨n, hn⟩
  have hn : n.val = opened h := by simpa [opened] using hn
  split
  · rw [if_pos (.inr (by scalar_tac))]; simp
  · rw [if_neg (not_or.2 ⟨ns, by scalar_tac⟩)]; simp

theorem start_spec (w : Idle h) (y : Record) (c : U64) (t : Buf) (xs : alloc.vec.Vec Buf) (rng : R)
    (rt : ∀ k, h.key = some k → Ends (sylvanite_core.scheme.blind_with I J k xs t.deref rng)) :
    start I J h y rng c t.deref xs ⦃ r h' rng' => WF h' ∧ Starts I J h y c t xs rng (.End r) h' rng' ⦄ := by
  unfold start Starts
  step with refusal_spec as ⟨o, ho⟩
  subst ho
  split_ifs with a b d
  rotate_right
  any_goals
    simp only [wipe, WP.spec_ok]
    exact ⟨w.toWF, rfl, rfl, rfl⟩
  simp only [not_or, not_not, not_le] at b d
  obtain ⟨k, ek⟩ := Option.ne_none_iff_exists'.1 b.1
  obtain ⟨⟨z, rng'⟩, ey⟩ := rt k ek
  have hk : { h with key := some k } = h := by rw [← ek]
  unfold blind
  simp only [sylvanite_ct.public_slice, bind_tc_ok, ek, ey]
  rcases z with ⟨q, st⟩ | _ <;> erw [bind_tc_ok]
  swap; · exact (WP.spec_ok _).2 ⟨hk ▸ w.toWF, k, _, rfl, ey, rfl, hk⟩
  obtain ⟨v, ev, l, p⟩ := WP.spec_imp_exists
    (place_spec h.jobs ⟨c, st⟩ 64 (by omega) w.slots (by rw [← count_live]; exact d.2))
  change WP.spec (place h.jobs ⟨c, st⟩ >>= fun v => ok (Reply.Request q, { h with key := some k, jobs := v }, rng')) _
  simp only [ev, bind_tc_ok, WP.spec_ok]
  have on := once_perm p w.once b.2
  obtain ⟨-, -, a, e⟩ := find_perm p on
  rw [← ek]
  refine ⟨w.set w.idle l on fun _ => by simp [ek], k, _, ek, ey, rfl, rfl, fun d => ?_, ?_⟩
  · split
    · subst d; exact a
    · exact e d ‹_›
  · simp [opened, count_live, b.2, p.length_eq]

theorem count_spec (w : Idle h) (y : Record) (c : U64) (resp : Buf) (rng : R) :
    count h y c resp ⦃ u h' => WF h' ∧ Counts h y c resp rng u h' rng ⦄ := by
  have := w.limit
  have sp := w.spent
  unfold count Counts
  step with at_spec as ⟨i, le, j⟩
  split
  · rw [if_pos (not_not.1 (mt j.2 (by simp only [alloc.vec.Vec.len, alloc.vec.Vec.length] at *; scalar_tac)))]
    simp only [holder.fail, bind_tc_ok, WP.spec_ok]; exact ⟨w.toWF, rfl, rfl, rfl⟩
  have nj : job h c ≠ none := j.1 (le.lt_of_ne fun q => ‹¬ _› (UScalar.eq_of_val_eq (by simpa using q)))
  rw [if_neg nj]
  step with spent_spec as ⟨b, hb⟩
  split
  · rw [if_pos (hb.1 ‹_›)]
    simp only [holder.fail, bind_tc_ok, WP.spec_ok]; exact ⟨w.toWF, rfl, rfl, rfl⟩
  have ns : ¬ Spent h y := mt hb.2 ‹_›
  rw [if_neg ns]
  simp only [Spent, not_or, not_le] at ns
  step as ⟨m, hm⟩
  step with write_spec as ⟨u, hu⟩
  step as ⟨n, hn⟩
  step with write_spec as ⟨v, hv⟩
  refine ⟨{ w.toWF with spent := by show m.val ≤ h.burst.val; omega, check := ?_, wait := fun _ => by show 0 < m.val; omega },
    m, v, u, hm, by simpa [hn] using hv, hu, rfl, rfl⟩
  rintro _ _ _ ⟨⟩
  exact nj

theorem busy (record c) (rng : R) (n : h.wait ≠ .Nothing) : begin I J h record c rng = ok (.End (.Fail .Store), h, rng) := by
  unfold begin
  cases e : h.wait <;> simp [waits, holder.fail, e] at n ⊢

theorem Renews.key {t y g} (r : Renews h x t y g) : g.key = h.key := by rw [r.2]; split <;> rfl

theorem begin_spec (record c) (rng : R) (w : WF h) (id : h.wait = .Nothing) (rt : Returns I J h rng c) :
    begin I J h record c rng ⦃ s h' rng' => WF h' ∧ ∃ rec, Read record rec ∧ Begins I J h rng rec c s h' rng' ⦄ := by
  have i : Idle h := ⟨w, id⟩
  unfold begin
  simp only [id, waits, bind_tc_ok, Bool.false_eq_true, if_false]
  refine WP.spec_bind (Pₘ := Read record) ?_ fun rec rd => ?_
  · cases record with
    | none => exact (WP.spec_ok _).2 nofun
    | some b => exact read_spec b
  cases c <;> dsimp only
  case Validate pk =>
    obtain ⟨⟨y, g⟩, ey, q⟩ := WP.spec_imp_exists (validate_spec i rec pk rng rt)
    simp only [ey, bind_tc_ok, WP.spec_ok]; exact ⟨q.1, rec, rd, q.2⟩
  case Load pk =>
    obtain ⟨⟨y, g⟩, ey, q⟩ := WP.spec_imp_exists (load_spec i rec pk rng rt)
    simp only [ey, bind_tc_ok, WP.spec_ok]; exact ⟨q.1, rec, rd, q.2⟩
  case Cancel c =>
    obtain ⟨⟨y, g⟩, ey, q⟩ := WP.spec_imp_exists (give_up_spec (I := I) (J := J) i rec c rng)
    simp only [ey, bind_tc_ok, WP.spec_ok]; exact ⟨q.1, rec, rd, q.2⟩
  case Blind c t xs now =>
    cases rec with
    | none =>
      simp only [wipe, bind_tc_ok, holder.fail, WP.spec_ok]
      exact ⟨w, none, rd, rfl, rfl, rfl⟩
    | some x =>
      obtain ⟨⟨y, g⟩, ey, qy⟩ := WP.spec_imp_exists (renewed_spec (x := x) w now)
      obtain ⟨⟨r, g', rng'⟩, er, q⟩ := WP.spec_imp_exists
        (start_spec (Renews.idle qy i) y c t xs rng fun k e => rt k (Renews.key qy ▸ e))
      simp only [ey, bind_tc_ok]
      change WP.spec (start I J g y rng c t.deref xs >>= _) _
      rw [er, bind_tc_ok]
      exact (WP.spec_ok _).2 ⟨q.1, _, rd, y, g, qy, q.2⟩
  case Finalize c resp now =>
    cases rec with
    | none =>
      simp only [bind_tc_ok, holder.fail, WP.spec_ok]
      exact ⟨w, none, rd, rfl, rfl, rfl⟩
    | some x =>
      obtain ⟨⟨y, g⟩, ey, qy⟩ := WP.spec_imp_exists (renewed_spec (x := x) w now)
      obtain ⟨⟨r, g'⟩, er, q⟩ := WP.spec_imp_exists (count_spec (Renews.idle qy i) y c resp rng)
      simp only [ey, bind_tc_ok]
      change WP.spec (count g y c resp >>= _) _
      rw [er, bind_tc_ok]
      exact (WP.spec_ok _).2 ⟨q.1, _, rd, y, g, qy, q.2⟩

theorem resume_spec (saved) (w : WF h) (rt : ∀ c resp b j k, h.wait = .Check c resp b → saved = true → job h c = some j →
      h.key = some k → Ends (I.finalize k j.state resp.deref)) :
    resume I h saved ⦃ s h' => WF h' ∧ Resumes I h saved s h' ⦄ := by
  have i := w.idle
  unfold resume Resumes
  simp only [core.mem.replace]
  cases e : h.wait <;> cases saved <;>
    simp only [Bool.false_eq_true, if_false, if_true, holder.fail, bind_tc_ok, WP.spec_ok]
  any_goals exact ⟨i.toWF, rfl, rfl⟩
  swap
  · have := w.wait (by simp [e])
    have := w.spent
    step as ⟨n, hn⟩
    exact ⟨{ i.toWF with spent := by show n.val ≤ h.burst.val; omega, wait := fun n => (n rfl).elim }, n, by omega, rfl⟩
  rename_i c resp b
  obtain ⟨j, ej⟩ := Option.ne_none_iff_exists'.1 (w.check _ _ _ e)
  obtain ⟨k, ek⟩ := Option.isSome_iff_exists.1 (w.key ej)
  obtain ⟨⟨y, st⟩, ey⟩ := rt _ _ _ j k e rfl ej ek
  unfold check
  step with take_spec as ⟨o, v, eo, l, _, p⟩
  obtain rfl : some j = o := ej.symm.trans eo.symm
  obtain ⟨w', pt⟩ := taken i ej l p
  simp only [ek, ey, bind_tc_ok] at w' pt ⊢
  cases y <;> erw [bind_tc_ok]
  · exact (WP.spec_ok _).2 ⟨{ w' with check := nofun, wait := fun _ => w.wait (by simp [e]) },
      j, k, _, st, _, ej, rfl, ey, pt, rfl, rfl⟩
  · simp only [holder.fail, bind_tc_ok, WP.spec_ok]
    exact ⟨w', j, k, _, st, _, ej, rfl, ey, pt, rfl, rfl⟩

theorem head_ok {α} (list : Slice Buf) (n : list.val ≠ []) (f : Buf → Result α) : ∃ r, list.val.head? = some r ∧
    (do let v ← Slice.index_usize list 0#usize
        let r ← alloc.vec.CloneVec.clone core.clone.CloneU8 v
        f r) = f r := by
  have l : 0 < list.val.length := List.length_pos_iff.2 n
  obtain ⟨v, ev, q⟩ := WP.spec_imp_exists (Slice.index_usize_spec list 0#usize l)
  refine ⟨v, by rw [q, List.head?_eq_getElem?]; simp [l], ?_⟩
  obtain ⟨u, eu, rfl⟩ := WP.spec_imp_exists
    (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := v.slice) fun _ _ => rfl)
  simp only [ev, alloc.vec.CloneVec.clone, eu, bind_tc_ok]

theorem new_ok {code limit burst period trusted list} (e : holder.new I code limit burst period trusted list = ok (some h)) :
    WF h ∧ h.code = code ∧ h.limit = limit ∧ h.burst = burst ∧ h.period = period ∧ h.trusted = trusted ∧
    list.val.head? = some h.key_ref ∧ sylvanite_core.scheme.shape code = .ok (some h.shape) ∧
    h.key = none ∧ h.era.val = 0 ∧ h.spent.val = 0 ∧ h.jobs.val = [] ∧ h.wait = .Nothing := by
  unfold holder.new MAX_LIMIT at e
  dsimp only at e
  split_ifs at e with l u p m
  any_goals (cases Result.ok_injective e; done)
  obtain ⟨_ | s, es⟩ := Bridge.bind_inv e <;> rw [es, bind_tc_ok] at e
  · cases Result.ok_injective e
  obtain ⟨r, hr, er⟩ := head_ok list (fun z => m (by scalar_tac)) _
  cases Result.ok_injective (er.symm.trans e)
  exact ⟨⟨by scalar_tac, by scalar_tac, by simp, by simp, by simp, by simp, nofun, fun n => (n rfl).elim⟩,
    rfl, rfl, rfl, rfl, rfl, hr, es, rfl, rfl, rfl, rfl, rfl⟩

theorem new_made (code limit burst period trusted) (list : Slice Buf) (s)
    (e : sylvanite_core.scheme.shape code = .ok (some s))
    (a : limit.val ≤ 1024) (b : burst.val ≤ limit.val) (p : 0 < period.val) (l : list.val ≠ []) :
    ∃ h, holder.new I code limit burst period trusted list = .ok (some h) := by
  have := List.length_pos_iff.2 l
  unfold holder.new MAX_LIMIT
  simp only [e, bind_tc_ok]
  rw [if_neg (by scalar_tac), if_neg (by scalar_tac), if_neg (by scalar_tac), if_neg (by scalar_tac)]
  exact (head_ok list l _).elim fun _ q => ⟨_, q.2⟩

theorem ops (I : sylvanite_core.scheme.Scheme S K St Sk E) (J : sylvanite_core.error.Rand R) : Ops I J :=
  ⟨fun _ _ _ _ _ _ _ => new_ok, new_made, fun _ record c rng => begin_spec record c rng, fun _ => busy,
    fun _ saved => resume_spec saved⟩

end Sylvanite.Impl.Hold
