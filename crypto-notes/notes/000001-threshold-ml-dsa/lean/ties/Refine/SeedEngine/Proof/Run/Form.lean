import Refine.SeedEngine.Proof.Run.Base
/-! # A run: sums of bits, the test of what the caller owes, and the steps of the link -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Proof
variable {r : run.Run} {x : Party}

/-- One turn of form. -/
def formStep (P : Plan) (me : ℕ) (a : Mem × List ℕ) (w : ℕ) : Mem × List ℕ :=
  if Formable P a.1 w me then (formed P a.1 w me, a.2) else (a.1, a.2 ++ [w])
theorem formStep_mem {P me} (l : List ℕ) (a : Mem × List ℕ) {w} (h : w ∈ (l.foldl (formStep P me) a).2) : w ∈ a.2 ∨ w ∈ l := by
  induction l generalizing a with
  | nil => exact .inl h
  | cons u l ih =>
    rcases ih _ h with c | c
    · unfold formStep at c; split at c <;> simp_all; tauto
    · simp [c]

theorem form_loop_spec (W : Words64) {P : Plan} (h : Framed P) {s m e} (S : Stands P s m) (me : Usize) (hm : me.val < P.terms.n.val)
    (he : IsSmall e (deg P)) (all : alloc.vec.Vec Usize) (ha : ∀ w ∈ nats all.val, w < P.nodes.val.length ∧ Local (node P w).op) :
    run.Run.form_loop ⟨0#usize, all.len⟩ P me e s all (.new Usize) ⦃ s' left =>
      Stands P s' ((nats all.val).foldl (formStep P me.val) (m, [])).1 ∧ nats left.val = ((nats all.val).foldl (formStep P me.val) (m, [])).2 ⦄ := by
  unfold run.Run.form_loop
  refine index_loop _ (fun i (y : store.Store × alloc.vec.Vec Usize) => let a := ((nats all.val).take i).foldl (formStep P me.val) (m, [])
    Stands P y.1 a.1 ∧ nats y.2.val = a.2 ∧ y.2.val.length ≤ i) _ _ _ _ (by simp) ⟨S, rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨s, left⟩ hi e' ⟨I1, I2, I3⟩
    have hi : i.val < all.val.length := by simpa using hi
    have := all.property
    have tk : (nats all.val).take (i.val + 1) = (nats all.val).take i.val ++ [(all.val[i.val]).val] := by
      rw [List.take_add_one]; simp [nats, hi]
    dsimp only at I1 I2 I3
    simp only [run.Run.form_loop.body, e', bind_tc_ok, tk, List.foldl_append, List.foldl_cons, List.foldl_nil]
    step as ⟨w, hw⟩
    obtain ⟨h1, h2⟩ := ha w.val (hw ▸ List.mem_map_of_mem (List.getElem_mem hi))
    step with forms_holds.2 W P s _ w me e h I1 h1 h2 hm he as ⟨b, s', hb, hs'⟩
    rw [← hw]
    split <;> rename_i c
    · rw [if_pos (hb.1 c)] at hs'
      exact (spec_ok _).2 ⟨_, rfl, by rwa [formStep, if_pos (hb.1 c)], by rwa [formStep, if_pos (hb.1 c)], by dsimp only; omega⟩
    · rw [if_neg (hb.not.1 c)] at hs'
      step as ⟨w', hw'⟩
      step as ⟨l, hl⟩
      refine ⟨_, rfl, by rwa [formStep, if_neg (hb.not.1 c)], ?_, by simp [hl, I3]⟩
      rw [formStep, if_neg (hb.not.1 c), hl, nats_append, I2, hw', hw]; rfl
  · rintro it it' ⟨s, left⟩ e' ⟨I1, I2, -⟩
    simp only [run.Run.form_loop.body, e', bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at I1 I2
    exact (spec_ok _).2 ⟨_, rfl, I1, I2⟩

/-- The sums of bits that wait for the last round whose reply was taken. -/
structure HoldsWaiting (r : run.Run) (x : Party) : Prop where
  all : r.waiting.val.map (nats ·.val) = x.waiting
  done : x.done < x.waiting.length
  wires : ∀ w ∈ x.waiting[x.done]!, w < x.plan.nodes.val.length ∧ Local (node x.plan w).op
theorem _root_.Refine.SeedEngine.Batch.Runs.waits (R : Runs r x) : HoldsWaiting r x :=
  have ld : x.done < x.waiting.length := by have := R.bounds.2.1; have := R.waiting.2.1; omega
  ⟨R.waiting.1, ld, R.waiting.2.2 _ (by rw [getElem!_pos x.waiting _ ld]; exact List.getElem_mem ld)⟩
theorem HoldsWaiting.at (C : Core r x) (A : HoldsWaiting r x) :
    ∃ h : r.done.val < r.waiting.val.length, nats (r.waiting.val[r.done.val]).val = x.waiting[x.done]! := by
  obtain ⟨h1, h2, -⟩ := A
  have l : r.waiting.val.length = x.waiting.length := by rw [← h1, List.length_map]
  have e := C.view.2.1
  exact ⟨by omega, by rw [← h1, ← e, getElem!_pos _ _ (by simp; omega)]; simp⟩
theorem waiting_at (R : Runs r x) : ∃ h : r.done.val < r.waiting.val.length, nats (r.waiting.val[r.done.val]).val = x.waiting[x.done]! :=
  R.waits.at R.core
theorem form_waiting {p : ℕ → Prop} (h : ∀ l ∈ x.waiting, ∀ w ∈ l, p w) (ld : x.done < x.waiting.length) : ∀ l ∈ x.form.waiting, ∀ w ∈ l, p w :=
  fun l hl w hw => (List.mem_or_eq_of_mem_set hl).elim (h l · w hw) fun d =>
    h _ (by rw [getElem!_pos x.waiting _ ld]; exact List.getElem_mem ld) w ((formStep_mem _ _ (d ▸ hw)).resolve_left (by simp))

theorem Core.form (W : Words64) (h : Framed x.plan) (C : Core r x) (hs : r.stage = x.stage) (A : HoldsWaiting r x) :
    run.Run.form r ⦃ o r' => if x.stage = .Ready then o = .Ok () ∧ r' = { r with store := r'.store, waiting := r'.waiting } ∧
      Stands x.plan r'.store x.form.mem ∧ r'.waiting.val.map (nats ·.val) = x.form.waiting else o = .Err .Order ∧ r' = r ⦄ := by
  unfold run.Run.form
  rw [stageNe_eq, bind_tc_ok, show decide (r.stage ≠ .Ready) = decide (x.stage ≠ .Ready) by rw [hs]]
  by_cases c : x.stage = .Ready
  swap
  · simp [c]
  obtain ⟨lw, ew⟩ := A.at C
  simp only [c, ne_eq, not_true, decide_false, Bool.false_eq_true, if_false, if_true]
  step as ⟨v, back, hv, hback⟩
  step with core.mem.take_spec (alloc.vec.Vec.Insts.CoreDefaultDefault Usize) v (.new Usize) rfl as ⟨p, p', hp⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  subst hv
  rw [C.fixed.1]
  step with form_loop_spec W h C.store r.me (C.fixed.2.1 ▸ C.me_lt h) C.fixed.2.2.2.2 _ (ew ▸ A.wires) as ⟨s, left, hs, hl⟩
  subst hback
  have : r.done.val < (r.waiting.set r.done (.new Usize)).val.length := by simpa using lw
  step as ⟨v', back', _, hback'⟩
  rw [ew, C.fixed.2.1] at hs hl
  refine ⟨hs, ?_⟩
  simp only [hback', alloc.vec.Vec.set_val_eq, List.set_set, List.map_set, hl, A.all, C.view.2.1]; rfl
theorem runForm_spec (W : Words64) (h : Framed x.plan) (R : Runs r x) :
    run.Run.form r ⦃ o r' => Ends (fun _ _ => True) o r' (if x.stage = .Ready then (.ok (), x.form) else (.error .Order, x)) ⦄ := by
  refine spec_mono (R.core.form W h R.view.2.1 R.waits) ?_
  rintro ⟨o, r'⟩ g
  simp only [uncurry'] at g ⊢
  split_ifs at g ⊢
  · obtain ⟨rfl, e, S, a⟩ := g
    rw [e]
    exact ⟨trivial, R.fixed, R.view, S, R.link, R.claims, R.coins, ⟨a, by simp [Party.form, R.waiting.2.1],
      form_waiting R.waiting.2.2 R.waits.done⟩, R.tables, R.panels, R.bounds, R.unused, R.seals⟩
  · obtain ⟨rfl, rfl⟩ := g
    exact ⟨rfl, R.remains⟩

theorem Core.complete (h : Framed x.plan) (R : Core r x) (A : HoldsWaiting r x) (eg : nats r.given.val = givens x.plan) (hw : x.waiting[x.done]! = []) :
    run.Run.complete r ⦃ b => (b = true ↔ x.Complete) ⦄ := by
  obtain ⟨lw, ew⟩ := A.at R
  have m32 := R.me_lt32 h
  unfold run.Run.complete run.Run.complete_loop
  step as ⟨v, hv⟩
  step as ⟨t, ht⟩
  step with R.prepares h as ⟨p, hp⟩
  have : t = true := by rw [ht, hv]; simpa [nats, hw] using ew
  refine spec_mono (all_loop _ (fun j => let w := (givens x.plan)[j]!; (node x.plan w).ready.val = x.done →
    (x.Prepares → (x.mem.points w).There) ∧ (Knows x.plan w x.me → (x.mem.values w).There)) _ _ _ (by simp) ?_ ?_) fun b hb => ?_
  · intro i it it' y _ hi e
    have hi : i.val < r.given.val.length := by simpa using hi
    have ei : (givens x.plan)[i.val]! = (r.given.val[i.val]).val := by rw [← eg, getElem!_pos _ _ (by simpa using hi)]; simp [nats]
    have li : (r.given.val[i.val]).val < x.plan.nodes.val.length := by
      have : (r.given.val[i.val]).val ∈ givens x.plan := eg ▸ List.mem_map_of_mem (List.getElem_mem hi)
      exact List.mem_range.1 (List.mem_filter.1 this).1
    simp only [run.Run.complete_loop.body, e, bind_tc_ok, R.fixed.1, ei]
    step as ⟨w, hw⟩
    step as ⟨w', hw'⟩
    rw [← hw] at li hw' ⊢
    subst hw'
    step with node_at w' li as ⟨n, hn⟩
    subst hn
    have l1 := R.store.points.1
    have l2 := R.store.values.1
    split <;> rename_i c
    · step as ⟨d, hd⟩
      step as ⟨b, hb⟩
      step as ⟨d1, hd1⟩
      step as ⟨b1, hb1⟩
      step as ⟨a, ha⟩
      step as ⟨a1, ha1⟩
      have k := bit_one ha ha1
      rw [hd, (R.store.points.2 _ (l1 ▸ li)).there] at hb
      rw [hd1, (R.store.values.2 _ (l2 ▸ li)).there] at hb1
      refine ⟨_, rfl, ?_⟩
      rw [← R.view.2.1, c, ← hp, ← hb, ← hb1, Knows, ← R.fixed.2.1]
      cases g : (node x.plan w'.val).known.val.testBit r.me.val <;> cases p <;> simp_all [nums]
    · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      simp only [nums, R.view.2.1] at c
      simp [c]
  · intro it it' y e
    simp [run.Run.complete_loop.body, e]
  · have l : r.given.val.length = (givens x.plan).length := by rw [← eg, nats_length]
    rw [hb, Party.Complete, List.forall_mem_iff_forall_getElem]
    simp only [this, true_and, alloc.vec.Vec.len_val, alloc.vec.Vec.length, l]
    exact ⟨fun g j hj => by simpa [hj] using g j (by simp) hj, fun g j _ hj => by simpa [hj] using g j hj⟩
theorem complete_spec (h : Framed x.plan) (R : Runs r x) (hw : x.waiting[x.done]! = []) :
    run.Run.complete r ⦃ b => (b = true ↔ x.Complete) ⦄ := R.core.complete h R.waits R.tables.2 hw

theorem Take.cases' {α β : Type} {rel : α → β → Prop} {o : core.result.Result α Abort} {e : Except Abort β} (h : Matches rel o e) :
    (∃ b, o = .Err b ∧ e = .error b) ∨ ∃ u v, o = .Ok u ∧ e = .ok v ∧ rel u v := by
  cases o <;> cases e <;> simp_all [Matches]

theorem linking (W : Words64) (h : RunOk x.plan) (R : Runs r x) (c : x.plan.link.isSome) : Linking x.plan r.store x.mem :=
  ⟨W, h.plain, by have := h.link; rw [if_pos c] at this; exact this.1, R.store⟩

/-- The code holds the state of the link. -/
def HoldsLink (r : run.Run) (x : Party) : Prop := Option.Rel (IsLinked x.plan) r.link x.link ∧
  ∀ y ∈ x.link, x.plan.link.isSome ∧ y.factors.length = x.plan.factors.val.length ∧ (y.coin.isSome → ∀ l ∈ x.plan.link, l.after.val + 3 ≤ x.done)
/-- The step changed the store and the link alone, as the machine does. -/
def Stepped (r : run.Run) (x : Party) (a : Move Unit) (o : core.result.Result Unit Abort) (r' : run.Run) : Prop :=
  r' = { r with store := r'.store, link := r'.link } ∧ Matches (fun _ _ => True) o a.1 ∧
    a.2 = { x with mem := a.2.mem, link := a.2.link } ∧ Stands x.plan r'.store a.2.mem ∧ HoldsLink r' a.2
theorem Core.step_link (O : Others) (W : Words64) (h : Framed x.plan) (hk : x.plan.link.isSome → LinkOk x.plan)
    (ha : ∀ l ∈ x.plan.link, l.after.val < cap) (R : Core r x) (K : HoldsLink r x) {a : Move Unit}
    (e : (if x.Prepares then x.linkStep else pure (.ok (), x)) = .ok a) :
    run.Run.step_link r ⦃ o r' => Stepped r x a o r' ⦄ := by
  have um := umax W
  have := cap_eq
  have same (e : (pure (.ok (), x) : Halts (Move Unit)) = .ok a) :
      (ok (.Ok (), r) : Result (core.result.Result Unit Abort × run.Run)) ⦃ o r' => Stepped r x a o r' ⦄ := by
    obtain rfl := halts_pure.1 e
    exact (spec_ok _).2 ⟨rfl, trivial, rfl, R.store, K⟩
  unfold run.Run.step_link
  step with R.prepares h as ⟨p, hp⟩
  split <;> rename_i c
  swap
  · exact same (by rwa [if_neg (hp.not.1 c)] at e)
  rw [if_pos (hp.1 c), Party.linkStep] at e
  obtain ⟨rel, more⟩ := id K
  obtain ⟨e1, e2, -, e3, -⟩ := R.fixed
  obtain ⟨e4, e5, -⟩ := R.view
  generalize hy : x.link = oy at rel e
  generalize hs : r.link = os at rel
  cases rel with
  | none => split <;> exact same e
  | @some st y rel =>
    obtain ⟨m1, m2, m3⟩ := more y hy
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 m1
    have L : Linking x.plan r.store x.mem := ⟨W, h, hk m1, R.store⟩
    have la := ha l hl
    have At (i : ℕ) : AtLink x.plan i x.done ↔ r.done.val = l.after.val + i := by simp [AtLink, hl, e5]
    simp only [e1, hl, At] at e ⊢
    step as ⟨i, hi⟩
    split <;> rename_i c1
    · rw [if_pos (by rw [c1, hi]), need_bind, halts_pure] at e
      step with O.sums _ _ _ st y r.me L rel (e2 ▸ e.1) as ⟨o, st', s', h1, h2, h3⟩
      obtain ⟨-, rfl⟩ := e
      subst h1
      rw [e2] at h2
      rcases Take.cases' h2 with ⟨b, rfl, g⟩ | ⟨u, m, rfl, g, S⟩ <;> rw [g]
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
        have : s' = r.store := h3 fun d => by simp [linkSums, d] at g
        subst this
        exact (spec_ok _).2 ⟨by rw [← e1], rfl, rfl, R.store, hy ▸ .some rel, more⟩
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        exact (spec_ok _).2 ⟨by rw [← e1], trivial, rfl, S, .some rel, hy ▸ more⟩
    rw [if_neg (by simpa [nums, hi] using c1)] at e
    step as ⟨i1, hi1⟩
    split <;> rename_i c2
    · rw [if_pos (by rw [c2, hi1]), need_bind, draws_bind] at e
      obtain ⟨nd, ⟨y', m'⟩, g, e⟩ := e
      obtain rfl := halts_pure.1 e
      step with O.proves _ _ _ st y y' m' r.me r.rid r.g L rel (e2 ▸ nd) (e2 ▸ e3 ▸ e4 ▸ g) as ⟨st', s', h1, h2⟩
      refine ⟨by rw [← e1], trivial, rfl, h2, .some h1, ?_⟩
      rintro _ ⟨⟩
      have : y'.factors = y.factors := by
        simp only [linkProve] at g; split at g <;> simp at g; rw [← g.1]
      exact ⟨m1, this ▸ m2, fun _ l' hl' => by obtain rfl : l = l' := by simpa [hl] using hl'
                                               rw [← e5, c2, hi1]⟩
    rw [if_neg (by simpa [nums, hi1] using c2)] at e
    step as ⟨i2, hi2⟩
    split <;> rename_i c3
    · rw [if_pos (by rw [c3, hi2]), need_bind, halts_pure] at e
      step with O.rows _ _ _ st y L rel e.1 as ⟨st', s', h1, h2⟩
      obtain ⟨-, rfl⟩ := e
      refine ⟨by rw [← e1], trivial, rfl, h2, .some h1, ?_⟩
      rintro _ ⟨⟩
      exact ⟨m1, m2, nofun⟩
    rw [if_neg (by simpa [nums, hi2] using c3)] at e
    exact same e
theorem step_link_spec (O : Others) (W : Words64) (h : RunOk x.plan) (R : Runs r x) {a : Move Unit}
    (e : (if x.Prepares then x.linkStep else pure (.ok (), x)) = .ok a) :
    run.Run.step_link r ⦃ o r' => Ends (fun _ _ => True) o r' a ⦄ := by
  refine spec_mono (R.core.step_link O W h.plain (fun c => by have := h.link; rw [if_pos c] at this; exact this.1) h.readers.2.2.1 R.link e) ?_
  rintro ⟨o, r'⟩ ⟨f, g, ez, S, K⟩
  obtain ⟨u, z⟩ := a
  obtain ⟨m, l, rfl⟩ : ∃ m l, z = { x with mem := m, link := l } := ⟨_, _, ez⟩
  have T : Runs r' { x with mem := m, link := l } := by
    rw [f]
    exact ⟨R.fixed, R.view, S, K, R.claims, R.coins, R.waiting, R.tables, R.panels, R.bounds, R.unused, R.seals⟩
  rcases Take.cases' g with ⟨b, rfl, rfl⟩ | ⟨_, _, rfl, rfl, -⟩
  exacts [⟨rfl, T.remains⟩, ⟨trivial, T⟩]

end Refine.SeedEngine.Batch.Proof
