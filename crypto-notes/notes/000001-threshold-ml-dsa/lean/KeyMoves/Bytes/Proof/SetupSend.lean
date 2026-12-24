import KeyMoves.Bytes.Proof.SetupKit

/-! # Bytes and symbols: Send -/
noncomputable section
namespace KeyMoves.Bytes.Setups
open Finset Function Common Classical
open Case hiding str bits value run Key Word Run Setup Stored Work Load Local Named own secret
variable {T : Sorts} {F : Frame T} {X : Case F} {C : Picks (On T)} {i : Bool}

theorem parts_eq {D : Design (On T)} {r : Run (On T)} {K kind I} (e : r.invite = .setup K kind I) :
    parts D r = (r.takers (D.forest K kind r.sets.1)).map fun x => (x, r.partFor D (D.forest K kind r.sets.1) x) := by simp only [parts, e]; rfl
theorem plainOf_map {l : List ℕ} {w : ℕ → Wrap (On T)} {x} (m : x ∈ l) (one : ∀ x', (w x').stream = (w x).stream → x' = x) (j) :
    plainOf (l.map w) (w x).stream j = (w x).keys[j]? := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (xs := l.map w) (p := fun z => decide (z.stream = (w x).stream)) |>.2 ⟨w x, List.mem_map_of_mem m, by simp⟩)
  obtain ⟨x', -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hz)
  rw [plainOf, hz, one x' (by simpa using List.find?_some hz)]; rfl

theorem send_ok (p n) : X.StepOk C i (.send p n) := .untested rfl fun k u u₁ s s' tr b₀ ev st b le mode => by
  intro y₀
  refine ⟨fun c σ => ∃ w ∈ c.2.logs.wraps.drop s'.logs.wraps.length, ∃ j x, σ = .cover w.stream j x ∧ w.keys[j]? = some x, .intro fun _ f => ?_⟩
  simp only [y₀, Book.act, Tr.Capped, not_false_eq_true, if_true, step, KeyMoves.step, send, KeyMoves.send, val_bind]
  refine .bind (setupRun_sim b.rel f) ?_
  rintro u₂ ⟨r, K, kind, y⟩ ⟨r', _⟩ - n₂ ⟨live, h2, ⟨I, hI, hI'⟩, rfl, hy⟩
  dsimp only at live h2 hI hI' hy ⊢
  have fine := b.trace.fine (.head live.run')
  have fl := live.rel.fields f
  have h2' : r'.step = 2 := fl.step.trans h2
  have hy' : X.G.D.forest (X.G.com K) kind r'.sets.1 = y := by rw [hy, fl.sets, Scene.com_forest]
  have sets := fine.sets h2'.ge hI'
  let part := r'.partFor X.G.D y
  let ns (x : ℕ) := (part x).keys.zipIdx.map fun z => X.sent u₁.book (part x).stream z.1 z.2
  have one (x x') (e : (part x').stream = (part x).stream) : x' = x := by
    simp only [part, Run.partFor, Run.stream, Scene.D_H, Key.prf.injEq, X.G.H_inj.eq_iff, Word.send.injEq] at e; exact e.2.2.2
  have plain {x} (m : x ∈ r'.takers y) (j) : u₁.mode.plain (part x).stream j = (part x).keys[j]? := by
    rw [mode, ← plainOf_map m (one x)]
    simp only [modeOf, live.run, Option.elim_some, live.rel.all _ le_rfl f]
    rw [parts_eq (r := { r' with node := fun _ => .own 0 }) hI', List.map_map]
    subst hy'
    exact congrArg (plainOf · _ j) (List.map_congr_left fun z _ => Run.partFor_congr (r := r') (r' := { r' with node := fun _ => .own 0 }) rfl rfl rfl rfl rfl _ _)
  have ends {x} (m : x ∈ r'.takers y) : (part x).keys ≠ [] ∧ x ∈ r'.sets.1.erase r'.me.index := by
    have := (List.mem_filter.1 m).2
    simp only [decide_eq_true_eq] at this
    have e := part_ends sets (hy' ▸ this)
    exact ⟨by simpa [part, Run.partFor] using this, mem_erase.2 ⟨e.1.symm, e.2.2⟩⟩
  have raw {x j} (h : u₁.book.Has (.pad (part x).stream j)) : s'.Knows X.G.D (part x).stream :=
    (b.sound _ h).resolve_right (stream_busy b.trace live.run' hI' h2'.ge (by have := fine_host fine; rw [hI'] at this; simp [Invite.side] at this; simp [this]))
  simp only [val_pure, ← fl.me, ← fl.sets]
  refine .sure ?_
  generalize hS : (fun σ => X.Calm s' tr σ ∨ _) = S
  have easy : Easy S := hS ▸ inferInstance
  have Spad (x j) : ¬ S (.pad x j) := by subst hS; rintro (h | ⟨_, _, _, _, h, _⟩); exacts [h.2.1 trivial, nomatch h]
  have Scov {x j z} : S (.cover x j z) ↔ ∃ a ∈ r'.takers y, x = (part a).stream ∧ (part a).keys[j]? = some z := by
    subst hS
    simp only [State.tag_wraps, State.wrap_wraps, State.putRun_logs, List.drop_left, List.mem_map]
    exact ⟨by rintro (h | ⟨_, ⟨a, m, rfl⟩, _, _, ⟨⟩, h⟩); exacts [(h.2.1 trivial).elim, ⟨a, m, rfl, h⟩], fun ⟨a, m, e, h⟩ => .inr ⟨_, ⟨a, m, rfl⟩, _, _, by rw [e]; rfl, h⟩⟩
  have late {v} (g : X.Grows S u₂ v) {x j} (h : v.book.Has (.pad x j)) : u₁.book.Has (.pad x j) :=
    (n₂.new _ ((g.new _ h).resolve_right (Spad _ _))).resolve_right fun c => c.2.1 trivial
  refine .given (Gives.mapM (j := fun x => (x, (ns x).map Key.own)) (Q := fun x b' => (∀ z ∈ (part x).keys.zipIdx, u₁.book.Has (.pad (part x).stream z.2) ∨
      b'.Has (.cover (part x).stream z.2 z.1)) ∧ ∀ z ∈ (part x).keys, X.Key b' (.own (X.bits z)) z)
    (fun _ _ _ l q => ⟨fun z m => (q.1 z m).imp_right (·.up l), fun z m => (q.2 z m).up l⟩) fun v nv x hx => ?_) fun u₃ n₃ q₃ => ?_
  · have lv := n₂.le.trans nv.le
    refine (stream_gives (live.rel.up lv) fine h2.ge b.zero).bind fun v₁ m₁ a₁ => ?_
    refine (Gives.mapM (fun _ => .stays) fun v' nv' W _ => nodeKey_gives (came' := fun _ => .own 0) (live.rel.up ((lv.trans m₁.le).trans nv'.le)) fine h2.ge b.zero
      (fun _ => ⟨rfl, stays_zero b.zero.1⟩) _ W).bind fun v₂ m₂ a₂ => ?_
    have keys : ∀ z ∈ (part x).keys, X.Key v₂.book (.own (X.bits z)) z := by simpa [part, Run.partFor] using a₂
    have g₂ := (nv.trans m₁).trans m₂
    have := cover_send (b₀ := u₁.book) (k' := (part x).stream) (l := (part x).keys) ((key_of a₁ m₁.wf.fit).up m₂.le) (fun j => ⟨late g₂.toGrows, fun h => h.up (n₂.le.trans g₂.le)⟩) (Spad _)
      fun z hz => ?_
    · rw [show (part x).keys.map _ = _ from List.map_map] at this
      exact this.bind fun v₃ m₃ a₃ => (Gives.pure ⟨a₃, fun z m => (keys z m).up m₃.le⟩).eq (by simp [ns])
    have at_ := List.mem_zipIdx_iff_getElem?.1 hz
    have mem := List.fst_mem_of_mem_zipIdx hz
    refine ⟨by rw [g₂.mode, n₂.mode, plain hx, at_], keys _ mem, ?_, Scov.2 ⟨x, hx, rfl, at_⟩, fun x' h => ?_⟩
    · obtain ⟨W, -, e⟩ := List.mem_map.1 mem; exact e ▸ sent_bits
    · rcases h.elim (g₂.new _) .inr with h | h
      · obtain ⟨w, a, c, -⟩ := b.sound _ ((n₂.new _ h).resolve_right fun c => c.2.1 trivial)
        exact (stream_fresh b.trace live.run' hI' h2' w a c).elim
      · obtain ⟨a, -, c, d⟩ := Scov.1 h
        cases one _ _ c; exact Option.some.inj (d.symm.trans at_)
  have takes {l} := takes_iff (l := l) fine h2'.ge hI'
  let said (x : ℕ) : Role × Entry (On T) := (⟨false, x⟩, .part (Tr.worded (X.G.host (X.G.com K) x).isSome (part x) (ns x)))
  have l₃ := n₂.le.trans n₃.le
  refine .given (tags_gives (x' := (r'.takers y).map said) (live.rel.up l₃) fine h2.ge ?_) fun v nv qv => .intro fun w g => .pure ?_
  · rw [List.map_map, Entries, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine (List.forall₂_same (l := r'.takers y)).2 fun x hx => ⟨rfl, fun b' l g => ?_⟩
    simp only [Function.comp, said, Book.entry, Book.wrapTo, Tr.worded, id, takes]
    split
    · rename_i h
      have none (j) : ¬ u₁.book.Has (.pad (part x).stream j) := fun c => stream_hidden b.trace live.run' hI' h2'.ge (ends hx).2 h (raw c)
      simp only [ns, Case.sent, if_neg (none _), List.map_map]
      exact congrArg _ (stays_wrap (ends hx).1 (fun z m => ((q₃ x hx).1 z m).resolve_left (none _)) b' l g)
    · rfl
  have gv := (n₃.trans nv).toGrows
  have lv := l₃.trans nv.le
  have rel := (b.rel.up g lv).putRun (n := n) (.some (run_setStep (m := 3) (g := r.node) (g' := r'.node) (live.rel.up lv) h2.ge (by omega) (by omega)))
  rw [← fl.me] at rel
  refine ⟨rfl, rel.logs _,
    fun z m => lv.2 ((b.sealed z).2 m), ?_, .inl (by rintro _ ⟨_, _, _, _, ⟨⟩, _⟩), by simp, by simp [Case.signs, nv.signed, n₃.signed, n₂.signed],
    (r'.takers y).flatMap ns ++ (r'.tags 2 ((r'.takers y).map said)).map fun z => X.str (.mac z.1 (X.G.H z.2)), ?_, fun e he => ?_⟩
  · rintro _ ⟨w, m, j, x, rfl, h⟩; exact ⟨w, List.mem_of_mem_drop m, rfl, h⟩
  · simp [Tr.join, Case.signs, List.flatMap_map, Function.comp_def, bits, Run.takers]
  simp only [Tr.form, veil_runs, live.run', Option.map_some, Option.elim_some, parts_veil, parts_eq hI', hy']
  refine (Says.mapM (j := fun z => (z, ns z.1)) (Q := fun (z : ℕ × Wrap (On T)) b' => ∀ a ∈ z.2.keys.zipIdx, v.book.Has (.cover z.2.stream a.2 a.1) → b'.Has (.cover z.2.stream a.2 a.1))
    (fun _ _ _ l q a m h => (q a m h).up l) fun e' le' z hz => ?_).bind fun l e₁ _ q => ?_
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    refine (Says.bytes g lv (List.mem_append_right _ (List.mem_map_of_mem hx)) (fun j h => (he _ h trivial).up le') (fun j => late gv) fun a m => ?_).map
      fun _ _ _ q => ⟨by rw [q.1], q.2⟩
    split
    · exact ⟨raw ‹_›, _, ((q₃ x hx).2 _ (List.fst_mem_of_mem_zipIdx m)).up nv.le⟩
    · exact (((q₃ x hx).1 a m).resolve_left ‹_›).up nv.le
  rw [q.1, List.map_map, List.map_map, show r'.veil.invite = _ from hI']
  refine (Says.macs g fun z hz => ?_).bind fun a e₂ l₂ qa => .pure fun e₃ l₃ => ⟨by rw [qa]; simp [List.flatMap_map, Function.comp_def]; rfl, ?_⟩
  · obtain ⟨z, hz', rfl⟩ := List.mem_map.1 hz
    replace hz : z ∈ r'.tags 2 ((r'.takers y).map said) := hz'
    refine ⟨qv z hz, .inr ?_⟩
    obtain ⟨l, x, a, c, m, ha, hc, rfl⟩ := mem_tags.1 hz
    obtain ⟨j, hj, ⟨⟩⟩ := List.mem_map.1 m
    by_cases h : (X.G.host (X.G.com K) j).isSome
    · exact .inl (List.mem_append_right _ (List.mem_map.2 ⟨_, mem_tags.2 ⟨_, _, a, c, List.mem_map.2 ⟨j, hj, rfl⟩, ha, hc, rfl⟩, by simp [Tr.worded, h]; rfl⟩))
    · exact .inr ⟨_, rfl, .inl ⟨_, _, _, _, _, rfl, mt takes.1 h⟩⟩
  · rintro _ ⟨w, m, j, x, rfl, h⟩ has -
    simp only [State.tag_wraps, State.wrap_wraps, State.putRun_logs, List.drop_left, List.mem_map] at m
    obtain ⟨a, m, rfl⟩ := m
    exact ((q.2 _ (List.mem_map_of_mem m) (x, j) (List.mem_zipIdx_iff_getElem?.2 h) has).up l₂).up l₃

end KeyMoves.Bytes.Setups
