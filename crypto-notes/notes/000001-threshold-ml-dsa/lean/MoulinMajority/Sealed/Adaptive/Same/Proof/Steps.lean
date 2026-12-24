import MoulinMajority.Sealed.Adaptive.Same.Proof.Inner
/-! # The steps of a machine -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed
open Classical Function Common Common.Threshold Common.Hop Moulin.Proof
open MoulinMajority.Adaptive.Sessions
variable {G : Setup} {C : Finset (Party G)} {V β β' : Type} {D : MoulinMajority.Sealed.Form (G.static C) V} {D' : Form G V}

abbrev AlikeSteps (f : β → β') (p : MoulinMajority.Sealed.Steps (G.static C) β) (p' : Steps G β') : Prop := Carries MoulinMajority.Sealed.Want.up downWant f p p'
abbrev upTaken (y : Option (MoulinMajority.Sealed.Word (G.static C) × MoulinMajority.Sealed.Proc (G.static C))) : Option (Word G × Proc G) := y.map fun z => (z.1.up, z.2.up)
theorem want_same (x : MoulinMajority.Sealed.Want (G.static C)) : AlikeSteps id (MoulinMajority.Sealed.want x) (downWant x <$> want x.up) := ⟨rfl⟩
theorem up_taggers (t : MoulinMajority.Task (G.static C)) (d) : taggers t.up d = MoulinMajority.Sealed.taggers t d := by
  simp only [taggers, up_signers, up_parties]; rfl
theorem up_partners (t : MoulinMajority.Task (G.static C)) (i) : partners t.up i = MoulinMajority.Sealed.partners t i := by
  simp only [partners, up_parties, up_slots, up_dealers]; rfl
theorem up_places (t : MoulinMajority.Task (G.static C)) (i) : places t.up i = MoulinMajority.Sealed.places t i := by
  simp only [places, up_rounders, up_candidates]; rfl
theorem up_ready (m : MoulinMajority.Sessions.Memory (G.static C)) : ready (upMemory m) = MoulinMajority.Sealed.ready m := by
  simp only [ready, MoulinMajority.Sealed.ready, upMemory]
  rcases m.phases 0 with _ | ⟨_, _, _, _, _, _ | _ | _⟩ <;> rfl
theorem up_commits (m : MoulinMajority.Sessions.Memory (G.static C)) : commits (upMemory m) = MoulinMajority.Sealed.commits m := by
  simp only [commits, MoulinMajority.Sealed.commits, upMemory, Option.isNone_map]
  rcases m.batch with _ | ⟨_, _, _, _ | ⟨⟨⟨_, _, _, _, x⟩, _⟩, _⟩, _, _⟩
  exacts [rfl, rfl, by cases x <;> rfl]
variable (a : MoulinMajority.Sealed.Proc (G.static C)) (i : Party G) (l : MoulinMajority.Sessions.Shares (G.static C))
theorem up_depth : a.up.depth = a.depth := by
  simp only [Proc.depth, MoulinMajority.Sealed.Proc.depth, MoulinMajority.Sealed.Proc.up, upMemory, Option.isSome_map, List.length_map]
theorem up_waits : a.up.waits = a.waits := by
  simp only [Proc.waits, MoulinMajority.Sealed.Proc.waits, MoulinMajority.Sealed.Proc.up, upMemory]
  rcases a.memory.phases 0 with _ | b
  · rcases a.memory.batch with _ | b
    exacts [rfl, Option.isSome_map]
  · exact Option.isSome_map
theorem needs_same (rid old new) (x : MoulinMajority.Sessions.Need (G.static C)) :
    AlikeSteps id (MoulinMajority.Sealed.needs i rid old new x) (downNeed x <$> needs i rid old new (upNeed x)) := by
  rcases x with _ | ⟨_, _, _ | _⟩ | _ | _ <;> exact ⟨rfl⟩
theorem coins_same (salt) : AlikeSteps id (a.coins i salt) (a.up.coins i salt) := by
  unfold MoulinMajority.Sealed.Proc.coins Proc.coins
  refine .ite (by rw [up_depth]; exact and_congr .rfl (up_rounders a.t ▸ .rfl)) (fun _ => ?_) fun _ => .pure rfl
  exact (want_same _).bind fun _ => Carries.map (g := fun v j => id (v j)) (.each fun _ => by exact ⟨rfl⟩) fun _ => rfl
theorem handed_same (marks) : AlikeSteps upTaken (a.handed i marks) (a.up.handed i marks) := by
  unfold MoulinMajority.Sealed.Proc.handed Proc.handed
  rw [up_depth, show a.up.t = a.t.up from rfl, up_taggers]
  refine (Carries.mapM (fun _ => by exact ⟨rfl⟩) _).bind fun ok => .pure ?_
  have (o : Option (Party G × Bool)) : MoulinMajority.Sealed.Word.up (C := C) (o.elim .nothing (.complaint ·.1)) = o.elim .nothing (.complaint ·.1) := by cases o <;> rfl
  exact congrArg (fun w => some (w, _)) (this _)
theorem halt_same : AlikeSteps upTaken (a.stop i) (a.up.stop i) := by
  unfold MoulinMajority.Sealed.Proc.stop Proc.stop
  rw [show a.up.t = a.t.up from rfl, show a.up.memory = upMemory a.memory from rfl, up_commits, up_partners, up_places, up_parties]
  refine .ite (or_congr (by simp [upMemory]) .rfl) (fun _ => .pure rfl) fun _ => ?_
  exact (want_same _).bind fun _ => (Carries.mapM (fun _ => by exact ⟨rfl⟩) _).bind fun _ => (want_same _).bind fun _ => .pure rfl
theorem up_spoken (y : MoulinMajority.Sessions.Out (G.static C)) : spoken (upOut y) = (MoulinMajority.Sealed.spoken y).up := by
  obtain ⟨_ | _ | _ | _, _⟩ := y <;> rfl
theorem up_formed (s : MoulinMajority.Outgoing (G.static C) MoulinMajority.OutputShares) (x) :
    formed (s.up downShares) x = ((MoulinMajority.Sealed.formed s x).1.up, (MoulinMajority.Sealed.formed s x).2) := by
  obtain ⟨_, _, _ | _, _ | _, _⟩ := s <;> rfl
theorem request_up_inj {r r' : Request (oldTypes C V)} : upRequest r = upRequest r' ↔ r = r' := ⟨fun h => by
  obtain ⟨s, _, _, x⟩ := r; obtain ⟨s', _, _, x'⟩ := r'
  simp only [upRequest, Request.mk.injEq, holding_up_inj] at h ⊢
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  have := h.2.2.2
  cases x <;> cases x' <;> simp_all [upAux], congrArg _⟩
theorem up_admits (t : MoulinMajority.Task (G.static C)) : Admits i (upKept l) t.up ↔ MoulinMajority.Sealed.Admits i l t := by
  unfold Admits MoulinMajority.Sealed.Admits
  rw [up_ok, up_parties, up_kept]
  exact and_congr .rfl (and_congr (by cases t <;> rfl) .rfl)
theorem up_procs (d : MoulinMajority.Sealed.Desk (G.static C) V) (p o) :
    (fun n => (update d.procs p o n).map (·.up)) = update d.up.procs p (o.map (·.up)) := by
  funext n; by_cases c : n = p
  · subst c; simp
  · simp [update_of_ne c, MoulinMajority.Sealed.Desk.up]
section
variable (h : Matches D D')
include h
theorem inner_same (c old new k x) : AlikeSteps upBoth (a.inner i D l c old new k x) (a.up.inner i D' (upKept l) c old new k (x.map upCommand upIn)) :=
  (step_same i l c a.memory h.level k x).via (needs_same i a.rid old new)
theorem up_bytes (b : MoulinMajority.Message (G.static C)) (seeds tags) : a.up.bytes i D' b.up seeds tags = a.bytes i D b seeds tags :=
  h.code a.t i a.past ({ b with seeds := fun _ => none }, fun c => (b.seeds c).map fun _ => seeds c, tags)
theorem first_same (nonces list) : AlikeSteps upTaken (a.begin i D l nonces list) (a.up.begin i D' (upKept l) nonces list) := by
  unfold MoulinMajority.Sealed.Proc.begin Proc.begin
  refine (want_same _).bind fun _ => .ite .rfl (fun _ => .pure rfl) fun _ => ?_
  dsimp only
  rw [show a.up.t = a.t.up from rfl, up_parties, up_places, up_partners]
  refine .next ⟨rfl⟩ fun rid => .next ⟨rfl⟩ fun th => ?_
  refine (inner_same { a with rid := rid, first := th, th := th } i l h 0 th th 0 (.inl (.other (.task a.t)))).bind fun y => ?_
  refine .next ⟨rfl⟩ fun _ => .next (.mapM (fun _ => ⟨rfl⟩) _) fun _ => .next (.mapM (fun _ => ⟨rfl⟩) _) fun _ => .pure ?_
  obtain ⟨⟨_ | _ | _ | _, _⟩, _⟩ := y <;> rfl
theorem reply_same (r handed tags sum list) : AlikeSteps upTaken (a.reply i D l r handed tags sum list) (a.up.reply i D' (upKept l) r.up handed tags sum list) := by
  unfold MoulinMajority.Sealed.Proc.reply Proc.reply
  refine (want_same _).bind fun _ => .ite .rfl (fun _ => .pure rfl) fun _ => ?_
  rw [up_depth, show a.up.t = a.t.up from rfl, up_taggers]
  refine Carries.fork (g := id) .rfl (.pure rfl) (by cases sum; exacts [.pure rfl, ⟨rfl⟩]) fun _ => .ite .rfl (fun _ => .pure rfl) fun _ => ?_
  refine .next ⟨rfl⟩ fun th => .next (coins_same a i r.sid) fun c => ?_
  refine (inner_same a i l h c a.th th 0 (.inr (.reply r handed tags))).bind fun y => ?_
  obtain ⟨⟨w, u⟩, m⟩ := y
  have e := up_ready m
  cases w with
  | sent b =>
    have d := up_depth { a with th := th, past := r :: a.past, memory := m }
    have s := up_bytes { a with th := th, past := r :: a.past, memory := m } i h b
    refine .next ⟨rfl⟩ fun v => ?_
    have := want_same (C := C) (.close .view th (MoulinMajority.Sealed.taggers a.t (MoulinMajority.Sealed.Proc.depth { a with th := th, past := r :: a.past, memory := m }))
      (decide (i ∉ a.t.signers ∧ MoulinMajority.Sealed.commits m)) (MoulinMajority.Sealed.Proc.bytes { a with th := th, past := r :: a.past, memory := m } i D b v u))
    refine Carries.bind (g := id) (Eq.mp ?_ this) fun _ => .pure ?_
    · rw [← s, ← d, ← up_taggers, ← up_commits, ← up_signers]; rfl
    · rw [← up_commits, ← up_signers]; rfl
  | complaint j => exact .pure rfl
  | _ => exact .ite (e ▸ .rfl) (fun _ => .pure rfl) fun _ => .pure rfl
theorem opening_same (k) (r : Request (oldTypes C V)) : AlikeSteps upTaken (a.sign i D l k r) (a.up.sign i D' (upKept l) k (upRequest r)) := by
  obtain ⟨s, S, m, t | ts⟩ := r
  · exact .pure rfl
  refine (want_same _).bind fun th => (inner_same a i l h 0 th th (k + 1) (.inl (.sign ⟨s, S, m, .attempts ts⟩))).bind fun y => .pure ?_
  obtain ⟨⟨_ | _ | _ | _, _⟩, _⟩ := y <;> rfl
theorem online_same (k x tags) : AlikeSteps upTaken (a.online i D l k x tags) (a.up.online i D' (upKept l) k x tags) := by
  unfold MoulinMajority.Sealed.Proc.online Proc.online
  rw [show a.up.memory.phases (k + 1) = (a.memory.phases (k + 1)).map upPhase from rfl, show a.up.t = a.t.up from rfl, up_signers]
  rcases a.memory.phases (k + 1) with _ | ⟨j, d, o, _ | ⟨⟨s, b⟩, log⟩, _ | w, res⟩
  iterate 4 exact .pure rfl
  simp only [upPhase, MoulinMajority.Run.up, Option.map_some, List.map_cons, List.head?_cons]
  rw [up_formed]
  refine .next ⟨rfl⟩ fun th => ?_
  refine (inner_same a i l h 0 (a.phase k).2 th (k + 1) (.inr (.reply _ _ tags))).bind fun y => .pure ?_
  rw [up_spoken]; rfl
theorem take_same (armed x) : AlikeSteps upTaken (a.take i D l armed x) (a.up.take i D' (upKept l) (armed.map upRequest) x.up) := by
  unfold MoulinMajority.Sealed.Proc.take Proc.take
  refine .ite .rfl (fun _ => .pure rfl) fun _ => ?_
  cases x with
  | first u v => exact .ite (up_depth a ▸ .rfl) (fun _ => first_same a i l h u v) fun _ => .pure rfl
  | reply r u v w y => exact .ite (up_waits a ▸ .rfl) (fun _ => reply_same a i l h ..) fun _ => .pure rfl
  | handed u => exact .ite (up_waits a ▸ up_depth a ▸ .rfl) (fun _ => handed_same a i u) fun _ => .pure rfl
  | stop => exact .ite (up_waits a ▸ .rfl) (fun _ => halt_same a i) fun _ => .pure rfl
  | sign k r =>
    refine .ite (and_congr (up_ready a.memory ▸ .rfl) ?_) (fun _ => opening_same a i l h k r) fun _ => .pure rfl
    simp only [List.mem_map, request_up_inj, exists_eq_right]
  | online k u v => exact online_same a i l h ..
end
theorem desk_same (h : Matches D D') (i l) (d : MoulinMajority.Sealed.Desk (G.static C) V) (x) :
    Carries MoulinMajority.Sealed.Want.up downWant upStepped (d.step i D l x) (d.up.step i D' (upKept l) (upGiven x)) := by
  rcases x with x | ⟨p, t, s⟩ | ⟨p, p'⟩ | ⟨p, x⟩
  · cases x <;> exact .pure rfl
  · refine Carries.ite (and_congr (by simp [MoulinMajority.Sealed.Desk.up]) (up_admits i l t).symm) (fun _ => (want_same _).bind fun _ => .pure ?_) fun _ => .pure rfl
    simp only [upStepped, MoulinMajority.Sealed.Desk.up, up_procs]; rfl
  · refine .pure (Prod.ext rfl ?_)
    show MoulinMajority.Sealed.Desk.up (if _ then _ else _) = if _ then _ else _
    rw [apply_ite MoulinMajority.Sealed.Desk.up]
    refine ite_congr (by simp [MoulinMajority.Sealed.Desk.up]) (fun _ => ?_) fun _ => rfl
    simp only [MoulinMajority.Sealed.Desk.up, up_procs]
  · simp only [MoulinMajority.Sealed.Desk.step, upGiven, Sum.map_inr, MoulinMajority.Sealed.Order.up, Desk.step, show d.up.procs p = (d.procs p).map (·.up) from rfl]
    rcases d.procs p with _ | a
    · exact .pure rfl
    refine (take_same a i l h d.armed x).bind fun y => ?_
    rcases y with _ | ⟨w, b⟩
    · exact .pure rfl
    refine .pure ?_
    simp only [upStepped, upWord, MoulinMajority.Sealed.Desk.up, up_procs, up_depth, apply_ite (Option.map _)]; rfl
theorem real_same (i keys hedge) (x : MoulinMajority.Sealed.Want (G.static C)) :
    Carries upOracle downOracle id (x.real i keys hedge) (downWant x <$> x.up.real i keys hedge) := by
  cases x with
  | close l v s last m =>
    refine Carries.back (f := id) ?_ fun _ => rfl
    refine .next (.mapM (fun _ => ⟨rfl⟩) _) fun _ => .next (.mapM (fun _ => ⟨rfl⟩) _) fun _ => ?_
    exact Carries.fork (g := id) .rfl (.mapM (fun _ => ⟨rfl⟩) _) (.pure rfl) fun _ => ⟨rfl⟩
  | due v s y =>
    refine Carries.back (f := id) ?_ fun _ => rfl
    exact .next (.mapM (fun _ => ⟨rfl⟩) _) fun _ => .pure rfl
  | _ => exact ⟨rfl⟩
theorem played_same (h : Matches D D') (i keys hedge l) (d : MoulinMajority.Sealed.Desk (G.static C) V) (x) :
    Carries upOracle downOracle upStepped ((d.step i D l x).via (MoulinMajority.Sealed.Want.real i keys hedge))
      ((d.up.step i D' (upKept l) (upGiven x)).via (Want.real i keys hedge)) := (desk_same h i l d x).via (real_same i keys hedge)
/-- The step at fixed answers to the calls of processes. -/
theorem eval_step (h : Matches D D') (g : (w : Want G) → w.Ans) (i l) (d : MoulinMajority.Sealed.Desk (G.static C) V) (x) :
    eval g (d.up.step i D' (upKept l) (upGiven x)) = upStepped (eval (fun w => downWant w (g w.up)) (d.step i D l x)) := (desk_same h i l d x).eval g
/-- The step at fixed oracles. -/
theorem eval_played (h : Matches D D') (g : (z : Oracle G) → Oracle.Ans G z) (i keys hedge l) (d : MoulinMajority.Sealed.Desk (G.static C) V) (x) :
    eval g ((d.up.step i D' (upKept l) (upGiven x)).via (Want.real i keys hedge)) =
      upStepped (eval (fun z => downOracle z (g (upOracle z))) ((d.step i D l x).via (MoulinMajority.Sealed.Want.real i keys hedge))) :=
  (played_same h i keys hedge l d x).eval g
end MoulinMajority.Adaptive.Sealed
