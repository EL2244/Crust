import Common.Threshold.Proof.VotesMeet
/-! # The list of votes on the printed network: it signs, and the controls lose -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Finset Function Common

variable {Q : Type} {R : Q → Type} {N : ℕ} {Γ : SigScheme Q R} {g : (x : Q) → R x} {code : Ballot N → Bytes} {π : Policy N Γ}
  {pub : Fin N → Γ.PK} {sk : Fin N → Γ.SK} {l : List (Event (votes code π))} {C : Finset (Fin N)}
  {r : Request (VoteTypes N Γ)}

/-- The log while the network works: the coordinator has started and had no tick, the signers in D have approved, each
message has arrived, and the network has cast a valid vote for each party in E. -/
structure Going (g : (x : Q) → R x) (pub : Fin N → Γ.PK) (r : Request (VoteTypes N Γ)) (D E : Finset (Fin N))
    (l : List (Event (votes code π))) : Prop where
  started : (Log.mk pub l).Started r.aux.1 r.aux.2 (.coordinate r)
  quiet : (voteWire code π).ticks ⟨pub, l⟩ r.aux.1 r.aux.2 = 0
  approved : ∀ j ∈ D, (Log.mk pub l).Approved j r
  only : ∀ j run t, (Log.mk pub l).Started j run t → t = .coordinate r ∧ run = r.aux.2 ∨ t = .sign r ∧ j ∈ D
  arrived : ∀ j k y, y ∈ (voteWire code π).sent ⟨pub, l⟩ j k → y ∈ (Log.mk pub l).got j k
  voters : ∀ v, some v ∈ (Log.mk pub l).got r.aux.1 r.aux.2 → v.1 ∈ D ∪ E
  cast : ∀ j ∈ E, ∃ s, Valid g code pub (j, ballotOf r, s) ∧ some (j, ballotOf r, s) ∈ (Log.mk pub l).got r.aux.1 r.aux.2

/-- A step that may run does run. -/
theorem runs (hD : ∀ pk m s, NoDraw (Γ.verify pk m s)) {c : Config (votes code π)}
    (I : VoteInv g code π pub sk C c) {i : Fin N} {run : ℕ} {x : Input N Γ} (hm : May code π pub c.log.events i run x)
    {y : (Move.step (S := votes code π) i run x).Reply × Config (votes code π)}
    (hy : y ∈ (fixed g ((voteModel code π).answer (.step i run x) c)).support) :
    VoteInv g code π pub sk C y.2 ∧ ∃ o n, y.1 = some (o, n) ∧ y.2.log.events = .step i run x o n :: c.log.events ∧
      Says g code π (deskOf g code π pub sk i c.log.events) i run x o n := by
  obtain ⟨I', h⟩ := answer_step hD I i run x y hy
  obtain ⟨o, n, a, b⟩ := h.resolve_left fun h => h.1 hm
  refine ⟨I', o, n, a, b, ?_⟩
  have := I'.tr; rw [b] at this
  cases this with | step _ _ s => exact s

theorem carry_go (hD : ∀ pk m s, NoDraw (Γ.verify pk m s)) (hd : Drivable C r)
    {c : Config (votes code π)} (I : VoteInv g code π pub sk C c) {D E : Finset (Fin N)} (G : Going g pub r D E c.log.events)
    {j : Fin N} (hj : j ∈ r.signers \ C) (hjD : j ∉ D) {y : Unit × Config (votes code π)}
    (hy : y ∈ (fixed g ((carry code π r j).serve (voteModel code π).answer c)).support) :
    VoteInv g code π pub sk C y.2 ∧ Going g pub r (insert j D) E y.2.log.events ∧
      ∀ s, Valid g code pub (j, ballotOf r, s) →
        Event.step j (r.aux.2 + 1) (.inl (.sign r)) (some (r.aux, j, ballotOf r, s)) [.release ()] ∈ y.2.log.events →
        Going g pub r (insert j D) (insert j E) y.2.log.events := by
  rw [mem_sdiff] at hj
  rw [carry, Pg.serve_bind, Pg.serve_call, mem_support_fixed_bind] at hy
  obtain ⟨y₁, h₁, hy⟩ := hy
  have fresh : ∀ t, ¬ (Log.mk pub c.log.events).Started j (r.aux.2 + 1) t := fun t ht => by
    rcases G.only _ _ _ ht with ⟨-, e⟩ | ⟨-, e⟩
    · omega
    · exact hjD e
  have m₁ : May code π pub c.log.events j (r.aux.2 + 1) (.inl (.sign r)) :=
    ⟨fun h => hj.2 ((I.bad j).1 h), ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩, fun _ t ht => fresh t ht⟩
  obtain ⟨I₁, o, n, e₁, l₁, s₁⟩ := runs hD I m₁ h₁
  simp only [Says, if_pos (And.intro hj.1 hd.1)] at s₁
  obtain ⟨s, rfl, rfl, -⟩ := s₁
  -- The sign event is new: no earlier event of this run names a vote.
  have old : ∀ s', Event.step j (r.aux.2 + 1) (.inl (.sign r)) (some (r.aux, j, ballotOf r, s')) [.release ()] ∉ c.log.events :=
    fun s' he => fresh _ ⟨_, _, he⟩
  -- What the approval leaves, with or without a vote on its way.
  have approved : ∀ i ∈ insert j D, (Log.mk pub (.step j (r.aux.2 + 1) (.inl (.sign r))
      (s.map fun s => (r.aux, j, ballotOf r, s)) [.release ()] :: c.log.events)).Approved i r := by
    intro i hi
    rcases mem_insert.1 hi with rfl | hi
    · exact ⟨i, rfl, _, (started_step _ _ _ _ _ _ _ _ _ _).2 (.inl ⟨rfl, rfl, rfl⟩)⟩
    · obtain ⟨a, b, k, h⟩ := G.approved i hi
      exact ⟨a, b, k, (started_step _ _ _ _ _ _ _ _ _ _).2 (.inr h)⟩
  have only : ∀ i run t, (Log.mk pub (.step j (r.aux.2 + 1) (.inl (.sign r))
      (s.map fun s => (r.aux, j, ballotOf r, s)) [.release ()] :: c.log.events)).Started i run t →
      t = .coordinate r ∧ run = r.aux.2 ∨ t = .sign r ∧ i ∈ insert j D := by
    intro i run t ht
    rw [started_step] at ht
    rcases ht with ⟨rfl, -, e⟩ | ht
    · cases e; exact .inr ⟨rfl, mem_insert_self _ _⟩
    · exact (G.only _ _ _ ht).imp_right fun h => ⟨h.1, mem_insert_of_mem h.2⟩
  rw [e₁] at hy
  cases s with
  | none =>
    simp only [Option.map_none, Option.bind] at hy
    rw [Pg.serve_pure, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    have G' : Going g pub r (insert j D) E y₁.2.log.events := by
      rw [l₁]
      refine ⟨?_, ?_, approved, only, fun i k y hy => ?_, fun v hv => ?_, fun i hi => ?_⟩
      · rw [started_step]; exact .inr G.started
      · rw [ticks_step, G.quiet]; simp
      · rw [sent_step] at hy
        rw [got_inl]
        simp only [voteWire, Option.map_none, Option.toList_none, List.filter_nil, List.map_nil, List.nil_append] at hy
        exact G.arrived _ _ _ hy
      · rw [got_inl] at hv
        exact union_subset_union_left (subset_insert _ _) (G.voters v hv)
      · obtain ⟨s', a, b⟩ := G.cast i hi; exact ⟨s', a, by rw [got_inl]; exact b⟩
    refine ⟨I₁, G', fun s' _ he => ?_⟩
    rw [l₁] at he
    rcases List.mem_cons.1 he with e | he
    · cases e
    · exact absurd he (old s')
  | some s =>
    simp only [Option.map_some, Option.bind] at hy
    rw [Pg.serve_map, Pg.serve_call, Pg.map_eq, mem_support_fixed_bind] at hy
    obtain ⟨y₂, h₂, hy⟩ := hy
    simp only [fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    have m₂ : May code π pub y₁.2.log.events r.aux.1 r.aux.2 (.inr (some (j, ballotOf r, s))) := by
      refine ⟨fun h => hd.2.2.1 ((I₁.bad _).1 h), ⟨fun _ e => (by cases e), fun y e => ?_⟩, by simp⟩
      cases e
      refine ⟨⟨_, by rw [l₁, started_step]; exact .inr G.started⟩, ?_⟩
      rw [if_neg (by simp [voteWire]), l₁]
      exact .inl ⟨r.aux.2, by rw [sent_step]; exact List.mem_append_left _ (by simp [voteWire])⟩
    obtain ⟨I₂, o', n', -, l₂, s₂⟩ := runs hD I₁ m₂ h₂
    obtain ⟨rfl, -⟩ := s₂
    have G' : Going g pub r (insert j D) E y₂.2.log.events := by
      rw [l₂, l₁]
      refine ⟨?_, ?_, fun i hi => approved_tick.2 (approved i hi), fun i run t ht => only _ _ _ (started_tick.1 ht),
        fun i k y hy => ?_, fun v hv => ?_, fun i hi => ?_⟩
      · rw [started_step, started_step]; exact .inr (.inr G.started)
      · rw [ticks_step, ticks_step, G.quiet]; simp
      · rw [sent_step, sent_step] at hy
        rw [got_inr, got_inl]
        simp only [voteWire, Option.map_none, Option.toList_none, List.filter_nil, List.map_nil, List.nil_append,
          List.mem_append] at hy
        rcases hy with hy | hy
        · refine List.mem_append_left _ ?_
          simp only [Option.map_some, Option.toList_some, List.mem_map, List.mem_filter, List.mem_singleton] at hy
          obtain ⟨m, ⟨rfl, hm⟩, rfl⟩ := hy
          obtain ⟨rfl, rfl, -⟩ := @of_decide_eq_true _ (_) hm
          simp
        · exact List.mem_append_right _ (G.arrived _ _ _ hy)
      · rw [got_inr, got_inl] at hv
        rcases List.mem_append.1 hv with h | h
        · simp at h; rw [h]; simp
        · exact union_subset_union_left (subset_insert _ _) (G.voters v h)
      · obtain ⟨s', a, b⟩ := G.cast i hi; exact ⟨s', a, by rw [got_inr, got_inl]; exact List.mem_append_right _ b⟩
    refine ⟨I₂, G', fun s' hv he => ?_⟩
    rw [l₂, l₁] at he
    obtain rfl : s' = s := by
      rcases List.mem_cons.1 he with e | he
      · simp at e
      rcases List.mem_cons.1 he with e | he
      · cases e; rfl
      · exact absurd he (old s')
    refine ⟨G'.started, G'.quiet, G'.approved, G'.only, G'.arrived, fun v h => ?_, fun i hi => ?_⟩
    · exact union_subset_union_right (subset_insert _ _) (G'.voters v h)
    · rcases mem_insert.1 hi with rfl | hi
      · refine ⟨s', hv, ?_⟩
        rw [l₂, l₁, got_inr, got_inl]
        simp
      · exact G'.cast i hi

theorem carryAll_go (hD : ∀ pk m s, NoDraw (Γ.verify pk m s)) (hd : Drivable C r)
    (L : List (Fin N)) (hL : L.Nodup) (hs : ∀ j ∈ L, j ∈ r.signers \ C) {c : Config (votes code π)}
    (I : VoteInv g code π pub sk C c) {D E : Finset (Fin N)} (G : Going g pub r D E c.log.events) (hD' : ∀ j ∈ L, j ∉ D)
    {y : Unit × Config (votes code π)}
    (hy : y ∈ (fixed g ((carryAll code π r L).serve (voteModel code π).answer c)).support) :
    VoteInv g code π pub sk C y.2 ∧ Going g pub r (D ∪ L.toFinset) E y.2.log.events := by
  induction L generalizing c D with
  | nil =>
    simp only [carryAll, Pg.serve_pure, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy; exact ⟨I, by simpa using G⟩
  | cons j L ih =>
    rw [carryAll, Pg.serve_bind, mem_support_fixed_bind] at hy
    obtain ⟨y₁, h₁, hy⟩ := hy
    obtain ⟨I₁, G₁, -⟩ := carry_go hD hd I G (hs j List.mem_cons_self) (hD' j List.mem_cons_self) h₁
    rw [List.nodup_cons] at hL
    have := ih hL.2 (fun i hi => hs i (List.mem_cons_of_mem _ hi)) I₁ G₁ (fun i hi h => by
      rcases mem_insert.1 h with rfl | h
      · exact hL.1 hi
      · exact hD' i (List.mem_cons_of_mem _ hi) h) hy
    refine ⟨this.1, ?_⟩
    have e : D ∪ (j :: L).toFinset = insert j D ∪ L.toFinset := by ext; simp
    rw [e]; exact this.2

/-- A program on the oracles, run by the network, leaves the game as it is. -/
theorem serve_oracles {α : Type} (p : Prog Q R α) (c : Config (votes code π)) :
    (p.via fun o => call (R := Move.Reply) (Move.oracle (S := votes code π) o)).serve (voteModel code π).answer c =
      (·, c) <$> p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)

/-- The network delivers a valid vote that it cast for the corrupt signer `j`: the vote arrives, and nothing else changes. -/
theorem cast_rest (hD : ∀ pk m s, NoDraw (Γ.verify pk m s)) (hd : Drivable C r)
    {c : Config (votes code π)} (I : VoteInv g code π pub sk C c) {D E : Finset (Fin N)} (G : Going g pub r D E c.log.events)
    {j : Fin N} (hj : j ∈ C) {s : Γ.Sig} (hv : Valid g code pub (j, ballotOf r, s)) {y : Unit × Config (votes code π)}
    (hy : y ∈ (fixed g (((fun _ => ()) <$> call (R := Move.Reply) (Move.step (S := votes code π) r.aux.1 r.aux.2
      (.inr (some (j, ballotOf r, s))))).serve (voteModel code π).answer c)).support) :
    VoteInv g code π pub sk C y.2 ∧ Going g pub r D (insert j E) y.2.log.events := by
  rw [Pg.serve_map, Pg.serve_call, Pg.map_eq, mem_support_fixed_bind] at hy
  obtain ⟨y₂, h₂, hy⟩ := hy
  simp only [fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
  subst hy
  have m₂ : May code π pub c.log.events r.aux.1 r.aux.2 (.inr (some (j, ballotOf r, s))) := by
    refine ⟨fun h => hd.2.2.1 ((I.bad _).1 h), ⟨fun _ e => (by cases e), fun y e => ?_⟩, by simp⟩
    cases e
    refine ⟨⟨_, G.started⟩, ?_⟩
    rw [if_neg (by simp [voteWire])]
    refine .inr fun x hx cl => ?_
    obtain rfl : j = x := by simpa [voteWire] using hx
    exact cl.2 ⟨j, rfl, (I.bad j).2 hj⟩
  obtain ⟨I₂, o', n', -, l₂, s₂⟩ := runs hD I m₂ h₂
  obtain ⟨rfl, -⟩ := s₂
  refine ⟨I₂, ?_⟩
  show Going g pub r D (insert j E) y₂.2.log.events
  rw [l₂]
  refine ⟨started_tick.2 G.started, ?_, fun i hi => approved_tick.2 (G.approved i hi),
    fun i run t ht => G.only _ _ _ (started_tick.1 ht), fun i k y hy => ?_, fun v hv => ?_, fun i hi => ?_⟩
  · rw [ticks_step, G.quiet]; simp
  · rw [sent_step] at hy
    rw [got_inr]
    simp only [voteWire, Option.map_none, Option.toList_none, List.filter_nil, List.map_nil, List.nil_append] at hy
    exact List.mem_append_right _ (G.arrived _ _ _ hy)
  · rw [got_inr] at hv
    rcases List.mem_append.1 hv with h | h
    · simp at h; rw [h]; simp
    · exact union_subset_union_right (subset_insert _ _) (G.voters v h)
  · rw [got_inr]
    rcases mem_insert.1 hi with rfl | hi
    · exact ⟨s, hv, by simp⟩
    · obtain ⟨s', a, b⟩ := G.cast i hi; exact ⟨s', a, List.mem_append_right _ b⟩

variable (code π) in
/-- Both networks: the one that casts the votes of the corrupt parties in `L`. -/
def drive (C : Finset (Fin N)) (r : Request (VoteTypes N Γ)) (L : List (Fin N)) :
    Adversary (votes code π) (Session (VoteTypes N Γ) × Request (VoteTypes N Γ)) := fun x => do
  let _ ← call (R := Move.Reply) (Move.step (S := votes code π) r.aux.1 r.aux.2 (.inl (.coordinate r)))
  carryAll code π r (r.signers \ C).toList
  castAll code π r x.2 L
  let _ ← call (R := Move.Reply) (Move.step (S := votes code π) r.aux.1 r.aux.2 (.inr none))
  pure (⟨r.share, r.aux.1, r.aux.2⟩, r)
theorem network_eq : network code π C r = drive code π C r [] := rfl
theorem helping_eq : helping code π C r = drive code π C r (r.signers ∩ C).toList := rfl

/-- The coordinator starts on a log that holds only the corruptions. -/
theorem coord_go (hD : ∀ pk m s, NoDraw (Γ.verify pk m s)) (hd : Drivable C r) {c : Config (votes code π)}
    (I : VoteInv g code π pub sk C c) (hc : c.log.events = C.toList.map (Event.corrupt (S := votes code π)))
    {y₁ : (Move.step (S := votes code π) r.aux.1 r.aux.2 (.inl (.coordinate r))).Reply × Config (votes code π)}
    (h₁ : y₁ ∈ (fixed g ((voteModel code π).answer (.step r.aux.1 r.aux.2 (.inl (.coordinate r))) c)).support) :
    VoteInv g code π pub sk C y₁.2 ∧ Going g pub r ∅ ∅ y₁.2.log.events := by
  have ns : ∀ j run t, ¬ (Log.mk pub c.log.events).Started j run t := by intro j run t; rw [hc]; simp [Log.Started]
  have m₁ : May code π pub c.log.events r.aux.1 r.aux.2 (.inl (.coordinate r)) :=
    ⟨fun h => hd.2.2.1 ((I.bad _).1 h), ⟨fun _ e => (by cases e; rfl), fun _ e => (by cases e)⟩, fun _ t => ns _ _ t⟩
  obtain ⟨I₁, o, n, -, l₁, s₁⟩ := runs hD I m₁ h₁
  obtain ⟨rfl, -⟩ := s₁
  have ng : ∀ j k, (Log.mk pub c.log.events).got j k = [] := by intro j k; rw [hc]; simp [Log.got]
  refine ⟨I₁, ?_⟩
  rw [l₁]
  refine ⟨(started_step _ _ _ _ _ _ _ _ _ _).2 (.inl ⟨rfl, rfl, rfl⟩), ?_, by simp, fun j run t ht => ?_, fun j k y hy => ?_,
    fun v hv => ?_, by simp⟩
  · rw [ticks_step]; simp [Wire.ticks, ng]
  · rw [started_step] at ht
    rcases ht with ⟨-, rfl, e⟩ | ht
    · cases e; exact .inl ⟨rfl, rfl⟩
    · exact absurd ht (ns _ _ _)
  · rw [sent_step, hc] at hy; simp [voteWire, Wire.sent] at hy
  · rw [got_inl, ng] at hv; simp at hv

/-- The tick: it runs once every message has arrived. -/
theorem tick_go (hD : ∀ pk m s, NoDraw (Γ.verify pk m s)) (hd : Drivable C r) {c : Config (votes code π)}
    (I : VoteInv g code π pub sk C c) {D E : Finset (Fin N)} (G : Going g pub r D E c.log.events)
    {y₃ : (Move.step (S := votes code π) r.aux.1 r.aux.2 (.inr none)).Reply × Config (votes code π)}
    (h₃ : y₃ ∈ (fixed g ((voteModel code π).answer (.step r.aux.1 r.aux.2 (.inr none)) c)).support) :
    ∃ o n, VoteInv g code π pub sk C y₃.2 ∧ y₃.2.log = ⟨pub, .step r.aux.1 r.aux.2 (.inr none) o n :: c.log.events⟩ := by
  have m₃ : May code π pub c.log.events r.aux.1 r.aux.2 (.inr none) := by
    refine ⟨fun h => hd.2.2.1 ((I.bad _).1 h), ⟨fun _ e => (by cases e), fun y e => ?_⟩, by simp⟩
    cases e
    refine ⟨⟨_, G.started⟩, ?_⟩
    rw [if_pos (show none = (voteWire code π).tick from rfl)]
    exact fun j k _ _ y hy => G.arrived j k y hy
  obtain ⟨I₃, o', n', -, l₃, -⟩ := runs hD I m₃ h₃
  refine ⟨o', n', I₃, ?_⟩
  rw [← l₃, ← I₃.pub_eq]

/-- Where the network that leaves the corrupt signers silent ends: at the first tick of the coordinator, after each honest
signer approved. -/
theorem network_run (hD : ∀ pk m s, NoDraw (Γ.verify pk m s)) (hd : Drivable C r)
    {y : (Session (VoteTypes N Γ) × Request (VoteTypes N Γ)) × Config (votes code π)}
    (hy : y ∈ (fixed g ((voteModel code π).play C (network code π C r))).support) :
    y.1 = (⟨r.share, r.aux.1, r.aux.2⟩, r) ∧ ∃ pub sk o n u, VoteInv g code π pub sk C y.2 ∧
      y.2.log = ⟨pub, .step r.aux.1 r.aux.2 (.inr none) o n :: u⟩ ∧ Going g pub r (r.signers \ C) ∅ u := by
  obtain ⟨pub, sk, c, st, hk, I, hc, hst, h⟩ := play_start C _ y hy
  rw [network_eq, drive, Pg.serve_bind, Pg.serve_call, mem_support_fixed_bind] at h
  obtain ⟨y₁, h₁, h⟩ := h
  obtain ⟨I₁, G₁⟩ := coord_go hD hd I hc h₁
  rw [Pg.serve_bind, mem_support_fixed_bind] at h
  obtain ⟨y₀, h₀, h⟩ := h
  obtain ⟨I₀, G₀⟩ := carryAll_go hD hd _ (nodup_toList _) (fun j hj => mem_toList.1 hj) I₁ G₁ (by simp) h₀
  rw [empty_union, toList_toFinset] at G₀
  rw [Pg.serve_bind, mem_support_fixed_bind] at h
  obtain ⟨y₂, h₂, h⟩ := h
  simp only [castAll, Pg.serve_pure, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at h₂
  subst h₂
  rw [Pg.serve_bind, Pg.serve_call, mem_support_fixed_bind] at h
  obtain ⟨y₃, h₃, h⟩ := h
  obtain ⟨o', n', I₃, l₃⟩ := tick_go hD hd I₀ G₀ h₃
  simp only [Pg.serve_pure, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at h
  subst h
  exact ⟨rfl, pub, sk, o', n', _, I₃, l₃, G₀⟩

/-- The session that the network drives is live at its tick. -/
theorem network_live (hπ : Calm π) (hd : Drivable C r) {o n}
    (t : Tr g code π pub sk (.step r.aux.1 r.aux.2 (.inr none) o n :: l)) {E} (G : Going g pub r (r.signers \ C) E l)
    (bad : ∀ i, (Log.mk (S := votes code π) pub (.step r.aux.1 r.aux.2 (.inr none) o n :: l)).Corrupt i ↔ i ∈ C) {b : Bool}
    (hb : b ∨ r.share.key.1 ≤ #(r.signers \ C)) :
    (voteModel code π).Live ⟨pub, .step r.aux.1 r.aux.2 (.inr none) o n :: l⟩ b ⟨r.share, r.aux.1, r.aux.2⟩ r := by
  obtain ⟨hr, hT, hi, hC⟩ := hd
  have cl : ∀ c, (Log.mk (S := votes code π) pub (.step r.aux.1 r.aux.2 (.inr none) o n :: l)).Clean c ↔ c ∉ C := by
    intro c; simp [Log.Clean, Log.Party, bad]
  have hon : ∀ h c, (voteModel code π).Honest ⟨pub, .step r.aux.1 r.aux.2 (.inr none) o n :: l⟩ h c ↔ c ∉ C := by
    intro h c; simp [Model.Honest, Log.Party, bad, voteModel, voteRules, Model.over, Model.static]
  have tol : ∀ B : Finset (Fin N), B = r.share.key.2 ∩ C → (voteModel code π).tolerates r.share.com B := by
    rintro B rfl
    show _ < r.share.com.T ∧ _ ≤ r.share.com.T - 1
    rw [hr.1]; exact ⟨hC, by show _ ≤ r.share.key.1 - 1; omega⟩
  refine ⟨fun h => hi ((bad _).1 h), started_tick.2 G.started, ⟨?_, ?_, fun c hc hcl => ⟨.inl hr.1, ?_, ?_, ?_⟩, ?_⟩, tol _ ?_,
    ⟨.inl hr.1, fun h hh => ?_⟩, .first⟩
  · rw [hr.1]; exact hr.2
  · rw [hr.1]; exact hT
  · rintro ⟨j, -, run, h⟩; exact no_note (by simp) (fun t r' got => hπ.2.2 t r' got _) t j run h
  · exact approved_tick.2 (G.approved c (mem_sdiff.2 ⟨hc, (cl c).1 hcl⟩))
  · intro x hx; cases hx
  · refine hb.imp_right fun h => ?_
    rw [hr.1]; refine h.trans (card_le_card fun c hc => ?_)
    rw [mem_sdiff] at hc; exact mem_filter.2 ⟨hc.1, (cl c).2 hc.2⟩
  · ext c; rw [hr.1]; simp [cl]
  · have : h = r.share := by
      induction hh with
      | first => rfl
      | next _ a _ =>
        obtain ⟨aux, c, -, i, -, run, hs⟩ := a
        rcases G.only _ _ _ (started_tick.1 hs) with ⟨e, -⟩ | ⟨e, -⟩ <;> cases e
    subst this
    refine tol _ ?_
    ext c; simp only [mem_filter, hon, not_not, mem_inter]; rw [hr.1]
theorem network_first (hπ : Calm π) {o n} (t : Tr g code π pub sk (.step r.aux.1 r.aux.2 (.inr none) o n :: l)) {D E}
    (G : Going g pub r D E l) : (Log.mk (S := votes code π) pub (.step r.aux.1 r.aux.2 (.inr none) o n :: l)).first
      (fun v => (voteWire code π).Over v 1 r.aux.1 r.aux.2) = some ⟨pub, .step r.aux.1 r.aux.2 (.inr none) o n :: l⟩ := by
  refine first_last _ _ _ _ ?_ fun u hu h => ?_
  · rw [over_iff hπ t, ticks_step]; simp
  · rw [over_iff hπ (t.tail.suffix hu)] at h
    have := ticks_suffix pub l (voteWire code π) hu r.aux.1 r.aux.2
    rw [G.quiet] at this; omega
/-- Each note of a run is a release, or comes from the policy on the run's request and the votes of an earlier moment. -/
theorem note_from (h : Tr g code π pub sk l) {i : Fin N} {run : ℕ} {y} (hy : y ∈ (Log.mk pub l).notes i run) :
    y = .release () ∨ ∃ u, u <:+ l ∧ ∃ t r, (deskOf g code π pub sk i u).request run = some r ∧
      y ∈ π t r ((deskOf g code π pub sk i u).votes run (ballotOf r)) := by
  have pol : ∀ (d' : Desk N Γ) t, y ∈ d'.notes π run t → ∃ r, d'.request run = some r ∧ y ∈ π t r (d'.votes run (ballotOf r)) := by
    intro d' t h; unfold Desk.notes at h
    split at h
    · rename_i r hr; split_ifs at h with hs
      · exact ⟨r, hr, h⟩
      · simp at h
    · simp at h
  induction h with
  | nil => simp [Log.notes] at hy
  | corrupt j _ ih =>
    rw [notes_corrupt] at hy
    exact (ih hy).imp_right fun ⟨u, a, b⟩ => ⟨u, a.trans (List.suffix_cons _ _), b⟩
  | @step j k x o n l _ _ sy ih =>
    rw [notes_step] at hy
    rcases List.mem_append.1 hy with h1 | h1
    · by_cases e : j = i ∧ k = run
      · rw [if_pos e] at h1
        obtain ⟨rfl, rfl⟩ := e
        have here : ∀ t, y ∈ ((deskOf g code π pub sk j l).next g code k x).notes π k t → ∃ u, u <:+ .step j k x o n :: l ∧
            ∃ t r, (deskOf g code π pub sk j u).request k = some r ∧
              y ∈ π t r ((deskOf g code π pub sk j u).votes k (ballotOf r)) := fun t h =>
          ⟨_, List.suffix_rfl, t, by simpa only [deskOf, if_true] using pol _ t h⟩
        rcases x with t | v
        · cases t with
          | sign r =>
            simp only [Says] at sy; split_ifs at sy
            · obtain ⟨s, -, rfl, -⟩ := sy; exact .inl (List.mem_singleton.1 h1)
            · rw [sy.2] at h1; simp at h1
          | coordinate r => exact .inr (here false (sy.2 ▸ h1))
          | _ => rw [sy.2] at h1; simp at h1
        · cases v with
          | none => exact .inr (here true (sy.2 ▸ h1))
          | some v => exact .inr (here false (sy.2 ▸ h1))
      · rw [if_neg e] at h1; simp at h1
    · exact (ih h1).imp_right fun ⟨u, a, b⟩ => ⟨u, a.trans (List.suffix_cons _ _), b⟩

theorem adv_one (hD : ∀ pk m s, NoDraw (Γ.verify pk m s)) (hd : Drivable C r) (win : Goal (votes code π) _)
    (h : ∀ pub sk o n u st sh, VoteInv g code π pub sk C ⟨⟨pub, .step r.aux.1 r.aux.2 (.inr none) o n :: u⟩, st, sh⟩ →
      Going g pub r (r.signers \ C) ∅ u →
      Sure g (win (⟨r.share, r.aux.1, r.aux.2⟩, r) ⟨⟨pub, .step r.aux.1 r.aux.2 (.inr none) o n :: u⟩, st, sh⟩)) :
    (voteModel code π).adv (.fixed g) C win (network code π C r) = 1 := by
  rw [Model.adv, Env.Pr_fixed, fixed_true_of_support]
  · simp
  intro b hb
  rw [Model.game, mem_support_fixed_bind] at hb
  obtain ⟨⟨a, ⟨lg, st, sh⟩⟩, hp, hb⟩ := hb
  obtain ⟨e, pub, sk, o, n, u, I, el, G⟩ := network_run hD hd hp
  obtain rfl : a = _ := e
  obtain rfl : lg = _ := el
  exact h pub sk o n u st sh I G b hb

theorem hanging_loses : HangingLoses := by
  intro Q R N Γ code g r hD hd M W
  have calm : Calm (hanging (N := N) (Γ := Γ)) := ⟨by simp [hanging], by simp [hanging], by simp [hanging]⟩
  have none' : ∀ {pub sk} {l : List (Event (votes code (hanging (Γ := Γ))))}, Tr g code hanging pub sk l → ∀ i run y,
      y ∈ (Log.mk pub l).notes i run → y = .release () := fun t i run y hy =>
    (note_from t hy).resolve_right fun ⟨_, _, _, _, _, h⟩ => by simp [hanging] at h
  suffices h : M.adv (.fixed g) ∅ (M.stalled W 1) (network code hanging ∅ r) = 1 ∧
      M.adv (.fixed g) ∅ (M.unexplained W 1) (network code hanging ∅ r) = 1 from
    ⟨h.1, h.2, fun ε hε => ⟨fun a => absurd (h.1 ▸ a.2.2 (network code hanging ∅ r) : (1 : ℝ) ≤ ε) (not_le.2 hε),
      fun a => absurd (h.2 ▸ a.2.2.2 (network code hanging ∅ r) : (1 : ℝ) ≤ ε) (not_le.2 hε)⟩⟩
  refine ⟨adv_one hD hd _ ?_, adv_one hD hd _ ?_⟩
  · intro pub sk o n u st sh I G b hb
    simp only [Model.stalled] at hb
    rw [network_first calm I.tr G] at hb
    simp only [] at hb
    rw [mem_support_fixed_bind] at hb
    obtain ⟨s, hs, hb⟩ := hb
    simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb
    rw [hb]
    exact ⟨network_live calm hd I.tr G I.bad (.inr (by simpa using hd.2.1)),
      signed_never g _ _ _ (fun s h => by cases none' I.tr _ _ _ h) s hs⟩
  · intro pub sk o n u st sh I G b hb
    simp only [Model.unexplained] at hb
    rw [network_first calm I.tr G] at hb
    simp only [] at hb
    rw [mem_support_fixed_bind] at hb
    obtain ⟨s, hs, hb⟩ := hb
    simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb
    rw [hb]
    exact ⟨network_live calm hd I.tr G I.bad (.inl rfl), signed_never g _ _ _ (fun s h => by cases none' I.tr _ _ _ h) s hs,
      fun c e h => by cases none' I.tr _ _ _ h⟩

theorem scapegoat_loses : ScapegoatLoses := by
  intro Q R N Γ code g C r x hD hd hT hx M W
  have calm : Calm (scapegoat (Γ := Γ) x) := by
    refine ⟨fun t r got k h => ?_, fun r got h => ?_, fun t r got k h => ?_⟩ <;> unfold scapegoat at h <;> split_ifs at h <;>
      simp_all
  suffices h : M.adv (.fixed g) C (M.unexplained W 1) (network code (scapegoat x) C r) = 1 from
    ⟨h, fun ε hε a => absurd (h ▸ a.2.2.2 (network code (scapegoat x) C r) : (1 : ℝ) ≤ ε) (not_le.2 hε)⟩
  refine adv_one hD hd _ ?_
  intro pub sk o n u st sh I G b hb
  simp only [Model.unexplained] at hb
  rw [network_first calm I.tr G] at hb
  simp only [] at hb
  rw [mem_support_fixed_bind] at hb
  obtain ⟨s, hs, hb⟩ := hb
  simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb
  rw [hb]
  refine ⟨network_live calm hd I.tr G I.bad (.inl rfl), signed_never g _ _ _ (fun s h => ?_) s hs, fun c e h => ?_⟩
  · rcases note_from I.tr h with e | ⟨v, hv, t, r', rq, hy⟩
    · cases e
    · obtain rfl : r' = r := by
        have a1 := (request_iff I.tr _ _ r').2 (started_suffix pub _ hv ((request_iff (I.tr.suffix hv) _ _ r').1 rq))
        have a2 := (request_iff I.tr _ _ r).2 (started_tick.2 G.started)
        exact Option.some.inj (a1.symm.trans a2)
      unfold scapegoat at hy
      split_ifs at hy with en
      · refine absurd (en.trans (card_le_card fun c hc => ?_)) (not_le.2 hT)
        obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hc).2
        have := (hv.sublist.filterMap _).subset (votes_valid _ _ _ _ _ hs').2
        have : some (c, ballotOf r', s') ∈ (Log.mk (S := votes code (scapegoat x)) pub
          (.step r'.aux.1 r'.aux.2 (.inr none) o n :: u)).got r'.aux.1 r'.aux.2 := this
        rw [got_inr] at this
        rcases List.mem_append.1 this with h1 | h1
        · simp at h1
        · simpa using G.voters _ h1
      · simp at hy
      · simp at hy
  · rcases note_from I.tr h with e | ⟨v, hv, t, r', rq, hy⟩
    · cases e
    · unfold scapegoat at hy
      split_ifs at hy <;> simp at hy
      rw [hy]; exact hx

/-- The premises of the control on a scapegoat contradict each other with two machines. -/
theorem scapegoat_needs_three {Γ : SigScheme Q R} (C : Finset (Fin 2)) (r : Request (VoteTypes 2 Γ)) (x : Fin 2)
    (h : Drivable C r) (h1 : #(r.signers \ C) < r.share.key.1) : x ∈ r.signers := by
  obtain ⟨⟨-, hs⟩, hT, -, hC⟩ := h
  by_contra hx
  have a : #r.signers ≤ 1 := by
    have : r.signers ⊆ univ.erase x := fun y hy => by simp; rintro rfl; exact hx hy
    simpa using card_le_card this
  have b : #(r.signers ∩ C) ≤ #(r.share.key.2 ∩ C) := card_le_card (inter_subset_inter_right hs)
  have c := card_sdiff_add_card_inter r.signers C
  omega

theorem premises_met : PremisesMet := by
  refine ⟨⟨Unit, Unit, Bytes, pure ((), ()), fun _ m => pure (some m), fun _ m s => pure (s = m)⟩,
    ⟨⟨(2, univ), ⟨2, univ, ()⟩⟩, univ, [], (0, 0)⟩, ⟨⟨(2, univ), ⟨2, univ, ()⟩⟩, {0, 1}, [], (0, 0)⟩,
    fun m => ?_, fun _ _ _ => trivial, fun m => ?_, fun m => ⟨0 :: m, fun _ => List.cons_ne_self _ _⟩,
    ⟨⟨rfl, subset_rfl⟩, ?_⟩, ⟨⟨⟨rfl, subset_rfl⟩, ?_⟩, ?_⟩, ⟨⟨rfl, subset_univ _⟩, ?_⟩, ?_, ?_⟩
  · simp [verifyOpt]
  · simp [SignsExcept, verifyOpt]
  all_goals (dsimp only; decide)
end Common.Threshold.Witness
