import MoulinMajority.Sealed.Adaptive.OnBytes.Same.Statement
import MoulinMajority.Sealed.Adaptive.Same.Proof.Steps
/-! # The steps of a process -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Function Common Common.Threshold Common.Hop Moulin.Proof
open MoulinMajority.Adaptive.Sessions
variable {G : Setup} {C : Finset (Party G)} {V β β' : Type} {D : MoulinMajority.Sealed.OnBytes.Form (G.static C) V} {D' : Form G V}

abbrev AlikeSteps (f : β → β') (p : MoulinMajority.Sealed.OnBytes.Steps (G.static C) β) (p' : Steps G β') : Prop := Carries MoulinMajority.Sealed.OnBytes.Want.up downWant f p p'
abbrev upTaken (y : Option (MoulinMajority.Sealed.OnBytes.Word (G.static C) × MoulinMajority.Sealed.OnBytes.Proc (G.static C))) : Option (Word G × Proc G) := y.map fun z => (z.1.up, z.2.up)
theorem want_same (x : MoulinMajority.Sealed.OnBytes.Want (G.static C)) : AlikeSteps id (MoulinMajority.Sealed.OnBytes.want x) (downWant x <$> want x.up) := ⟨rfl⟩
theorem up_taggers (t : MoulinMajority.Task (G.static C)) (d) : taggers t.up d = MoulinMajority.Sealed.OnBytes.taggers t d := by
  simp only [taggers, up_signers, up_parties]; rfl
theorem up_partners (t : MoulinMajority.Task (G.static C)) (i) : partners t.up i = MoulinMajority.Sealed.OnBytes.partners t i := by
  simp only [partners, up_parties, up_slots, up_dealers]; rfl
theorem up_places (t : MoulinMajority.Task (G.static C)) (i) : places t.up i = MoulinMajority.Sealed.OnBytes.places t i := by
  simp only [places, up_rounders, up_candidates]; rfl
theorem up_ready (m : MoulinMajority.Sessions.Memory (G.static C)) : ready (upMemory m) = MoulinMajority.Sealed.OnBytes.ready m := by
  simp only [ready, MoulinMajority.Sealed.OnBytes.ready, upMemory]
  rcases m.phases 0 with _ | ⟨_, _, _, _, _, _ | _ | _⟩ <;> rfl
theorem up_commits (m : MoulinMajority.Sessions.Memory (G.static C)) : commits (upMemory m) = MoulinMajority.Sealed.OnBytes.commits m := by
  simp only [commits, MoulinMajority.Sealed.OnBytes.commits, upMemory, Option.isNone_map]
  rcases m.batch with _ | ⟨_, _, _, _ | ⟨⟨⟨_, _, _, _, x⟩, _⟩, _⟩, _, _⟩
  exacts [rfl, rfl, by cases x <;> rfl]
theorem up_faceAt {H H' O O' Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {h : H → H'} {e : O' → O} {q : Q → Q'} {r : ∀ x, R' (q x) → R x} {f : β → β'}
    (b : MoulinMajority.Run (G.static C) H O Q R β) : faceAt (b.up h e q r f) = (MoulinMajority.Sealed.OnBytes.faceAt b).up := by
  obtain ⟨_, _, _, _ | _, _, _⟩ := b <;> rfl
theorem up_faceOf (m : MoulinMajority.Sessions.Memory (G.static C)) (k) : faceOf (upMemory m) k = (MoulinMajority.Sealed.OnBytes.faceOf m k).up := by
  simp only [faceOf, MoulinMajority.Sealed.OnBytes.faceOf, upMemory]
  rcases m.phases k with _ | b
  · rcases m.batch with _ | b
    · rfl
    · simp only [Option.map_none, Option.map_some, apply_ite MoulinMajority.Sealed.OnBytes.Face.up]
      exact ite_congr rfl (fun _ => up_faceAt b) fun _ => rfl
  · exact up_faceAt b
theorem up_lastEntry (i) (m : MoulinMajority.Sessions.Memory (G.static C)) : lastEntry i (upMemory m) = MoulinMajority.Sealed.OnBytes.lastEntry i m := by
  simp only [lastEntry, MoulinMajority.Sealed.OnBytes.lastEntry, upMemory]
  rcases m.phases 0 with _ | ⟨_, _, _, _ | _, _, _⟩
  · rcases m.batch with _ | ⟨_, _, _, _ | _, _, _⟩ <;> rfl
  all_goals rfl
theorem up_faceDepth (f : MoulinMajority.Sealed.OnBytes.Face (G.static C)) : f.up.depth = f.depth := by
  simp only [Face.depth, MoulinMajority.Sealed.OnBytes.Face.depth, MoulinMajority.Sealed.OnBytes.Face.up, List.findIdx_map]; rfl
theorem up_pub (l : MoulinMajority.Sessions.Shares (G.static C)) : (upKept l).map (·.2.1) = (l.map (·.2.1)).map (·.up) := by simp only [upKept, List.map_map]; rfl
variable (a : MoulinMajority.Sealed.OnBytes.Proc (G.static C)) (i : Party G) (l : MoulinMajority.Sessions.Shares (G.static C))
theorem up_depth : a.up.depth = a.depth := by
  simp only [Proc.depth, MoulinMajority.Sealed.OnBytes.Proc.depth, MoulinMajority.Sealed.OnBytes.Proc.up, upMemory, Option.isSome_map, List.length_map]
theorem up_waits : a.up.waits = a.waits := by
  simp only [Proc.waits, MoulinMajority.Sealed.OnBytes.Proc.waits, MoulinMajority.Sealed.OnBytes.Proc.up, upMemory]
  rcases a.memory.phases 0 with _ | b
  · rcases a.memory.batch with _ | b
    exacts [rfl, Option.isSome_map]
  · exact Option.isSome_map
theorem coins_same (salt) : AlikeSteps id (a.coins i salt) (a.up.coins i salt) := by
  unfold MoulinMajority.Sealed.OnBytes.Proc.coins Proc.coins
  refine .ite (by rw [up_depth]; exact and_congr .rfl (up_rounders a.t ▸ .rfl)) (fun _ => ?_) fun _ => .pure rfl
  exact (want_same _).bind fun _ => Carries.map (g := fun v j => id (v j)) (.each fun _ => by exact ⟨rfl⟩) fun _ => rfl
theorem handed_same (marks) : AlikeSteps upTaken (a.handed i marks) (a.up.handed i marks) := by
  unfold MoulinMajority.Sealed.OnBytes.Proc.handed Proc.handed
  rw [up_depth, show a.up.t = a.t.up from rfl, up_taggers]
  refine (Carries.mapM (fun _ => by exact ⟨rfl⟩) _).bind fun ok => .pure ?_
  have (o : Option (Party G × Bool)) : MoulinMajority.Sealed.OnBytes.Word.up (C := C) (o.elim .nothing (.complaint ·.1)) = o.elim .nothing (.complaint ·.1) := by cases o <;> rfl
  exact congrArg (fun w => some (w, _)) (this _)
theorem halt_same : AlikeSteps upTaken (a.stop i) (a.up.stop i) := by
  unfold MoulinMajority.Sealed.OnBytes.Proc.stop Proc.stop
  rw [show a.up.t = a.t.up from rfl, show a.up.memory = upMemory a.memory from rfl, up_commits, up_partners, up_places, up_parties]
  refine .ite (or_congr (by simp [upMemory]) .rfl) (fun _ => .pure rfl) fun _ => ?_
  exact (want_same _).bind fun _ => (Carries.mapM (fun _ => by exact ⟨rfl⟩) _).bind fun _ => (want_same _).bind fun _ => .pure rfl
theorem spoil_same (k) : AlikeSteps upTaken (a.spoil k) (a.up.spoil k) := by
  refine .pure ?_
  rw [show a.up.memory.phases (k + 1) = (a.memory.phases (k + 1)).map upPhase from rfl]
  rcases a.memory.phases (k + 1) with _ | b
  · rfl
  · simp only [upTaken, Option.map_some, MoulinMajority.Sealed.OnBytes.Proc.up, upMemory, up_phases]; rfl
theorem up_spoken (y : MoulinMajority.Sessions.Out (G.static C)) : spoken (upOut y) = (MoulinMajority.Sealed.OnBytes.spoken y).up := by
  obtain ⟨_ | _ | _ | _, _⟩ := y <;> rfl
theorem up_admits (t : MoulinMajority.Task (G.static C)) : Admits i (upKept l) t.up ↔ MoulinMajority.Sealed.OnBytes.Admits i l t := by
  unfold Admits MoulinMajority.Sealed.OnBytes.Admits
  rw [up_ok, up_parties, up_kept]
  exact and_congr .rfl (and_congr (by cases t <;> rfl) .rfl)
section
variable (h : Matches D D')
include h
theorem up_said (f : MoulinMajority.Sealed.OnBytes.Face (G.static C)) (j e) : D'.wire.said f.up j e = D.wire.said f j e := by
  simp only [Wire.said, MoulinMajority.Sealed.OnBytes.Wire.said, h.wire.tagged, h.wire.untagged]
theorem up_formed (f : MoulinMajority.Sealed.OnBytes.Face (G.static C)) (x) : formed D' f.up x = ((MoulinMajority.Sealed.OnBytes.formed D f x).1.up, (MoulinMajority.Sealed.OnBytes.formed D f x).2) := by
  unfold formed MoulinMajority.Sealed.OnBytes.formed
  rw [h.wire.listed]
  obtain ⟨_, _, _, _, _ | _, _ | _⟩ := f <;> rfl
theorem needs_same (rid old f) (x : MoulinMajority.Sessions.Need (G.static C)) : AlikeSteps id (MoulinMajority.Sealed.OnBytes.needs i D rid old f x) (downNeed x <$> needs i D' rid old f.up (upNeed x)) := by
  rcases x with _ | ⟨_, _, _ | _⟩ | _ | _
  iterate 4 exact ⟨rfl⟩
  rename_i j _ _ e y
  show AlikeSteps id (MoulinMajority.Sealed.OnBytes.want (.check j old (D.wire.said f j e) y)) (id <$> want (.check j old (D'.wire.said f.up j e) y))
  rw [up_said h]; exact ⟨rfl⟩
theorem inner_same (c old new k x) : AlikeSteps upBoth (a.inner i D l c old new k x) (a.up.inner i D' (upKept l) c old new k (x.map upCommand upIn)) := by
  unfold MoulinMajority.Sealed.OnBytes.Proc.inner Proc.inner
  rw [show a.up.memory = upMemory a.memory from rfl, up_faceOf]
  refine ((step_same i l c a.memory h.level k x).via (needs_same i h a.rid old _)).bind fun y => ?_
  obtain ⟨⟨w, u⟩, m⟩ := y
  dsimp only [upBoth, upOut]
  rw [up_faceOf]
  cases w with
  | sent b =>
    refine Carries.fork (g := fun v j => id (v j)) .rfl (.each fun j => ?_) (.pure rfl) fun _ => .pure rfl
    rw [up_said h]; exact ⟨rfl⟩
  | _ => exact .pure rfl
theorem up_bytes (b : MoulinMajority.Message (G.static C)) (seeds tags) : a.up.bytes i D' b.up seeds tags = a.bytes i D b seeds tags :=
  h.wire.code a.t i a.past ({ b with seeds := fun _ => none }, fun c => (b.seeds c).map fun _ => seeds c, tags)
theorem first_same (nonces list) : AlikeSteps upTaken (a.begin i D l nonces list) (a.up.begin i D' (upKept l) nonces list.up) := by
  unfold MoulinMajority.Sealed.OnBytes.Proc.begin Proc.begin
  refine (want_same _).bind fun _ => .ite .rfl (fun _ => .pure rfl) fun _ => ?_
  dsimp only
  rw [show a.up.t = a.t.up from rfl, up_parties, up_places, up_partners]
  refine .next ⟨rfl⟩ fun rid => .next ⟨rfl⟩ fun th => ?_
  refine (inner_same { a with rid := rid, first := th, th := th } i l h 0 th th 0 (.inl (.other (.task a.t)))).bind fun y => ?_
  refine .next ⟨rfl⟩ fun _ => .next (.mapM (fun _ => ⟨rfl⟩) _) fun _ => .next (.mapM (fun _ => ⟨rfl⟩) _) fun _ => .pure ?_
  obtain ⟨⟨_ | _ | _ | _, _⟩, _⟩ := y <;> rfl
theorem reply_same (r handed tags sum list own) :
    AlikeSteps upTaken (a.reply i D l r handed tags sum list own) (a.up.reply i D' (upKept l) r.up handed tags sum list.up own) := by
  unfold MoulinMajority.Sealed.OnBytes.Proc.reply Proc.reply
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
    have := want_same (C := C) (.close .view th (MoulinMajority.Sealed.OnBytes.taggers a.t (MoulinMajority.Sealed.OnBytes.Proc.depth { a with th := th, past := r :: a.past, memory := m }))
      (decide (i ∉ a.t.signers ∧ MoulinMajority.Sealed.OnBytes.commits m)) (MoulinMajority.Sealed.OnBytes.Proc.bytes { a with th := th, past := r :: a.past, memory := m } i D b v u))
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
  unfold MoulinMajority.Sealed.OnBytes.Proc.online Proc.online
  rw [show a.up.memory.phases (k + 1) = (a.memory.phases (k + 1)).map upPhase from rfl, show a.up.t = a.t.up from rfl, up_signers]
  rcases a.memory.phases (k + 1) with _ | b
  · exact .pure rfl
  have f : faceAt (upPhase b) = (MoulinMajority.Sealed.OnBytes.faceAt b).up := up_faceAt b
  dsimp only [Option.map_some]
  rw [f, up_formed h]
  generalize MoulinMajority.Sealed.OnBytes.faceAt b = f
  rcases b with ⟨j, d, o, _ | ⟨⟨s, b⟩, log⟩, _ | w, res⟩
  iterate 3 exact .pure rfl
  refine .next ⟨rfl⟩ fun th => ?_
  refine (inner_same a i l h 0 (a.phase k).2 th (k + 1) (.inr (.reply _ _ tags))).bind fun y => .pure ?_
  rw [up_spoken]; rfl
theorem take_same (armed x) : AlikeSteps upTaken (a.take i D l armed x) (a.up.take i D' (upKept l) (armed.map upRequest) x.up) := by
  unfold MoulinMajority.Sealed.OnBytes.Proc.take Proc.take
  refine .ite .rfl (fun _ => .pure rfl) fun _ => ?_
  cases x with
  | first u v => exact .ite (up_depth a ▸ .rfl) (fun _ => first_same a i l h u v) fun _ => .pure rfl
  | reply r u v w y z => exact .ite (up_waits a ▸ .rfl) (fun _ => reply_same a i l h ..) fun _ => .pure rfl
  | handed u => exact .ite (up_waits a ▸ up_depth a ▸ .rfl) (fun _ => handed_same a i u) fun _ => .pure rfl
  | stop => exact .ite (up_waits a ▸ .rfl) (fun _ => halt_same a i) fun _ => .pure rfl
  | sign k r =>
    refine .ite (and_congr (up_ready a.memory ▸ .rfl) ?_) (fun _ => opening_same a i l h k r) fun _ => .pure rfl
    simp only [List.mem_map, request_up_inj, exists_eq_right]
  | online k u v => exact online_same a i l h ..
  | drop => exact .ite (up_waits a ▸ up_depth a ▸ .rfl) (fun _ => .pure rfl) fun _ => .pure rfl
  | spoil k => exact spoil_same a k
  | pass => exact .pure rfl
end
end MoulinMajority.Adaptive.Sealed.OnBytes
