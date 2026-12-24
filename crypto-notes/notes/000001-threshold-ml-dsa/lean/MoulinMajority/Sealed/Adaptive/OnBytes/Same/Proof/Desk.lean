import MoulinMajority.Sealed.Adaptive.OnBytes.Same.Proof.Steps
/-! # The steps of a machine -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Function Common Common.Threshold Common.Hop Moulin.Proof
open MoulinMajority.Adaptive.Sessions
variable {G : Setup} {C : Finset (Party G)} {V : Type} {D : MoulinMajority.Sealed.OnBytes.Form (G.static C) V} {D' : Form G V}

theorem up_procs (d : MoulinMajority.Sealed.OnBytes.Desk (G.static C) V) (p o) : (fun n => (update d.procs p o n).map (·.up)) = update d.up.procs p (o.map (·.up)) := by
  funext n; by_cases c : n = p
  · subst c; simp
  · simp [update_of_ne c, MoulinMajority.Sealed.OnBytes.Desk.up]
theorem up_slot (y : MoulinMajority.Sealed.OnBytes.Feed) : y.up.slot = y.slot := by cases y <;> rfl
theorem up_face (d : MoulinMajority.Sealed.OnBytes.Desk (G.static C) V) (p y) : d.up.face p y.up = (d.face p y).up := by
  simp only [Desk.face, MoulinMajority.Sealed.OnBytes.Desk.face, MoulinMajority.Sealed.OnBytes.Desk.up, up_slot]
  cases d.procs p
  exacts [rfl, up_faceOf ..]
variable (h : Matches D D') (i : Party G) (l : MoulinMajority.Sessions.Shares (G.static C))
include h
theorem up_printed (f : MoulinMajority.Sealed.OnBytes.Face (G.static C)) (w : MoulinMajority.Sealed.OnBytes.Word (G.static C)) : printed i D' f.up w.up = (MoulinMajority.Sealed.OnBytes.printed i D f w).up := by
  cases w with
  | deal b u v => exact congrArg Word.octets (congrFun (h.wire.dealt f i b) _)
  | clear b tags => exact congrArg Word.octets (congrFun (h.wire.clear f i b) _)
  | _ => rfl
theorem reads_same (a : MoulinMajority.Sealed.OnBytes.Proc (G.static C)) (y : MoulinMajority.Sealed.OnBytes.Feed) : AlikeSteps (·.up) (a.reads i D l y) (a.up.reads i D' (upKept l) y.up) := by
  have t : a.up.t = a.t.up := rfl
  have m : a.up.memory = upMemory a.memory := rfl
  cases y with
  | reply y =>
    show AlikeSteps _ (a.reads i D l (.reply y)) (a.up.reads i D' (upKept l) (.reply y))
    rw [MoulinMajority.Sealed.OnBytes.Proc.reads, Proc.reads]
    dsimp only
    rw [t, m, up_ready, up_depth, up_taggers, up_lastEntry, h.wire.nonces, h.wire.word, h.wire.own]
    simp only [h.wire.common]
    rw [show unframe = MoulinMajority.Sealed.OnBytes.unframe from rfl, show a.up.rid = a.rid from rfl]
    generalize MoulinMajority.Sealed.OnBytes.unframe _ = c
    refine .ite .rfl (fun _ => .pure rfl) fun _ => .ite .rfl (fun _ => .pure rfl) fun _ => .ite .rfl (fun _ => .pure ?_) fun _ =>
      Carries.fork (g := id) .rfl ⟨rfl⟩ (.pure rfl) fun u => .pure ?_
    · rcases D.wire.nonces a.t c.1 with _ | u <;> cases c.2 <;> rfl
    · dsimp only [id]
      cases D.wire.common a.t a.depth a.rid u c.1 <;> cases D.wire.own a.t a.depth i (MoulinMajority.Sealed.OnBytes.lastEntry i a.memory) c.2 <;> rfl
  | handed y =>
    refine .pure ?_
    simp only [MoulinMajority.Sealed.OnBytes.Feed.up, t, m, up_ready, up_depth, up_taggers, apply_ite MoulinMajority.Sealed.OnBytes.Input.up]; rfl
  | stop =>
    refine .pure ?_
    simp only [m, up_ready, up_depth, up_commits, apply_ite MoulinMajority.Sealed.OnBytes.Input.up]
    simp only [upMemory, Option.isSome_map]; rfl
  | sign k y =>
    refine .pure ?_
    rw [t, up_afterCommit, up_pub]
    rcases decodeParts y with _ | _ | ⟨rid, _ | ⟨count, _ | ⟨msg, _ | _⟩⟩⟩ <;> cases a.t.afterCommit <;> try rfl
    simp only [MoulinMajority.Task.up, apply_ite MoulinMajority.Sealed.OnBytes.Input.up]
    rw [up_holding h.level]; rfl
  | online k y =>
    refine .pure ?_
    rw [show a.up.memory.phases (k + 1) = (a.memory.phases (k + 1)).map upPhase from rfl]
    rcases a.memory.phases (k + 1) with _ | b
    · rfl
    have f : faceAt (upPhase b) = (MoulinMajority.Sealed.OnBytes.faceAt b).up := up_faceAt b
    dsimp only [Option.map_some]
    rw [f]; clear f
    generalize MoulinMajority.Sealed.OnBytes.faceAt b = f
    rcases b with ⟨j, d, o, _ | ⟨⟨s, b⟩, log⟩, _ | w, res⟩
    iterate 3 rfl
    rw [h.wire.entries, h.wire.listed, show f.up.task = f.task.up from rfl, h.wire.unlisted, up_faceDepth, t, up_signers]
    refine (apply_ite MoulinMajority.Sealed.OnBytes.Input.up ..).trans (ite_congr rfl (fun _ => rfl) fun _ => ?_)
    rw [show unframe = MoulinMajority.Sealed.OnBytes.unframe from rfl, show (s, b).2.up.entry i = b.entry i from rfl]
    cases D.wire.entries f i (b.entry i) (MoulinMajority.Sealed.OnBytes.unframe y).1 (MoulinMajority.Sealed.OnBytes.unframe y).2
    exacts [rfl, apply_ite MoulinMajority.Sealed.OnBytes.Input.up ..]
theorem give_same (d : MoulinMajority.Sealed.OnBytes.Desk (G.static C) V) (p x) : AlikeSteps upStepped (d.give i D l p x) (d.up.give i D' (upKept l) p x.up) := by
  simp only [MoulinMajority.Sealed.OnBytes.Desk.give, Desk.give, show d.up.procs p = (d.procs p).map (·.up) from rfl]
  rcases d.procs p with _ | a
  · exact .pure rfl
  refine (take_same a i l h d.armed x).bind fun y => ?_
  rcases y with _ | ⟨w, b⟩
  · exact .pure rfl
  refine .pure ?_
  simp only [upStepped, upWord, MoulinMajority.Sealed.OnBytes.Desk.up, up_procs, up_depth, apply_ite (Option.map _)]; rfl
theorem desk_same (d : MoulinMajority.Sealed.OnBytes.Desk (G.static C) V) (x) : AlikeSteps upStepped (d.step i D l x) (d.up.step i D' (upKept l) (upGiven x)) := by
  rcases x with x | ⟨p, t, s, parts⟩ | ⟨p, p'⟩ | ⟨p, x⟩ | ⟨p, y⟩
  · cases x <;> exact .pure rfl
  · refine Carries.ite (and_congr (by simp [MoulinMajority.Sealed.OnBytes.Desk.up]) (and_congr (up_admits i l t).symm ?_)) (fun _ => (want_same _).bind fun _ => .pure ?_) fun _ => .pure rfl
    · rw [up_pub, h.wire.task]
      cases D.wire.task (l.map (·.2.1)) parts <;> simp
    · simp only [upStepped, MoulinMajority.Sealed.OnBytes.Desk.up, up_procs]; rfl
  · refine .pure (Prod.ext rfl ?_)
    show MoulinMajority.Sealed.OnBytes.Desk.up (if _ then _ else _) = if _ then _ else _
    rw [apply_ite MoulinMajority.Sealed.OnBytes.Desk.up]
    refine ite_congr (by simp [MoulinMajority.Sealed.OnBytes.Desk.up]) (fun _ => ?_) fun _ => rfl
    simp only [MoulinMajority.Sealed.OnBytes.Desk.up, up_procs]
  · exact give_same h i l d p x
  · refine Carries.bind (g := (·.up)) ?_ fun x => Carries.bind (give_same h i l d p x) fun z => ?_
    · rw [show d.up.procs p = (d.procs p).map (·.up) from rfl]
      cases d.procs p
      exacts [.pure rfl, reads_same h i l _ y]
    · refine .pure ?_
      simp only [upStepped, upWord, up_face, up_printed h]
omit h
theorem real_same (keys hedge) (x : MoulinMajority.Sealed.OnBytes.Want (G.static C)) : Carries upOracle downOracle id (x.real i keys hedge) (downWant x <$> x.up.real i keys hedge) := by
  cases x with
  | hash x => cases x <;> exact ⟨rfl⟩
  | close l v s last m =>
    refine Carries.back (f := id) ?_ fun _ => rfl
    refine .next (.mapM (fun _ => ⟨rfl⟩) _) fun _ => .next (.mapM (fun _ => ⟨rfl⟩) _) fun _ => ?_
    exact Carries.fork (g := id) .rfl (.mapM (fun _ => ⟨rfl⟩) _) (.pure rfl) fun _ => ⟨rfl⟩
  | due v s y =>
    refine Carries.back (f := id) ?_ fun _ => rfl
    exact .next (.mapM (fun _ => ⟨rfl⟩) _) fun _ => .pure rfl
  | _ => exact ⟨rfl⟩
include h
theorem played_same (keys hedge) (d : MoulinMajority.Sealed.OnBytes.Desk (G.static C) V) (x) : Carries upOracle downOracle upStepped ((d.step i D l x).via (MoulinMajority.Sealed.OnBytes.Want.real i keys hedge))
    ((d.up.step i D' (upKept l) (upGiven x)).via (Want.real i keys hedge)) := (desk_same h i l d x).via (real_same i keys hedge)
/-- The step at fixed answers to the calls of processes. -/
theorem eval_step (g : (w : Want G) → w.Ans) (d : MoulinMajority.Sealed.OnBytes.Desk (G.static C) V) (x) :
    eval g (d.up.step i D' (upKept l) (upGiven x)) = upStepped (eval (fun w => downWant w (g w.up)) (d.step i D l x)) := (desk_same h i l d x).eval g
/-- The step at fixed oracles. -/
theorem eval_played (g : (z : Oracle G) → Oracle.Ans G z) (keys hedge) (d : MoulinMajority.Sealed.OnBytes.Desk (G.static C) V) (x) :
    eval g ((d.up.step i D' (upKept l) (upGiven x)).via (Want.real i keys hedge)) =
      upStepped (eval (fun z => downOracle z (g (upOracle z))) ((d.step i D l x).via (MoulinMajority.Sealed.OnBytes.Want.real i keys hedge))) := (played_same h i l keys hedge d x).eval g
end MoulinMajority.Adaptive.Sealed.OnBytes
