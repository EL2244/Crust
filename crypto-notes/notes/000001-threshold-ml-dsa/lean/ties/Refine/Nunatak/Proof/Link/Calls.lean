import Refine.Nunatak.Proof.Link.Twin
import Refine.Nunatak.Proof.Forget
/-! # The calls of Statement.Wire at the two bases -/
noncomputable section
namespace Refine.Nunatak.Code
open Common _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function
open nunatak (Abort)

variable {mac : Mac} {c : Corruption} (p : Party) {α : Type} {k : ℕ}
theorem Twin.inSession (f) : Twin mac c 0 (inSession p f) (inSession p f) := .change p
theorem Twin.mark (t f) : Twin mac c 0 (mark p t f) (mark p t f) := .change p
theorem Twin.dropNonce (t) : Twin mac c 0 (dropNonce p t) (dropNonce p t) := .mark p t _
theorem Twin.fail (t e) : Twin mac c k (fail p t e : Run α) (fail p t e) := (Twin.dropNonce p t).bind fun _ => .throw e
theorem Twin.dropStage (u) : Twin mac c 0 (dropStage p u) (dropStage p u) := by
  cases u <;> first | exact .dropNonce p _ | exact .pure _
theorem Twin.use (t) : Twin mac c 0 (use p t) (use p t) := (Twin.change p).bind fun _ => .mark p t _
theorem Twin.endSession : Twin mac c 0 (endSession p) (endSession p) :=
  (Twin.me p).bind fun _ => (Twin.forM (Twin.dropStage p) _).bind fun _ => (Twin.change p).bind fun _ => .ask _
theorem Twin.send (t) {s} (hs : s ∈ purposes := by decide) (l b) : Twin mac c 0 (send mac p t s l b) (send mac p t s l b) :=
  (Twin.tagOf p t hs _).bind fun _ => .pure _
theorem Twin.receive (t) {s} (hs : s ∈ purposes := by decide) (len l x) :
    Twin mac c 1 (receive mac c p t s len l x) (receive mac c p t s len l x) := .check p (Twin.fail p t) t hs len l x
theorem Twin.takeStep (pos) : Twin mac c 0 (takeStep p pos) (takeStep p pos) := by
  refine (Twin.me p).bind fun n => ?_
  cases (n.session.elim [] (·.steps))[pos]?
  exacts [.throw _, (Twin.inSession p _).bind fun _ => .pure _]
theorem Twin.orEnd {x : Run α} {x'} (h : Twin mac c k x x') : Twin mac c k (orEnd p x) (orEnd p x') :=
  h.tryCatch fun _ => (Twin.endSession p).bind fun _ => .throw _
theorem Twin.forget : Twin mac c 0 (Wire.change p Note.forget) (Wire.change p Note.forget) :=
  .change p fun n _ x => (forget_batches n).subset x
theorem Twin.thenForget {x : Run α} {x'} (h : Twin mac c k x x') : Twin mac c k (thenForget p x) (thenForget p x') :=
  (h.tryCatch fun _ => (Twin.forget p).bind fun _ => .throw _).then fun _ => (Twin.forget p).bind fun _ => .pure _
theorem Twin.startOne (msg t) : Twin mac c 0 (startOne mac p msg t) (startOne mac p msg t) := by
  refine (Twin.use p t).bind fun _ => (Twin.change p).bind fun _ => (Twin.me p).bind fun n => ?_
  refine (Twin.index p t).bind fun j => (Twin.ask _).bind fun r => ?_
  cases r
  exacts [.fail p _ _, (Twin.send p _ (by decide) _ _).bind fun _ => (Twin.inSession p _).bind fun _ => .pure _]
theorem Twin.startSet : Twin mac c 0 (startSet mac p) (startSet mac p) := by
  refine (Twin.me p).bind fun n => ?_
  cases n.session
  exacts [.pure _, .ite _ (.pure _) ((Twin.mapM (Twin.startOne p _) _).mono (by simp))]
theorem Twin.sign (roles ctx msg width) : Twin mac c 0 (sign mac p roles ctx msg width) (sign mac p roles ctx msg width) :=
  .ite _ (.throw_bind _ _ _) <| .ite _ (.throw_bind _ _ _) <| (Twin.endSession p).bind fun _ => .ite _ (.throw_bind _ _ _) <|
    (Twin.change p).bind fun _ => (Twin.startSet p).bind fun _ =>
      .ite _ ((Twin.change p).bind fun _ => .throw_bind _ _ _) (.pure _)
theorem Twin.openItem (pos t l x) : Twin mac c 1 (openItem mac c p pos t l x) (openItem mac c p pos t l x) := by
  refine (Twin.me p).bind fun n => ?_
  have last : Twin mac c 0 (do
      match ← Wire.ask (.step3 (← Wire.index p t) (read2 x)) with
      | none => Wire.fail p t .Tag
      | some none => Wire.mark p t ({ · with busy := false }); Pure.pure (item 2 pos (← Wire.tagOf mac p t "close" (l ++ x)), false)
      | some (some m) =>
        Wire.dropNonce p t
        let y ← Wire.send mac p t "3" (l ++ x) (body3 m)
        Wire.inSession p fun z => { z with steps := z.steps.set pos (.opened t (l ++ x ++ y) (read2 x).2.2) }
        Pure.pure (item 1 pos y, true)) (do
      match ← Wire.ask (.step3 (← Wire.index p t) (read2 x)) with
      | none => Wire.fail p t .Tag
      | some none => Wire.mark p t ({ · with busy := false }); Pure.pure (item 2 pos (← Wire.tagOf mac p t "close" (l ++ x)), false)
      | some (some m) =>
        Wire.dropNonce p t
        let y ← Wire.send mac p t "3" (l ++ x) (body3 m)
        Wire.inSession p fun z => { z with steps := z.steps.set pos (.opened t (l ++ x ++ y) (read2 x).2.2) }
        Pure.pure (item 1 pos y, true)) := by
    refine (Twin.index p t).bind fun j => (Twin.ask _).bind fun r => ?_
    rcases r with _ | _ | m
    exacts [.fail p _ _, (Twin.mark p _ _).bind fun _ => (Twin.tagOf p _ (by decide) _).bind fun _ => .pure _,
      (Twin.dropNonce p _).bind fun _ => (Twin.send p _ (by decide) _ _).bind fun _ => (Twin.inSession p _).bind fun _ => .pure _]
  have mid := (Twin.receive (mac := mac) (c := c) p t (s := "2") (by decide) 3904 l x).then fun _ =>
    Twin.ite (EarlyRule.specified.drops (read2 x).2.2) ((Twin.fail (α := Unit) p t .Malformed).bind fun _ => last) last
  exact .ite _ ((Twin.fail p _ _).bind fun _ => mid) mid
theorem Twin.finishItem (t l hi x) : Twin mac c 1 (finishItem mac c p t l hi x) (finishItem mac c p t l hi x) := by
  refine .ite _ ((Twin.receive p _ (by decide) _ _ _).then fun _ => (Twin.index p t).bind fun _ => (Twin.ask _).bind fun _ => .pure _)
    (.ite _ (.fail p _ _) ((Twin.receive p _ (by decide) _ _ _).then fun _ => ?_))
  cases read4 hi x
  · exact .fail p _ _
  · refine (Twin.index p t).bind fun _ => (Twin.ask _).bind fun r => ?_
    rcases r with _ | _ | σ
    exacts [.fail p _ _, .fail p _ _, .pure _]
theorem Twin.signingItem (i) : Twin mac c 1 (signingItem mac c p i) (signingItem mac c p i) := by
  refine (Twin.takeStep p _).bind fun u => ?_
  split
  · exact (Twin.openItem p _ _ _ _).then fun _ => .pure _
  · refine (Twin.finishItem p _ _ _ _).then fun r => ?_
    cases r
    exacts [.throw _, .pure _]
  · refine (Twin.finishItem p _ _ _ _).then fun r => ?_
    cases r
    exacts [.pure _, .throw _]
  · exact (Twin.receive p _ (by decide) _ _ _).then fun _ => (Twin.index p _).bind fun _ => (Twin.ask _).bind fun _ => .pure _
  · exact (Twin.dropStage p _).bind fun _ => .throw _
theorem Twin.signing (x) : Twin mac c ((readItems false x).elim 0 (·.length)) (signing mac c p x) (signing mac c p x) := by
  refine (Twin.me p).bind fun n => ?_
  cases n.session
  · exact .throw _
  refine .thenForget p (.orEnd p ?_)
  cases readItems false x
  · exact .throw _
  refine .ite _ (.throw_bind _ _ _) (((Twin.mapM (Twin.signingItem p) _).mono (by simp)).then fun done => ?_)
  dsimp only
  cases (done.filterMap (·.2.2)).getLast?
  · exact .ite _ ((Twin.pure _).bind fun _ => .ite _ (.throw_bind _ _ _) (.pure _))
      ((Twin.startSet p).bind fun _ => .ite _ (.throw_bind _ _ _) (.pure _))
  · exact (Twin.endSession p).bind fun _ => .pure _
theorem Twin.findAttempt (id) : Twin mac c 0 (findAttempt p id) (findAttempt p id) := by
  refine (Twin.me p).bind fun n => ?_
  cases ((List.range n.attempts.length).filter fun t => n.id t = id ∧ ∃ r ∈ n.roles t, r.second.val = p).getLast?
  exacts [.throw _, .pure _]
theorem Twin.release (a) : Twin mac c 0 (release p a) (release p a) :=
  (Twin.inSession p _).bind fun _ => .approvals _ fun _ _ => rfl
theorem Twin.answerItem (a i) : Twin mac c 1 (answerItem mac c p a i) (answerItem mac c p a i) := by
  refine (Twin.released p a).bind fun b => .ite _ (.throw_bind _ _ _) ((Twin.me p).bind fun n₀ => ?_)
  cases n₀.session
  · exact .throw _
  rename_i s
  cases i.id
  · exact .throw _
  rename_i id
  refine (Twin.findAttempt p id).bind fun t => (Twin.me p).bind fun n => .ite _ (.throw_bind _ _ _) (.ite _ (.throw_bind _ _ _)
    ((Twin.check p Twin.throw t (by decide) _ _ _).then fun _ => ?_))
  refine (Twin.use p t).bind fun _ => (Twin.index p t).bind fun _ => (Twin.ask _).bind fun r => ?_
  cases r
  exacts [.fail p _ _, (Twin.send p _ (by decide) _ _).bind fun _ => (Twin.inSession p _).bind fun _ => .pure _]
theorem Twin.cosignItem (a i) : Twin mac c 1 (cosignItem mac c p a i) (cosignItem mac c p a i) := by
  refine .ite _ ((Twin.answerItem p a i).then fun _ => .pure _) ((Twin.takeStep p _).bind fun u => ?_)
  cases u
  case answered t log =>
    refine .ite _ ((Twin.receive p _ (by decide) _ _ _).then fun _ => (Twin.mark p _ _).bind fun _ => (Twin.index p _).bind fun _ =>
      (Twin.ask _).bind fun _ => .pure _) (.ite _ (.fail p _ _) ((Twin.me p).bind fun _ => .ite _ (.fail p _ _)
      ((Twin.dropNonce p _).bind fun _ => (Twin.receive p _ (by decide) _ _ _).then fun _ => (Twin.released p a).bind fun _ =>
        .ite _ ((Twin.index p _).bind fun _ => (Twin.ask _).bind fun _ => (Twin.tagOf p _ (by decide) _).bind fun _ => .pure _) ?_)))
    cases read3 i.body
    · exact .fail p _ _
    refine (Twin.index p _).bind fun _ => (Twin.ask _).bind fun r => ?_
    cases r
    · exact .fail p _ _
    · exact .ite _ ((Twin.release p a).bind fun _ => (Twin.send p _ (by decide) _ _).bind fun _ => .pure _)
        ((Twin.send p _ (by decide) _ _).bind fun _ => .pure _)
  all_goals exact (Twin.dropStage p _).bind fun _ => .throw _
theorem Twin.cosignFrame (a own msg roles x) : Twin mac c ((readItems true x).elim 0 (·.length + 1))
    (cosignFrame mac c p a own msg roles x) (cosignFrame mac c p a own msg roles x) := by
  refine .ite _ ((Twin.endSession p).bind fun _ => .throw_bind _ _ _) ?_
  cases readItems true x with
  | none =>
    show Twin _ _ 0 ((Wire.endSession p >>= fun _ => MonadExcept.throw Abort.Malformed) >>= _)
      ((Wire.endSession p >>= fun _ => MonadExcept.throw Abort.Malformed) >>= _)
    rw [bind_assoc, bind_assoc]
    exact (Twin.endSession p).bind fun _ => .throw_bind _ _ _
  | some items =>
    have last := ((Twin.orEnd p (Twin.mapM (Twin.cosignItem (mac := mac) (c := c) p a) items)).mono
      (j := items.length) (by simp)).then fun out => (Twin.me p).bind fun n =>
        Twin.ite (∃ s ∈ n.session, s.released = true ∧ ∀ u ∈ s.steps, u.attempt = none)
          ((Twin.endSession p).bind fun _ => .pure (frame 0 out.flatten)) (.pure (frame 0 out.flatten))
    have mid : Twin mac c (items.length + 1) (do
        match (← Wire.me p).session with
        | some s => if s.roles ≠ roles ∨ s.msg ≠ msg then Wire.endSession p; MonadExcept.throw Abort.Order
        | none =>
          let some id := items.head?.bind (·.id) | MonadExcept.throw Abort.Order
          let t ← Wire.findAttempt p id
          if x.head? = some 0 ∨ (← Wire.me p).roles t ≠ some roles then MonadExcept.throw Abort.Order
          Wire.check mac c p MonadExcept.throw t "1" 832 (header id.1 id.2 msg) (items.head?.elim [] (·.body))
          Wire.change p ({ · with session := some ⟨msg, 0, roles, [], false⟩ })
        let out ← Wire.orEnd p (items.mapM (Wire.cosignItem mac c p a))
        if ∃ s ∈ (← Wire.me p).session, s.released = true ∧ ∀ u ∈ s.steps, u.attempt = none then Wire.endSession p
        Pure.pure (frame 0 out.flatten)) (do
        match (← Wire.me p).session with
        | some s => if s.roles ≠ roles ∨ s.msg ≠ msg then Wire.endSession p; MonadExcept.throw Abort.Order
        | none =>
          let some id := items.head?.bind (·.id) | MonadExcept.throw Abort.Order
          let t ← Wire.findAttempt p id
          if x.head? = some 0 ∨ (← Wire.me p).roles t ≠ some roles then MonadExcept.throw Abort.Order
          Wire.check mac c p MonadExcept.throw t "1" 832 (header id.1 id.2 msg) (items.head?.elim [] (·.body))
          Wire.change p ({ · with session := some ⟨msg, 0, roles, [], false⟩ })
        let out ← Wire.orEnd p (items.mapM (Wire.cosignItem mac c p a))
        if ∃ s ∈ (← Wire.me p).session, s.released = true ∧ ∀ u ∈ s.steps, u.attempt = none then Wire.endSession p
        Pure.pure (frame 0 out.flatten)) := by
      refine (Twin.me p).bind fun n => ?_
      cases n.session
      · dsimp only
        cases items.head?.bind (·.id)
        · exact .throw _
        · exact (Twin.findAttempt p _).bind fun _ => (Twin.me p).bind fun _ => .ite _ (.throw_bind _ _ _)
            (((Twin.check p Twin.throw _ (by decide) _ _ _).bind' fun _ => (Twin.change p).bind fun _ => last).mono (by omega))
      · exact .ite _ ((Twin.endSession p).bind fun _ => .throw_bind _ _ _) (last.mono (by omega))
    exact fun H M n N l S st r => Twin.ite (x.head? = some 1) ((Twin.endSession p).bind fun _ => mid) mid H M n N l S st r
theorem Twin.abandon : Twin mac c 0 (abandon p) (abandon p) := (Twin.endSession p).bind fun _ => .change p fun n b x => by
  have := (forget_batches _).subset x
  revert this; cases n.working.bind (·.drops) <;> exact id
theorem Twin.discard (roles) : Twin mac c 0 (discard p roles) (discard p roles) := by
  have rest : Twin mac c 0 (do
      Wire.change p fun n => if ∃ w ∈ n.working, w.roles = roles then
        { (n.working.bind (·.drops)).elim id dropPlan n with working := none } else n
      Wire.change p fun n => Note.forget { n with
        nonces := n.nonces.map fun m => if m.roles = roles then { m with spent := true } else m }) (do
      Wire.change p fun n => if ∃ w ∈ n.working, w.roles = roles then
        { (n.working.bind (·.drops)).elim id dropPlan n with working := none } else n
      Wire.change p fun n => Note.forget { n with
        nonces := n.nonces.map fun m => if m.roles = roles then { m with spent := true } else m }) := by
    refine (Twin.change p fun n b x => ?_).bind fun _ => .change p fun n _ x => ?_
    · revert x
      dsimp only
      split
      · cases n.working.bind (·.drops) <;> exact id
      · exact id
    · have := (forget_batches _).subset x; exact this
  exact (Twin.me p).bind fun n => .ite _ ((Twin.endSession p).bind fun _ => rest) rest

end Refine.Nunatak.Code
