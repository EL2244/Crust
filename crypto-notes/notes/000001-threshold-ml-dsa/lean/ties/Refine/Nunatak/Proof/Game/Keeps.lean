import Refine.Nunatak.Proof.Game.Sim
/-! # What every run of a call keeps: a forgery stays noted, and each signing request uses up an attempt -/
noncomputable section
namespace Refine.Nunatak.Code
open Common _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function
open nunatak (Abort)

/-- What a step other than the use of an attempt leaves alone. Only approval w.2 of party w.1 may be marked released. -/
structure Tame (w : Party × ℕ) (N N' : Notes) : Prop where
  party : ∀ p, (N'.party p).attempts = (N.party p).attempts ∧ (N'.party p).batches = (N.party p).batches ∧
    (N'.party p).nonces.map (·.id) = (N.party p).nonces.map (·.id)
  names : N'.names = N.names ∧ N'.link = N.link ∧ N'.kept = N.kept
  forged : N.forged = true → N'.forged = true
  approvals : N'.approvals = N.approvals ∨
    N'.approvals = update N.approvals w.1 ((N.approvals w.1).modify w.2 fun a => (a.1, true))
/-- I is kept by such steps, and holds of larger counts too. -/
structure Plain (w : Party × ℕ) (I : Notes → ℕ → Prop) : Prop where
  same : ∀ N N' n, Tame w N N' → I N n → I N' n
  up : ∀ N n m, n ≤ m → I N n → I N m
/-- A change of a note that keeps its attempts, its batches and the names of its nonces. -/
def Mild (f : Note → Note) : Prop :=
  ∀ n, (f n).attempts = n.attempts ∧ (f n).batches = n.batches ∧ (f n).nonces.map (·.id) = n.nonces.map (·.id)
theorem mild_mark (t : ℕ) {f : NonceNote → NonceNote} (hf : ∀ m, (f m).id = m.id) : Mild (·.mark t f) := fun n =>
  ⟨rfl, rfl, List.ext_getElem? fun a => by
    simp only [Note.mark, List.getElem?_map, List.getElem?_modify]
    cases n.nonces[a]? <;> simp <;> split <;> simp [hf]⟩
theorem mild_dropPlan (plan) : Mild (dropPlan plan) := fun n =>
  ⟨rfl, rfl, by simp only [dropPlan, List.map_map]; congr 1; funext m; simp only [Function.comp]; split <;> rfl⟩
variable {w : Party × ℕ} {cnt : Bool} {I : Notes → ℕ → Prop} (h : Plain w I) (mac : Mac) (c : Corruption) (p : Party)
include h
theorem Plain.aside : Plain w (Aside cnt I) :=
  ⟨fun N N' n a i => ⟨i.1, h.same N N' _ a i.2⟩, fun N n m l i => ⟨i.1.trans l, h.up N _ _ (by omega) i.2⟩⟩
theorem Plain.back (N n) (i : Aside cnt I N n) : I N n := h.up N _ _ (Nat.sub_le _ _) i.2
theorem Plain.upd {f : Note → Note} (hf : Mild f) (N n) (i : I N n) : I (N.upd p f) n := h.same N _ n ⟨fun p' => by
      by_cases e : p' = p
      · subst e; simpa using hf _
      · simp [upd_party_ne _ _ _ e], ⟨rfl, rfl, rfl⟩, id, .inl rfl⟩ i
theorem Plain.change {f : Note → Note} (hf : Mild f) : Keeps cnt I I (change p f) := .modify (h.upd p hf)
theorem Plain.inSession (f) : Keeps cnt I I (inSession p f) := h.change p fun _ => ⟨rfl, rfl, rfl⟩
theorem Plain.mark (t) {f} (hf : ∀ m : NonceNote, (f m).id = m.id := by exact fun _ => rfl) : Keeps cnt I I (mark p t f) :=
  h.change p (mild_mark t hf)
theorem Plain.dropNonce (t) : Keeps cnt I I (dropNonce p t) := h.mark p t
theorem Plain.fail {α : Type} (t e) : Keeps cnt I I (fail p t e : Run α) := (h.dropNonce p t).bind fun _ => .throw e
theorem Plain.dropStage (u) : Keeps cnt I I (dropStage p u) := by
  cases u <;> first | exact h.dropNonce p _ | exact .pure _
theorem Plain.endSession : Keeps cnt I I (endSession p) :=
  (Keeps.me p).bind fun _ => (Keeps.forM _ (h.dropStage p)).bind fun _ => (h.change p (by exact fun _ => ⟨rfl, rfl, rfl⟩)).bind fun _ => .ask rfl
theorem Plain.tagOf (t s d) : Keeps cnt I I (tagOf mac p t s d) := fun N n i =>
  h.same N _ n ⟨fun _ => ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, id, .inl rfl⟩ i
theorem Plain.send (t s l b) : Keeps cnt I I (send mac p t s l b) := (h.tagOf mac p t s _).bind fun _ => .pure _
theorem Plain.check {stop : Abort → Run Unit} (hs : ∀ e, Keeps cnt I I (stop e)) (t s len l x) :
    Keeps cnt I I (check mac c p stop t s len l x) := by
  refine (Keeps.me p).bind fun n => Keeps.read fun N₀ => ?_
  have w {α : Type} {x : Run α} (k : Keeps cnt I I x) : Keeps cnt (fun N n => N = N₀ ∧ I N n) I x :=
    k.mono (fun _ _ i => i.2) fun _ _ => id
  dsimp only
  split
  · exact w (hs _)
  refine Keeps.bind' (J := fun N n => N = N₀ ∧ I N n) (fun _ _ i => i) (fun b => ?_) fun _ _ i => i.2
  split_ifs
  exacts [w (hs _),
    fun N n i => h.same N _ n (i.1 ▸ ⟨fun _ => ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun _ => rfl, .inl rfl⟩) i.2, w (.pure _)]
theorem Plain.receive (t s len l x) : Keeps cnt I I (receive mac c p t s len l x) := h.check mac c p (h.fail p t) t s len l x
theorem Plain.takeStep (pos) : Keeps cnt I I (takeStep p pos) := by
  refine (Keeps.me p).bind fun n => ?_
  split
  exacts [.throw _, (h.inSession p _).bind fun _ => .pure _]
theorem Plain.orEnd {α : Type} {x : Run α} (k : Keeps cnt I I x) : Keeps cnt I I (orEnd p x) :=
  k.tryCatch fun _ => (h.endSession p).bind fun _ => .throw _
omit h in
/-- I is kept when a party forgets. -/
def Forgets (I : Notes → ℕ → Prop) : Prop := ∀ N n p, I N n → I (N.upd p Note.forget) n
omit h in
theorem keeps_thenForget (f : Forgets I) {J} {α : Type} {x : Run α} (k : Keeps cnt J I x) : Keeps cnt J I (thenForget p x) := by
  refine Keeps.bind' (J := I) (fun N n i => ?_) (fun _ => (Keeps.modify fun N n i => f N n p i).bind fun _ => .pure _) fun _ _ => id
  show Spends cnt ((x.run.run N) >>= _) n _
  refine (k N n i).bind fun r m j => ?_
  rcases r with ⟨e | a, N'⟩
  exacts [f N' m p j, j]
theorem Plain.thenForget (f : Forgets I) {α : Type} {x : Run α} (k : Keeps cnt I I x) : Keeps cnt I I (thenForget p x) :=
  keeps_thenForget p f k
theorem Plain.abandon (f : Forgets I) : Keeps cnt I I (abandon p) := by
  refine (h.endSession p).bind fun _ => Keeps.modify fun N n i => ?_
  have m : Mild fun n : Note => { (n.working.bind (·.drops)).elim id dropPlan n with working := none } := fun n => by
    dsimp only
    cases n.working.bind (·.drops)
    exacts [⟨rfl, rfl, rfl⟩, mild_dropPlan _ n]
  have := f _ n p (h.upd p m N n i)
  rwa [upd_upd] at this
omit h in
theorem run_use (t : ℕ) {α : Type} (f : Unit → Run α) (N : Notes) :
    (use p t >>= f).run.run N = (f ()).run.run (N.upd p (·.use t)) :=
  congrArg (f ()).run.run (upd_upd N p (fun n => { n with attempts := n.attempts.modify t ({ · with used := true }) })
    (·.mark t ({ · with busy := true })))
/-- What holds once attempt t is used is kept by such steps too. -/
theorem Plain.used (t : ℕ) : Plain w fun N m => I (N.upd p (·.use t)) m := by
  refine ⟨fun N N' n a i => h.same (N.upd p (·.use t)) (N'.upd p (·.use t)) n ⟨fun q => ?_, a.names, a.forged, a.approvals⟩ i, fun N n m x i => h.up _ n m x i⟩
  by_cases e : q = p
  · subst e
    obtain ⟨a₁, a₂, a₃⟩ := a.party q
    have m (y : Note) : (y.use t).nonces.map (·.id) = y.nonces.map (·.id) :=
      (mild_mark t (f := ({ · with busy := true })) (fun _ => rfl)
        { y with attempts := y.attempts.modify t ({ · with used := true }) }).2.2
    rw [upd_party, upd_party, m, m]
    exact ⟨by simp only [Note.use, mark_attempts, a₁], a₂, a₃⟩
  · rw [upd_party_ne _ _ _ e, upd_party_ne _ _ _ e]; exact a.party q
omit h in
theorem Keeps.modify_bind {J L : Notes → ℕ → Prop} {β : Type} {g : Notes → Notes} (a : ∀ N n, I N n → J (g N) n)
    {f : PUnit → Run β} (k : Keeps cnt J L (f ())) : Keeps cnt I L ((_root_.modify g : Run PUnit) >>= f) := fun N n i => k (g N) n (a N n i)
omit h in
/-- A request, paid for by the count that is set aside. -/
theorem Keeps.ask_bind {J L : Notes → ℕ → Prop} {β : Type} (x : Protocol.Ask etaMac) (e : x.isRequest = true)
    (pay : ∀ N n, I N n → Aside cnt J N n) {f : x.Reply → Run β} (hf : ∀ r, Keeps cnt J L (f r)) :
    Keeps cnt I L (Wire.ask x >>= f) := fun N n i =>
  ⟨by simpa [marked, e] using (pay N n i).1, fun r => hf r N _ (by simpa [marked, e] using (pay N n i).2)⟩
theorem keeps_use (t : ℕ) {α : Type} {f : Unit → Run α} (k : Keeps cnt (Aside cnt I) I (f ())) :
    Keeps cnt (fun N n => Aside cnt I (N.upd p (·.use t)) n) I (use p t >>= f) := fun N n i => by
  rw [run_use]; exact k _ n i
theorem Plain.startOne (msg t) : Keeps cnt (fun N n => Aside cnt I (N.upd p (·.use t)) n) I (startOne mac p msg t) := by
  refine keeps_use h p t ((h.aside.change p (by exact fun _ => ⟨rfl, rfl, rfl⟩)).bind' (fun _ => (Keeps.me p).bind' (fun n => ?_) h.back) h.back)
  refine (Keeps.index p t).bind' (fun j => (Keeps.request _ rfl).bind' (fun r => ?_) fun _ _ => id) h.back
  split
  exacts [h.fail p _ _, (h.send mac p _ _ _ _).bind fun _ => (h.inSession p _).bind fun _ => .pure _]
theorem Plain.openItem (pos t l x) : Keeps cnt I I (openItem mac c p pos t l x) := by
  have k : Keeps cnt I I (do
      match ← ask (.step3 (← index p t) (read2 x)) with
      | none => Wire.fail p t .Tag
      | some none => Wire.mark p t ({ · with busy := false }); pure (item 2 pos (← Wire.tagOf mac p t "close" (l ++ x)), false)
      | some (some m) =>
        Wire.dropNonce p t
        let y ← Wire.send mac p t "3" (l ++ x) (body3 m)
        Wire.inSession p fun z => { z with steps := z.steps.set pos (.opened t (l ++ x ++ y) (read2 x).2.2) }
        pure (item 1 pos y, true)) := by
    refine (Keeps.index p t).bind fun j => (Keeps.ask rfl).bind fun r => ?_
    split
    exacts [h.fail p _ _, (h.mark p _).bind fun _ => (h.tagOf mac p _ _ _).bind fun _ => .pure _,
      (h.dropNonce p _).bind fun _ => (h.send mac p _ _ _ _).bind fun _ => (h.inSession p _).bind fun _ => .pure _]
  refine (Keeps.me p).bind fun n => ?_
  dsimp only
  split_ifs
  exacts [(h.fail p _ _).bind fun _ => (h.receive mac c p _ _ _ _ _).bind fun _ => (h.fail p _ _).bind fun _ => k,
    (h.fail p _ _).bind fun _ => (h.receive mac c p _ _ _ _ _).bind fun _ => k,
    (h.receive mac c p _ _ _ _ _).bind fun _ => (h.fail p _ _).bind fun _ => k, (h.receive mac c p _ _ _ _ _).bind fun _ => k]
theorem Plain.finishItem (t l hi x) : Keeps cnt I I (finishItem mac c p t l hi x) := by
  unfold Wire.finishItem
  split_ifs
  · exact (h.receive mac c p _ _ _ _ _).bind fun _ => (Keeps.index p t).bind fun _ => (Keeps.ask rfl).bind fun _ => .pure _
  · exact h.fail p _ _
  · refine (h.receive mac c p _ _ _ _ _).bind fun _ => ?_
    split
    · exact h.fail p _ _
    · refine (Keeps.index p t).bind fun _ => (Keeps.ask rfl).bind fun r => ?_
      split
      exacts [h.fail p _ _, h.fail p _ _, .pure _]
theorem Plain.signingItem (i) : Keeps cnt I I (signingItem mac c p i) := by
  refine (h.takeStep p _).bind fun u => ?_
  split
  · exact (h.openItem mac c p _ _ _ _).bind fun _ => .pure _
  · refine (h.finishItem mac c p _ _ _ _).bind fun _ => ?_
    split
    exacts [.throw _, .pure _]
  · refine (h.finishItem mac c p _ _ _ _).bind fun _ => ?_
    split
    exacts [.pure _, .throw _]
  · exact (h.receive mac c p _ _ _ _ _).bind fun _ => (Keeps.index p _).bind fun _ => (Keeps.ask rfl).bind fun _ => .pure _
  · exact (h.dropStage p _).bind fun _ => .throw _
omit h in
theorem findAttempt_keeps (id) : Keeps cnt I (fun N n => I N n) (findAttempt p id) := by
  refine (Keeps.me p).bind fun n => ?_
  split
  exacts [.throw _, .pure _]
omit h in
theorem Keeps.find {β : Type} (id) {f : ℕ → Run β}
    (hf : ∀ t, Keeps cnt (fun N n => t < (N.party p).attempts.length ∧ I N n) I (f t)) :
    Keeps cnt I I (findAttempt p id >>= f) := fun N n i => by
  unfold findAttempt
  rw [bind_assoc]
  refine Keeps.readMe (J := I) (fun n₀ => ?_) N n i
  split
  · exact fun _ _ i => i.2
  · rename_i t e
    exact fun N n i => hf t N n ⟨i.1 ▸ List.mem_range.1 (List.mem_filter.1 (List.mem_of_getLast? e)).1, i.2⟩
omit h in
theorem Plain.release (k) (h : Plain (p, k) I) : Keeps cnt I I (release p k) :=
  (h.inSession p _).bind fun _ => .modify fun N n i => h.same N _ n ⟨fun _ => ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, id, .inr rfl⟩ i
omit h in
theorem released_keeps (k) : Keeps cnt I I (released p k) := fun _ _ i => i

/-- Attempt t of party p exists and is unused. -/
def Unused (p : Party) (t : ℕ) (N : Notes) : Prop := t < (N.party p).attempts.length ∧ (N.party p).attempts[t]!.used = false
/-- Using an attempt frees one unit of the count. -/
def Pays (cnt : Bool) (I : Notes → ℕ → Prop) : Prop :=
  ∀ N n p t, Unused p t N → I N n → Aside cnt I (N.upd p (·.use t)) n
omit h in
theorem picks_spec (n : Note) (s : Session) :
    (picks n s).Nodup ∧ ∀ t ∈ picks n s, t < n.attempts.length ∧ n.attempts[t]!.used = false := by
  unfold picks
  generalize n.attempts.length = k
  suffices (_ : List ℕ).Nodup ∧ ∀ t ∈ _, t < k ∧ n.attempts[t]!.used = false from this
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_concat]
    split
    · rename_i e
      refine ⟨List.nodup_append.2 ⟨ih.1, by simp, fun a ha b hb x => ?_⟩, fun t ht => ?_⟩
      · obtain rfl : b = k := by simpa using hb
        exact absurd (ih.2 a ha).1 (by omega)
      · rcases List.mem_append.1 ht with x | x
        · exact ⟨(ih.2 t x).1.trans (Nat.lt_succ_self _), (ih.2 t x).2⟩
        · obtain rfl : t = k := by simpa using x
          exact ⟨Nat.lt_succ_self _, e.2.1⟩
    · exact ⟨ih.1, fun t ht => ⟨(ih.2 t ht).1.trans (Nat.lt_succ_self _), (ih.2 t ht).2⟩⟩
variable (pays : Pays cnt I)
include pays
theorem Plain.starts (msg) (l : List ℕ) (d : l.Nodup) :
    Keeps cnt (fun N n => I N n ∧ ∀ t ∈ l, Unused p t N) I (l.mapM (Wire.startOne mac p msg)) := by
  induction l with
  | nil => exact fun _ _ i => i.1
  | cons t l ih =>
    rw [List.mapM_cons]
    have h' : Plain w fun N n => I N n ∧ ∀ t ∈ l, Unused p t N :=
      ⟨fun N N' n a i => ⟨h.same N N' n a i.1, fun t ht => by simpa only [Unused, (a.party p).1] using i.2 t ht⟩,
        fun N n m x i => ⟨h.up N n m x i.1, i.2⟩⟩
    refine ((h'.startOne mac p msg t).mono (fun N n i => ?_) fun _ _ => id).bind'
      (fun _ => (ih (List.nodup_cons.1 d).2).bind' (fun _ => .pure _) fun _ _ => id) fun _ _ i => i.1
    obtain ⟨a, b⟩ := pays N n p t (i.2 t (by simp)) i.1
    refine ⟨a, b, fun u hu => ?_⟩
    have : u ≠ t := by rintro rfl; exact (List.nodup_cons.1 d).1 hu
    simpa only [Unused, upd_party, use_get, use_length, this, false_and, if_false] using i.2 u (List.mem_cons_of_mem _ hu)
theorem Plain.startSet : Keeps cnt I I (startSet mac p) := by
  refine Keeps.readMe fun n => ?_
  split
  · exact fun _ _ i => i.2
  · rename_i s _
    split_ifs
    · exact fun _ _ i => i.2
    · exact (h.starts mac p pays _ _ (picks_spec n s).1).mono
        (fun N _ i => ⟨i.2, fun t ht => by simpa only [Unused, i.1] using (picks_spec n s).2 t ht⟩) fun _ _ => id
theorem Plain.sign (roles ctx msg width) : Keeps cnt I I (sign mac p roles ctx msg width) := by
  unfold Wire.sign
  dsimp only
  have k : Keeps cnt I I (do
      Wire.change p ({ · with session := some ⟨formatted ctx msg, width, roles, [], false⟩ })
      let items ← Wire.startSet mac p
      if items = [] then Wire.change p ({ · with session := none }); throw .Used
      pure (frame 1 items)) := by
    refine (h.change p (by exact fun _ => ⟨rfl, rfl, rfl⟩)).bind fun _ => (h.startSet mac p pays).bind fun _ => ?_
    dsimp only
    split_ifs
    exacts [(h.change p (by exact fun _ => ⟨rfl, rfl, rfl⟩)).bind fun _ => (Keeps.throw _).bind fun _ => .pure _, .pure _]
  split_ifs
  all_goals first
    | exact Keeps.throw_bind _ _
    | exact (h.endSession p).bind fun _ => Keeps.throw_bind _ _
    | exact (h.endSession p).bind fun _ => k
omit pays in
theorem Plain.discard (f : Forgets I) (roles) : Keeps cnt I I (discard p roles) := by
  have rest : Keeps cnt I I (do
      Wire.change p fun n => if ∃ w ∈ n.working, w.roles = roles then
        { (n.working.bind (·.drops)).elim id dropPlan n with working := none } else n
      Wire.change p fun n => Note.forget { n with
        nonces := n.nonces.map fun m => if m.roles = roles then { m with spent := true } else m }) := by
    refine (h.change p fun n => ?_).bind fun _ => .modify fun N n i => ?_
    · dsimp only
      split
      · cases n.working.bind (·.drops)
        exacts [⟨rfl, rfl, rfl⟩, mild_dropPlan _ n]
      · exact ⟨rfl, rfl, rfl⟩
    have m : Mild fun n : Note => { n with
        nonces := n.nonces.map fun m => if m.roles = roles then { m with spent := true } else m } := fun n =>
      ⟨rfl, rfl, by simp only [List.map_map]; congr 1; funext m; simp only [Function.comp]; split <;> rfl⟩
    have := f _ n p (h.upd p m N n i)
    rw [upd_upd] at this
    exact this
  refine (Keeps.me p).bind fun n => ?_
  dsimp only
  split_ifs
  exacts [(h.endSession p).bind fun _ => rest, rest]
theorem Plain.signing (f : Forgets I) (reply) : Keeps cnt I I (signing mac c p reply) := by
  refine (Keeps.me p).bind fun n => ?_
  split
  · refine h.thenForget p f (h.orEnd p ?_)
    split
    · dsimp only
      split_ifs
      swap; exact Keeps.throw_bind _ _
      · refine (Keeps.mapM _ (h.signingItem mac c p)).bind fun done => ?_
        split
        · exact (h.endSession p).bind fun _ => .pure _
        · have k (l : List Bytes) : Keeps cnt I I (do
              let out := done.flatMap (·.1) ++ l
              if out = [] then throw Abort.Used
              pure (false, frame 0 out) : Run (Bool × Bytes)) := by
            dsimp only
            split_ifs
            exacts [Keeps.throw_bind _ _, .pure _]
          split_ifs
          exacts [k _, (h.startSet mac p pays).bind k]
    · exact .throw _
  · exact .throw _
theorem Plain.answerItem (k i) : Keeps cnt I I (answerItem mac c p k i) := by
  refine (released_keeps p k).bind fun b => ?_
  dsimp only
  split_ifs
  · exact Keeps.throw_bind _ _
  refine (Keeps.me p).bind fun n₀ => ?_
  split
  swap; exact .throw _
  split
  swap; exact .throw _
  rename_i s _ _ id _
  refine Keeps.find p id fun t => Keeps.readMe fun n => ?_
  have weak {α : Type} {x : Run α} (k : Keeps cnt I I x) :
      Keeps cnt (fun N m => N.party p = n ∧ t < (N.party p).attempts.length ∧ I N m) I x :=
    k.mono (fun _ _ i => i.2.2) fun _ _ x => x
  have h' : Plain w fun N m => Unused p t N ∧ I N m :=
    ⟨fun N N' n a i => ⟨by simpa only [Unused, (a.party p).1] using i.1, h.same N N' n a i.2⟩,
      fun N n m x i => ⟨i.1, h.up N n m x i.2⟩⟩
  have pre (e : ¬ (n.attempts[t]!.used = true ∨ n.spent t = true ∨ n.busy t = true ∨ n.Named t)) (N : Notes) (m : ℕ)
      (i : N.party p = n ∧ t < (N.party p).attempts.length ∧ I N m) : Unused p t N ∧ I N m :=
    ⟨⟨i.2.1, by rw [i.1]; simpa using (not_or.1 e).1⟩, i.2.2⟩
  by_cases e₁ : n.roles t ≠ some s.roles
  · rw [if_pos e₁]; exact weak (Keeps.throw_bind _ _)
  rw [if_neg e₁]
  by_cases e₂ : n.attempts[t]!.used = true ∨ n.spent t = true ∨ n.busy t = true ∨ n.Named t
  · rw [if_pos e₂]; exact weak (Keeps.throw_bind _ _)
  rw [if_neg e₂]
  refine Keeps.mono (I := fun N m => Unused p t N ∧ I N m) (J := I) ?_ (pre e₂) fun _ _ x => x
  have rest : Keeps cnt (fun N m => Unused p t N ∧ I N m) I (do
      use p t
      match ← ask (.step2 (← index p t) s.msg (read1 i.body)) with
      | none => Wire.fail p t .Tag
      | some m =>
        let y ← Wire.send mac p t "2" (header id.1 id.2 s.msg ++ i.body) (body2 m)
        Wire.inSession p fun z => { z with steps := z.steps ++ [.answered t (header id.1 id.2 s.msg ++ i.body ++ y)] }
        pure (item 3 s.steps.length y)) := by
    refine (keeps_use h p t ((Keeps.index p t).bind' (fun j => (Keeps.request _ rfl).bind' (fun r => ?_) fun _ _ => fun x => x)
      h.back)).mono (fun N m i => pays N m p t i.1 i.2) fun _ _ x => x
    split
    exacts [h.fail p _ _, (h.send mac p _ _ _ _).bind fun _ => (h.inSession p _).bind fun _ => .pure _]
  exact (h'.check mac c p (fun _ => .throw _) _ _ _ _ _).bind' (fun _ => rest) fun _ _ x => x.2
omit h in
theorem Plain.cosignItem (k i) (h : Plain (p, k) I) : Keeps cnt I I (cosignItem mac c p k i) := by
  unfold Wire.cosignItem
  split_ifs
  · exact (h.answerItem mac c p pays k i).bind fun _ => .pure _
  all_goals
    refine (h.takeStep p _).bind fun u => ?_
    split
    swap; exact (h.dropStage p _).bind fun _ => .throw _
  · exact (h.receive mac c p _ _ _ _ _).bind fun _ => (h.mark p _).bind fun _ => (Keeps.index p _).bind fun _ =>
      (Keeps.ask rfl).bind fun _ => .pure _
  · exact h.fail p _ _
  · refine (Keeps.me p).bind fun n => ?_
    split_ifs
    · exact h.fail p _ _
    refine (h.dropNonce p _).bind fun _ => (h.receive mac c p _ _ _ _ _).bind fun _ => (released_keeps p k).bind fun b => ?_
    split_ifs
    · exact (Keeps.index p _).bind fun _ => (Keeps.ask rfl).bind fun _ => (h.tagOf mac p _ _ _).bind fun _ => .pure _
    · split
      · exact h.fail p _ _
      · refine (Keeps.index p _).bind fun _ => (Keeps.ask rfl).bind fun r => ?_
        split
        · exact h.fail p _ _
        · dsimp only
          split_ifs
          exacts [(Plain.release p k h).bind fun _ => (h.send mac p _ _ _ _).bind fun _ => .pure _,
            (h.send mac p _ _ _ _).bind fun _ => .pure _]
omit h pays in
/-- The items of a message to E₂, and the end of a session that has released and has nothing in flight. -/
def cosignItems (k : ℕ) (items : List Item) : Run Bytes := do
  let out ← orEnd p (items.mapM (cosignItem mac c p k))
  if ∃ s ∈ (← me p).session, s.released = true ∧ ∀ u ∈ s.steps, u.attempt = none then endSession p
  pure (frame 0 out.flatten)
omit h pays in
/-- The session of a message to E₂. -/
def cosignSession (k : ℕ) (msg : Bytes) (roles : nunatak.Roles) (x : Bytes) (items : List Item) : Run Bytes := do
  match (← me p).session with
  | some s => if s.roles ≠ roles ∨ s.msg ≠ msg then endSession p; throw .Order
  | none =>
    let some id := items.head?.bind (·.id) | throw .Order
    let t ← findAttempt p id
    if x.head? = some 0 ∨ (← me p).roles t ≠ some roles then throw .Order
    check mac c p throw t "1" 832 (header id.1 id.2 msg) (items.head?.elim [] (·.body))
    change p ({ · with session := some ⟨msg, 0, roles, [], false⟩ })
  cosignItems mac c p k items
omit h pays in
theorem cosignFrame_eq (k own msg roles x) : cosignFrame mac c p k own msg roles x = (do
    if own = false then endSession p; throw .Order
    let items ← orEnd p ((readItems true x).elim (throw .Malformed) pure)
    if x.head? = some 1 then endSession p
    cosignSession mac c p k msg roles x items) := rfl
omit h in
theorem Plain.cosignItems (k items) (h : Plain (p, k) I) : Keeps cnt I I (cosignItems mac c p k items) := by
  refine (h.orEnd p (Keeps.mapM _ fun i => Plain.cosignItem mac c p pays k i h)).bind fun _ => (Keeps.me p).bind fun _ => ?_
  dsimp only
  split_ifs
  exacts [(h.endSession p).bind fun _ => .pure _, .pure _]
omit h in
theorem Plain.cosignSession (k msg roles x items) (h : Plain (p, k) I) : Keeps cnt I I (cosignSession mac c p k msg roles x items) := by
  have last := Plain.cosignItems mac c p pays k items h
  refine (Keeps.me p).bind fun n => ?_
  dsimp only
  split
  · split_ifs
    exacts [(h.endSession p).bind fun _ => Keeps.throw_bind _ _, last]
  · split
    swap; exact .throw _
    refine (findAttempt_keeps p _).bind fun _ => (Keeps.me p).bind fun _ => ?_
    split_ifs
    exacts [Keeps.throw_bind _ _, (h.check mac c p (fun _ => .throw _) _ _ _ _ _).bind fun _ =>
      (h.change p (by exact fun _ => ⟨rfl, rfl, rfl⟩)).bind fun _ => last]
omit h in
theorem Plain.cosignFrame (k own msg roles x) (h : Plain (p, k) I) : Keeps cnt I I (cosignFrame mac c p k own msg roles x) := by
  have rest : Keeps cnt I I (do
      let items ← Wire.orEnd p ((readItems true x).elim (throw .Malformed) pure)
      if x.head? = some 1 then Wire.endSession p
      Code.cosignSession mac c p k msg roles x items) := by
    refine (h.orEnd p (by cases readItems true x; exacts [.throw _, .pure _])).bind fun items => ?_
    have mid := Plain.cosignSession mac c p pays k msg roles x items h
    dsimp only
    split_ifs
    exacts [(h.endSession p).bind fun _ => mid, mid]
  rw [cosignFrame_eq]
  cases own
  exacts [(h.endSession p).bind fun _ => Keeps.throw_bind _ _, rest]
omit h in
theorem Plain.cosign (f : Forgets I) (k own msg roles x) (h : Plain (p, k) I) : Keeps cnt I I (cosign mac c p k own msg roles x) :=
  keeps_thenForget p f (Plain.cosignFrame mac c p pays k own msg roles x h)

end Refine.Nunatak.Code
