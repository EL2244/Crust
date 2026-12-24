import Graupel.Witness.RunWon
/-! # Graupel: an honest run, and the rule on opened messages -/
noncomputable section
namespace Graupel.Control
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} {F : Primitives E} {T N n run : ℕ} {C S : Finset Party} {g : (z : Oracle) → z.Ans} {β : Type}
  {pub : Table} {cmd cmd' : Party → ℕ → Command types → Prop} {x : Command types ⊕ Input} {w : Conf F T N}

/-! ## One round with all signers -/
theorem round_all (h : Shape pub C n cmd w.log) (small : n ≤ 2 ^ 30) (good : ∀ j ∈ S, j ∉ C)
    (fresh : x.isLeft → ∀ j c, ¬ cmd j run c) (more : ∀ i r c, cmd i r c → cmd' i r c) (u : ∀ j ∈ S, ∀ c, x = .inl c → cmd' j run c)
    {Q : Party → Output × State E → Prop} (spec : ∀ j ∈ S, ∃ x', input (w.state j).secrets x = some x' ∧
      Sure (answers F g (w.state j).secrets.keys) (step (w.state j) run x') (Q j)) :
    Plays g (round F T N run x S.toList) w fun r => Shape pub C (n + 128) cmd' r.2.log ∧
      (∀ j ∈ S, ∃ o, r.1 j = some o ∧ Q j (o, r.2.state j) ∧ .step j run x o (notes o) ∈ r.2.log.events) ∧
      (∀ j ∉ S, r.1 j = none) ∧ w.log.events ⊆ r.2.log.events := by
  have len : S.toList.length ≤ 128 := by simpa using card_le_univ S
  refine Sure.mono (Sure.and (round_shape S.toList (h.more le_rfl more) fun j m => u j (mem_toList.1 m))
    (round_steps S.toList S.nodup_toList (fun j m c => good j (mem_toList.1 m) ((h.corrupt j).1 c))
      (fun l j _ c s => fresh l j c (h.started _ _ _ s)) (by have := h.short; omega) fun j m => spec j (mem_toList.1 m))) ?_
  rintro r ⟨a, b, c, d⟩
  exact ⟨a.more (by omega) fun _ _ _ => id, fun j m => b j (mem_toList.2 m), fun j m => (c j (mt mem_toList.1 m)).1, d⟩
theorem round_message {y : Input} (h : Shape pub C n cmd w.log) (small : n ≤ 2 ^ 30) (good : ∀ j ∈ S, j ∉ C)
    {Q : Party → Output × State E → Prop} (spec : ∀ j ∈ S, ∃ x', input (w.state j).secrets (.inr y) = some x' ∧
      Sure (answers F g (w.state j).secrets.keys) (step (w.state j) run x') (Q j)) :
    Plays g (round F T N run (.inr y) S.toList) w fun r => Shape pub C (n + 128) cmd r.2.log ∧
      (∀ j ∈ S, ∃ o, r.1 j = some o ∧ Q j (o, r.2.state j) ∧ .step j run (.inr y) o (notes o) ∈ r.2.log.events) ∧
      (∀ j ∉ S, r.1 j = none) ∧ w.log.events ⊆ r.2.log.events :=
  round_all (x := .inr y) h small good (fun u => by cases u) (fun _ _ _ => id) (fun _ _ _ u => by cases u) spec
theorem on_of {L : ByParty β} (yes : ∀ j ∈ S, (L j).isSome) (no : ∀ j ∉ S, L j = none) : On (· ∈ S) L := fun j =>
  ⟨fun s => by_contra fun m => by simp [no j m] at s, yes j⟩

/-! ## The batch -/
variable {t : Task} {I : Finset Attempt} {msg : Bytes} (D : Dealt) (passes : ∀ id, E.passes (E.eval D.table (g (.streams id))))
  (few : #C < T) (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C)
/-- The only command so far starts the batch in run 0. -/
def Began (t : Task) (_ : Party) (run : ℕ) (c : Command types) : Prop := run = 0 ∧ c = .other (.inl t)
variable (g T N) in
/-- Party j holds the batch, and the bodies list its commitments. -/
structure Ready (t : Task) (rid view : Digest) (x : Bodies) (j : Party) (kept : ByAttempt (Kept E)) (s : State E) : Prop where
  (secrets : s.secrets = (D.state E T N j).secrets) (idle : s.run 1 = .idle) (batch : s.batch rid = some (.ready t view x kept))
  (has : ∀ a, (kept a).isSome ↔ t.Has a) (fit : ∀ a, ∀ v ∈ kept a, (x a).2 j = some (g (.wCommit rid a j v.opener)).1)
include passes few many good
theorem plays_prepare : Plays g (prepare F T N t) (D.start F C) fun r => Shape D.table C 640 (Began t) r.2.log ∧
    ∃ view, ∀ j ∈ t.signers, ∃ kept, Ready T N g D t r.1.1 view r.1.2 j kept (r.2.state j) := by
  have bad j m := (good j m).2
  obtain ⟨j₀, m₀, head⟩ : ∃ j ∈ t.signers, t.signers.toList.head? = some j := by
    cases e : t.signers.toList with
    | nil => simp [toList_eq_nil.1 e] at many; omega
    | cons j l => exact ⟨j, mem_toList.1 (e ▸ .head _), rfl⟩
  unfold prepare
  refine Plays.bind (round_all (cmd' := Began t) (shape_start D) (by omega) bad (fun _ _ _ => id) nofun
    (fun _ _ _ e => ⟨rfl, (Sum.inl.inj e).symm⟩) fun j m => ⟨_, rfl, step_start (tid := F.hash (.task D.handle t)) rfl
      ⟨m, many, fun j m => (good j m).1⟩ rfl⟩) ?_
  rintro ⟨r, w⟩ ⟨sh, yes, no, -⟩
  have one j (m : j ∈ t.signers) : ∃ u : Seed × Opener, let c := (g (.coinCommit (F.hash (.task D.handle t)) j u.2)).1
      r j = some (.coinCommitment c) ∧
        w.state j = (D.state E T N j).put 0 (.coinCommitted t u.1 (F.hash (.task D.handle t)) u.2 c) :=
    (yes j m).elim fun _ u => u.2.1.imp fun _ e => ⟨u.1.trans (congrArg (some ·.1) e), congrArg (·.2) e⟩
  choose! u hr hw using one
  dsimp only at no sh ⊢
  generalize eL : (fun j => commitmentIn (r j)) = L
  have hL j (m : j ∈ t.signers) : L j = some (g (.coinCommit (F.hash (.task D.handle t)) j (u j).2)).1 := by
    rw [← eL]; exact congrArg commitmentIn (hr j m)
  have onL : On (· ∈ t.signers) L := on_of (fun j m => by rw [hL j m]; rfl) fun j m => by rw [← eL]; exact congrArg commitmentIn (no j m)
  refine Plays.bind (round_message (Q := fun j y => y = (.coinOpener (u j).2, State.put (w.state j) 0 (.coinOpened t (u j).1 _ (u j).2 L)))
    sh (by omega) bad
    fun j m => ⟨_, rfl, step_commitments (by rw [hw j m]; rfl) ⟨onL, by rw [hw j m]; exact hL j m⟩⟩) ?_
  rintro ⟨r, w'⟩ ⟨sh, yes, no, -⟩
  have hr j (m : j ∈ t.signers) : r j = some (.coinOpener (u j).2) := (yes j m).elim fun _ v => v.1.trans (congrArg (some ·.1) v.2.1)
  have hw' j (m : j ∈ t.signers) : w'.state j = State.put (w.state j) 0 (.coinOpened t (u j).1 (F.hash (.task D.handle t)) (u j).2 L) :=
    (yes j m).elim fun _ v => congrArg (·.2) v.2.1
  have id' j (m : j ∈ t.signers) : (w'.state j).secrets = (D.state E T N j).secrets := by rw [hw' j m, hw j m]; rfl
  dsimp only at no sh ⊢
  generalize eo : (fun j => openerIn (r j)) = o
  have ho j (m : j ∈ t.signers) : o j = some (u j).2 := by rw [← eo]; exact congrArg openerIn (hr j m)
  have ono : On (· ∈ t.signers) o := on_of (fun j m => by rw [ho j m]; rfl) fun j m => by rw [← eo]; exact congrArg openerIn (no j m)
  generalize erid : batchId F g D.table t (F.hash (.task D.handle t)) L o = rid
  refine Plays.bind (round_message sh (by omega) bad fun j m => ⟨_, rfl, step_openers (rid := rid)
    (by rw [hw' j m]; rfl) ⟨ono, by rw [id' j m]; exact ho j m⟩ (fun i n => by rw [ho i n]; exact hL i n) (by rw [id' j m]; exact passes)
    (fun _ => by rw [hw' j m, hw j m]; rfl) (by rw [id' j m]; exact erid.symm)⟩) ?_
  rintro ⟨r, w''⟩ ⟨sh, yes, no, -⟩
  have one j (m : j ∈ t.signers) : ∃ k : ByAttempt (Kept E × Digest × Rounded),
      r j = some (.commitments rid fun a => (k a).map (·.2)) ∧ w''.state j = (State.put (w'.state j) 0 (.bound rid)).store rid
        (.committed t fun a => (k a).map fun v => (v.1, v.2.1)) ∧
      ∀ a, ((k a).isSome ↔ t.Has a) ∧ ∀ v ∈ k a, v.2.1 = (g (.wCommit rid a j v.1.opener)).1 :=
    (yes j m).elim fun _ u => u.2.1.imp fun _ e => ⟨u.1.trans (congrArg (some ·.1) e.1), congrArg (·.2) e.1,
      by have := e.2; rw [id' j m] at this; exact this⟩
  choose! k hr hw'' hk using one
  dsimp only at no sh ⊢
  have hy j (m : j ∈ t.signers) : batchIn (r j) = (rid, fun a => (k j a).map (·.2)) := congrArg batchIn (hr j m)
  have hn j (m : j ∉ t.signers) : batchIn (r j) = (0, fun _ => none) := congrArg batchIn (no j m)
  rw [head, Option.bind_some, hy j₀ m₀]
  generalize ex : (fun a => (∑ j, (((batchIn (r j)).2 a).map (·.2)).getD 0, fun j => ((batchIn (r j)).2 a).map (·.1)) : Bodies) = x
  have hx a j (m : j ∈ t.signers) : (x a).2 j = (k j a).map (·.2.1) := by simp [← ex, hy j m, Function.comp_def]
  have same j (m : j ∈ t.signers) : (w''.state j).secrets = (D.state E T N j).secrets := by rw [hw'' j m]; exact id' j m
  refine Plays.bind (round_message (Q := fun j y => y = (.done, (State.put (w''.state j) 0 .idle).store rid
      (.ready t (F.hash (.bodies rid x)) x fun a => (k j a).map (·.1)))) sh (by omega) bad
    fun j m => ⟨_, rfl, (step_bodies (t := t) (kept := fun a => (k j a).map fun v => (v.1, v.2.1)) (by rw [hw'' j m]; rfl)
      (by rw [hw'' j m]; exact update_self ..) fun a => ⟨fun i => ?_, ?_⟩).mono (by simp [Function.comp_def])⟩) ?_
  · by_cases n : i ∈ t.signers
    · simp [hx a i n, (hk i n a).1, n]
    · simp [← ex, hn i n, n]
  · rw [same j m]
    cases e : k j a with
    | some v => exact (hx a j m).trans (by rw [e]; rfl)
    | none =>
      have out : ¬ t.Has a := fun h => by simpa [e] using (hk j m a).1.2 h
      show (x a).1 = 0
      rw [← ex]
      dsimp only
      refine sum_eq_zero fun i _ => ?_
      by_cases n : i ∈ t.signers
      · simp [hy i n, Option.not_isSome_iff_eq_none.1 (mt (hk i n a).1.1 out)]
      · simp [hn i n]
  rintro ⟨r, v⟩ ⟨sh, yes, -, -⟩
  refine ⟨sh.more (by omega) fun _ _ _ => id, F.hash (.bodies rid x), fun j m => ⟨fun a => (k j a).map (·.1), ?_⟩⟩
  have e : v.state j = (State.put (w''.state j) 0 .idle).store rid (.ready t (F.hash (.bodies rid x)) x fun a => (k j a).map (·.1)) :=
    (yes j m).elim fun _ u => congrArg (·.2) u.2.1
  dsimp only
  rw [e]
  refine ⟨same j m, by rw [hw'' j m, hw' j m, hw j m]; rfl, update_self .., fun a => by simpa using (hk j m a).1, fun a y my => ?_⟩
  obtain ⟨z, mz, rfl⟩ := Option.map_eq_some_iff.1 my
  rw [hx a j m, mz]
  exact congrArg some ((hk j m a).2 z mz)

/-! ## The request -/
variable (T N) in
/-- The commands so far start the batch in run 0, or give the request to a party of l in run 1. -/
def Asked (pk : PK) (t : Task) (rid : Digest) (I : Finset Attempt) (msg : Bytes) (l : Finset Party) (i : Party) (run : ℕ)
    (c : Command types) : Prop := Began t i run c ∨ i ∈ l ∧ c = .sign (request T N pk t rid I msg)
theorem requested_shape (l : Finset Party) : Plays g (requested F T N D.table.pk t I msg l.toList) (D.start F C) fun r =>
    ∃ n, Shape D.table C n (Asked T N D.table.pk t r.1.1.1 I msg l) r.2.log :=
  (plays_prepare D passes few many good).bind fun r h => Plays.map (Sure.mono (round_shape
    (cmd := Asked T N D.table.pk t r.1.1 I msg l) l.toList (h.1.more le_rfl fun _ _ _ => .inl)
    fun _ m _ e => .inr ⟨mem_toList.1 m, (Sum.inl.inj e).symm⟩) fun _ s => ⟨_, s⟩)
variable (F g T N) in
/-- Party j has opened the attempts of I on the view, and r holds its reply. -/
structure Opened (t : Task) (I : Finset Attempt) (msg : Bytes) (rid view : Digest) (x : Bodies) (j : Party)
    (kept : ByAttempt (Kept E)) (r : Option Output) (w : Conf F T N) : Prop where
  (secrets : (w.state j).secrets = (D.state E T N j).secrets) (alive : State.Alive (w.state j) rid)
  (run : (w.state j).run 1 = .opened t rid view (digestOf g D.table.pk msg) x kept) (has : ∀ a, (kept a).isSome ↔ a ∈ I)
  (fit : ∀ a, ∀ v ∈ kept a, (x a).2 j = some (g (.wCommit rid a j v.opener)).1)
  (reply : let keys := (D.state E T N j).secrets.keys
    r = some (.openers view (fun a => ((kept a).map (·.opener)).map (xor · (maskOf F g keys j t.signers view a)))
      (gates F keys j t.signers view id)))
  (released : w.log.Released view j (request T N D.table.pk t rid I msg))
variable (any : I.Nonempty) (has : ∀ a ∈ I, t.Has a)
include any has
theorem plays_requested : Plays g (requested F T N D.table.pk t I msg t.signers.toList) (D.start F C) fun r =>
    Shape D.table C 768 (Asked T N D.table.pk t r.1.1.1 I msg t.signers) r.2.log ∧ (∀ j ∉ t.signers, r.1.2 j = none) ∧
    ∃ view, ∀ j ∈ t.signers, ∃ kept, Opened F T N g D t I msg r.1.1.1 view r.1.1.2 j kept (r.1.2 j) r.2 := by
  refine (plays_prepare D passes few many good).bind ?_
  rintro ⟨⟨rid, x⟩, w⟩ ⟨sh, view, h⟩
  choose! k h using h
  dsimp only at sh h ⊢
  refine Plays.map (Sure.mono (round_all (cmd' := Asked T N D.table.pk t rid I msg t.signers) sh (by omega) (fun j m => (good j m).2)
    (fun _ _ _ u => by cases u.1) (fun _ _ _ => .inl) (fun _ m _ e => .inr ⟨m, (Sum.inl.inj e).symm⟩)
    fun j m => ⟨.sign t.signers rid I msg, by rw [(h j m).secrets]; exact if_pos rfl, step_sign (μ := digestOf g D.table.pk msg)
      (h j m).idle (h j m).batch ⟨any, fun a u => ((h j m).has a).2 (has a u)⟩ (by rw [(h j m).secrets]; rfl) rfl⟩) ?_)
  rintro ⟨r, v⟩ ⟨sh, yes, no, -⟩
  refine ⟨sh, no, F.hash (.request view I (digestOf g D.table.pk msg)), fun j m => ⟨fun a => if a ∈ I then k j a else none, ?_⟩⟩
  obtain ⟨_, e, q, ev⟩ := yes j m
  obtain ⟨rfl, q'⟩ := Prod.mk.inj q
  dsimp only at q' e ev ⊢
  refine ⟨by rw [q']; exact (h j m).secrets, by rw [q']; exact ⟨_, _, _, _, update_self ..⟩, by rw [q']; rfl,
    fun a => ?_, fun a y u => ?_, by rw [(h j m).secrets] at e; exact e, j, rfl, 1, ⟨_, _, ev⟩, _, _, _, ev, .head _⟩
  · by_cases u : a ∈ I <;> simp [u, (h j m).has a, has a]
  · exact (h j m).fit a y (by split_ifs at u; exacts [u, nomatch u])
omit passes few many good any has
theorem xor_xor {n : ℕ} (a b : Fin n → Fin 256) : xor (xor a b) b = a := funext fun i => by
  have val (x y : Fin 256) : (x ^^^ y).val = x.val ^^^ y.val := Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) x.2 y.2)
  exact Fin.ext (by rw [xor, xor, val, val, Nat.xor_xor_cancel_right])
/-- The coordinator recovers the openers of all signers. -/
theorem sure_unmask {rid view x keys} {r : ByParty Output} {k : Party → ByAttempt (Kept E)} (no : ∀ j ∉ t.signers, r j = none)
    (h : ∀ j ∈ t.signers, Opened F T N g D t I msg rid view x j (k j) (r j) w) (j a) :
    Sure (answers F g keys) (unmask r j a) (· = if j ∈ t.signers then (k j a).map (·.opener) else none) := by
  unfold unmask
  split_ifs with m
  · have key : (fun i => (openersIn (r i)).2.2 j) = gates F (D.state E T N j).secrets.keys j t.signers view fun _ => j := by
      funext i
      by_cases n : i ∈ t.signers
      · rw [(h i n).reply]
        dsimp only [openersIn, gates, Dealt.state, id]
        rw [min_comm i j, max_comm i j]
        simp [m, n, eq_comm]
      · simp [no i n, openersIn, gates, n]
    rw [key, (h j m).reply]
    dsimp only [openersIn]
    cases k j a
    exacts [rfl, congrArg some (xor_xor ..)]
  · rw [no j m]; rfl

include passes few many good any has in
theorem plays_signing : Plays g (signing F T N D.table.pk t I msg) (D.start F C) fun r =>
    Sure g (completed F T N t I msg r.1 r.2) id := by
  have bad j m := (good j m).2
  unfold signing
  refine (plays_requested D passes few many good any has).bind ?_
  rintro ⟨⟨⟨rid, x⟩, r⟩, w⟩ ⟨sh, no, view, h⟩
  choose! k h using h
  dsimp only at sh no h ⊢
  refine (plays_asks (sure_code (sure_each_eq fun a => sure_each_eq fun j => sure_unmask D no h j a)) w).bind ?_
  rintro ⟨o, _⟩ ⟨eo, rfl⟩
  have ho a j (m : j ∈ t.signers) : o a j = (k j a).map (·.opener) := (congrFun₂ eo a j).trans (if_pos m)
  have ho' a j (m : j ∉ t.signers) : o a j = none := (congrFun₂ eo a j).trans (if_neg m)
  have fit a (u : a ∈ I) j (m : j ∈ t.signers) : (x a).2 j = some (g (.wCommit rid a j ((o a j).getD 0))).1 := by
    obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (((h j m).has a).2 u)
    rw [ho a j m, e]; exact (h j m).fit a v e
  clear eo
  refine (plays_asks (sure_code (sure_digest ..)) _).bind ?_
  rintro ⟨_, _⟩ ⟨rfl, rfl⟩
  refine (plays_asks (sure_code (sure_each_eq (v := fun a => if a ∈ I then
    chosen g D.table.pk.A (digestOf g D.table.pk msg) t.signers rid x o a else none) fun a => ?_)) _).bind ?_
  · split_ifs with u
    · with_reducible refine Sure.next (sure_openAll (fun _ _ => sure_oracle _) (fit a u)) ?_
      delta chosen
      dsimp only
      with_reducible exact sure_pick ..
    · rfl
  rintro ⟨c, w⟩ ⟨ec, rfl⟩
  dsimp only at ec ⊢
  refine (round_message sh (by omega) bad fun j m => ⟨_, rfl, step_opened (h j m).run (h j m).alive (fun a => ⟨fun i => ?_,
    fun v e => ?_⟩) fun a u => fit a (((h j m).has a).1 u)⟩).bind ?_
  · by_cases n : i ∈ t.signers
    · simp [ho a i n, (h i n).has, (h j m).has, n]
    · simp [ho' a i n, n]
  · rw [(h j m).secrets]; exact (ho a j m).trans (by rw [e]; rfl)
  rintro ⟨r', w'⟩ ⟨sh', yes, -, grows⟩
  have told j (m : j ∈ t.signers) : ∃ view' live, (w'.state j).run 1 = .told t rid view' live ∧ State.Alive (w'.state j) rid ∧
      ∀ a, (live a).isSome ↔ (c a).isSome := by
    obtain ⟨_, -, ⟨view', live, e, u⟩, -⟩ := yes j m
    dsimp only at e
    refine ⟨view', live, by rw [e]; rfl, by rw [e]; exact (h j m).alive, fun a => ?_⟩
    rw [u a, (h j m).has, (h j m).secrets, ec]
    by_cases n : a ∈ I <;> simp [n, Dealt.state, Table.pk]
  choose! view' live run alive hl using told
  refine Plays.map (Sure.mono (round_message sh' (by omega) bad fun j m => ⟨_, rfl, step_told (run j m) (alive j m)
    fun a => by simp [hl j m]⟩) ?_)
  rintro ⟨r'', v⟩ ⟨sh'', yes, -, grows'⟩
  refine ⟨view, fun j m => ⟨?_, ?_⟩⟩
  · obtain ⟨i, e, n, ⟨_, _, s⟩, _, _, _, u, u'⟩ := (h j m).released
    rw [sh''.pub]
    exact ⟨i, e, n, ⟨_, _, grows' (grows s)⟩, _, _, _, grows' (grows u), u'⟩
  · obtain ⟨_, e, ⟨y, rfl, u⟩, -⟩ := yes j m
    exact ⟨y, e, fun a => by simpa using u a⟩

/-! ## The claims -/
theorem runs : Runs := fun E F T N C t I msg few many good any has => by
  refine ⟨fun passes => ?_, fun passes => chance_one _ fun g => sure_game fun D _ _ =>
    plays_signing D (fun _ => passes ..) few many good any has⟩
  choose f hf using passes
  obtain ⟨g, m⟩ := may_game (C := C) (win := completed F T N t I msg) (A := fun y => signing F T N y.1.pk t I msg) f
    fun _ D _ e => plays_signing D (fun id => e id ▸ hf _) few many good any has
  exact chance_pos _ (law_full g) m
theorem counts : Counts := fun E F T N C t I msg few many good any has passes => by
  refine ⟨chance_zero _ fun g => sure_game fun D _ _ => (plays_requested D (fun _ => passes ..) few many good any has).bind ?_,
    fun j m => chance_one _ fun g => sure_game fun D _ opens => (requested_shape D (fun _ => passes ..) few many good _).bind ?_⟩
  · rintro ⟨⟨⟨rid, x⟩, r⟩, w⟩ ⟨sh, -, view, h⟩
    refine Sure.mono (plays_breaker _) ?_
    rintro _ ⟨e, e'⟩
    rw [e, e']
    refine sure_map.2 (sure_all _ fun _ u => u.2 view _ .first ⟨request T N D.table.pk t rid I msg, ⟨rfl, rfl⟩,
      many.trans (card_le_card fun i n => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (good i n).1⟩, .inl ?_⟩), fun i n _ => ?_,
      fun _ c _ ⟨_, i, e, _, s, _⟩ => ⟨?_, nofun⟩⟩)
    iterate 2 exact (h i n).elim fun _ u => u.released
    rcases sh.started _ _ _ s with ⟨-, u⟩ | ⟨m, -⟩
    · cases u
    · exact e ▸ m
  · rintro ⟨⟨⟨rid, x⟩, r⟩, w⟩ ⟨n, sh⟩
    refine Sure.mono (plays_breaker _) ?_
    rintro _ ⟨e, e'⟩
    rw [e, e']
    refine sure_wins sh few opens (by rintro _ _ _ _ _ (⟨-, u⟩ | ⟨-, u⟩) <;> cases u) ?_
    rintro _ _ _ (⟨-, u⟩ | ⟨-, u⟩) <;> cases u
    exact ⟨j, m, (good j m).2, fun _ u => u.elim (fun u => by cases u.2) fun u => notMem_erase _ _ u.1⟩
end Graupel.Control
