import Graupel.Witness.Builds.Twin
import Graupel.Witness.Builds.Value.Num
open Graupel.Proof
/-! # Graupel: the run of the coordinator that reads the shares of v, for fixed answers of the oracles -/
noncomputable section
namespace Graupel.Builds.Value
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live
variable {E : Evaluator} {F : Primitives E} {g : (z : Oracle) → z.Ans} {msg : Bytes}

/-! ## The parts of the game -/
/-- The openers for step W2 and the challenges. -/
abbrev Seen := (Attempt → ByParty Opener) × ByAttempt Pick
variable (F msg) in
/-- The coordinator from step W1 on. -/
def rest (pk : PK) (b : Digest × Bodies) : Player F 2 4 Seen := do
  let run {β : Type} (p : Code E β) := asks F 2 4 (p.via (primitives F fun _ => 0))
  let r ← Control.round F 2 4 1 (.inl (.sign (request 2 4 pk pair b.1 univ msg))) pair.signers.toList
  let o ← run (each 56 fun a => each 128 fun j => unmask r j a)
  let μ ← run (digest shake pk msg)
  (o, ·) <$> run (each 56 fun a => openAll pair.signers (fun j o => oracle (.wCommit b.1 a j o)) (b.2 a).2 (o a) >>= fun
    | none => pure none
    | some streams => pickChallenge pk.A μ ((b.2 a).1 - ∑ j ∈ pair.signers, (streams j).getD 0))
theorem opening_eq (pk) : opening F pk msg = prepare F 2 4 pair >>= rest F msg pk :=
  (Text.then_assoc ..).trans (bind_congr fun _ => Text.map_then ..)
variable (F) in
/-- The dealer's keys with the corrupt share, what the coordinator holds, and the state of the game. -/
abbrev Point (α : Type) := (Keys × RQ) × α × Conf F 2 4
variable (F) in
/-- The dealer, and then the coordinator's program p. -/
def dealThen {α : Type} (p : PK → Player F 2 4 α) : Prog Oracle Oracle.Ans (Point F α) := do
  let κ ← keyGen; let a ← sample (unif (Fin (2 - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  ((κ, (dealt F 2 4 κ a K 3).share), ·) <$> (p κ.table.pk).serve (model F 2 4).answer ((dealtBy F 2 4 κ a K).start F {3})
variable (F msg) in
def front : Prog Oracle Oracle.Ans (Point F Seen) := dealThen F (opening F · msg)
variable (F) in
def tail (win : Event E) (y : Point F Seen) : Prog Oracle Oracle.Ans Prop :=
  (fun z => win (guess y.1.2 y.2.1.2 z.1) z.2.state) <$>
    (Control.round F 2 4 1 (.inr (.openers y.2.1.1)) pair.signers.toList).serve (model F 2 4).answer y.2.2
theorem game_eq (win) : game F win msg = front F msg >>= tail F win := by
  simp only [game, Model.game, Model.play, show (scheme F 2 4).setup = (fun d => (d.1, d.2, ())) <$> deal F 2 4 from rfl,
    deal, front, dealThen, LawfulMonad.bind_assoc, map_eq_pure_bind, pure_bind]
  refine (LawfulMonad.bind_assoc ..).trans ((LawfulMonad.bind_assoc ..).trans (bind_congr fun κ => (LawfulMonad.bind_assoc ..).trans
    (bind_congr fun a => (LawfulMonad.bind_assoc ..).trans (bind_congr fun K => (pure_bind ..).trans ?_))))
  dsimp only
  rw [if_pos (mem_singleton_self _)]
  show (spy F κ.table.pk (dealt F 2 4 κ a K 3).share msg).serve _ ((dealtBy F 2 4 κ a K).start F {3}) >>= _ = _
  rw [spy, Text.serve_then, LawfulMonad.bind_assoc]
  refine bind_congr fun r => ?_
  rw [Text.serve_map, Text.map_then]
  rfl
theorem few : #({3} : Finset Party) < 2 := by decide
theorem many : 2 ≤ #pair.signers := by decide
theorem good : ∀ j ∈ pair.signers, j.val < 4 ∧ j ∉ ({3} : Finset Party) := by decide
theorem has (a : Attempt) : pair.Has a := a.2
theorem first : (0 : Party) ∈ pair.signers := by decide
theorem second : (1 : Party) ∈ pair.signers := by decide

/-! ## The run up to step W1 -/
variable (F) in
/-- The rounded w of attempt a, from what the signers keep of the batch rid. -/
def rounded (s : Party → State E) (rid : Digest) (a : Attempt) : Rounded := ∑ j ∈ pair.signers, match (s j).batch rid with
  | some (.ready _ _ _ kept) => ((kept a).map fun k => maskedW F (s j).secrets pair.signers k.string rid a k.block).getD 0
  | _ => 0
variable (F g) in
/-- The batch is ready at both signers. -/
def Prepared (D : Dealt) (b : Digest × Bodies) (w : Conf F 2 4) : Prop := Shape D.table {3} 640 (Began pair) w.log ∧
  ∃ view blocks u, Live.Batch F 2 4 g D pair b.1 b.2 blocks u ∧ ∀ j ∈ pair.signers,
    Ready 2 4 g D pair b.1 view b.2 j (fun a => (made F 2 4 g D pair b.1 blocks u j a).map (·.1)) (w.state j)
variable (F g msg) in
/-- Both signers have opened all attempts, and the coordinator holds the openers and the challenges. -/
structure Poised (D : Dealt) (r : Seen) (w : Conf F 2 4) (rid view : Digest) (x : Bodies) (k : Party → Attempt → Kept E) : Prop where
  shape : ∃ cmd, Shape D.table {3} 768 cmd w.log
  secrets : ∀ j ∈ pair.signers, (w.state j).secrets = (D.state E 2 4 j).secrets
  alive : ∀ j ∈ pair.signers, State.Alive (w.state j) rid
  run : ∀ j ∈ pair.signers, (w.state j).run 1 = .opened pair rid view (digestOf g D.table.pk msg) x fun a => some (k j a)
  openers : ∀ a j, r.1 a j = if j ∈ pair.signers then some (k j a).opener else none
  fit : ∀ a, ∀ j ∈ pair.signers, (x a).2 j = some (g (.wCommit rid a j ((r.1 a j).getD 0))).1
  picks : ∀ a, r.2 a = chosen g D.table.A (digestOf g D.table.pk msg) pair.signers rid x r.1 a
  blocks : ∀ a, ∃ α, E.passes (E.eval D.table α) ∧ ∀ j ∈ pair.signers, (k j a).block = E.eval D.table α
theorem plays_next {α β : Type} {p : Prog Oracle Oracle.Ans α} {f : α → Player F 2 4 β} {w P P'} (h : Sure g p P)
    (h' : ∀ a, P a → Plays g (f a) w P') : Plays g (asks F 2 4 p >>= f) w P' :=
  (plays_asks h w).bind fun y e => e.2 ▸ h' y.1 e.1
theorem plays_last {α β : Type} {p : Prog Oracle Oracle.Ans α} {f : α → β} {w : Conf F 2 4} {P P'} (h : Sure g p P)
    (h' : ∀ a, P a → P' (f a, w)) : Plays g (f <$> asks F 2 4 p) w P' := plays_next h h'
theorem plays_rest {D : Dealt} {b w} (h : Prepared F g D b w) : Plays g (rest F msg D.table.pk b) w fun r =>
    (∃ view k, Poised F g msg D r.1 r.2 b.1 view b.2 k) ∧
      ∀ a, r.1.2 a = pickOf g D.table.A (digestOf g D.table.pk msg) (rounded F w.state b.1 a) := by
  obtain ⟨rid, x⟩ := b
  obtain ⟨sh, view, blocks, u, batch, h⟩ := h
  dsimp only at batch h ⊢
  have some (a : Attempt) : ∃ b, blocks[a.val / 7]? = some b := by
    have := ((h 0 first).has a).2 (has a)
    rw [made, Option.isSome_map, Option.isSome_map] at this
    exact Option.isSome_iff_exists.1 this
  choose b eb using some
  let k (j : Party) (a : Attempt) := keptOf F (D.state E 2 4 j).secrets pair.signers (u j) rid a (b a)
  have kept j : (fun a => (made F 2 4 g D pair rid blocks u j a).map (·.1)) = fun a => some (k j a) := funext fun a => by
    rw [made, eb, Option.map_some, Option.map_some, committed_kept]
  simp only [kept] at h
  have sum a : rounded F w.state rid a = ∑ j ∈ pair.signers, maskedW F (D.state E 2 4 j).secrets pair.signers (u j) rid a (b a) :=
    sum_congr rfl fun j m => by rw [(h j m).batch, (h j m).secrets]; rfl
  unfold rest
  refine Plays.bind (round_all (cmd' := Asked 2 4 D.table.pk pair rid univ msg pair.signers) sh (by omega) (fun j m => (good j m).2)
    (fun _ _ _ u => by cases u.1) (fun _ _ _ => .inl) (fun _ m _ e => .inr ⟨m, (Sum.inl.inj e).symm⟩)
    fun j m => ⟨.sign pair.signers rid univ msg, by rw [(h j m).secrets]; exact if_pos rfl, step_sign (μ := digestOf g D.table.pk msg)
      (h j m).idle (h j m).batch ⟨univ_nonempty, fun a _ => rfl⟩ (by rw [(h j m).secrets]; rfl) rfl⟩) ?_
  rintro ⟨r, v⟩ ⟨sh, yes, no, -⟩
  have opened j (m : j ∈ pair.signers) : Opened F 2 4 g D pair univ msg rid (F.hash (.request view univ (digestOf g D.table.pk msg)))
      x j (fun a => some (k j a)) (r j) v := by
    obtain ⟨_, e, q, ev⟩ := yes j m
    obtain ⟨rfl, q'⟩ := Prod.mk.inj q
    simp only [mem_univ, if_true] at q' e ev
    exact ⟨by rw [q']; exact (h j m).secrets, by rw [q']; exact ⟨_, _, _, _, update_self ..⟩, by rw [q']; rfl,
      fun a => iff_of_true rfl (mem_univ a), (h j m).fit, by rw [(h j m).secrets] at e; exact e, j, rfl, 1, ⟨_, _, ev⟩, _, _, _, ev, .head _⟩
  dsimp only at sh no ⊢
  refine plays_next (sure_code (sure_each_eq fun a => sure_each_eq fun j => sure_unmask D no opened j a)) fun o eo => ?_
  have ho a j : o a j = if j ∈ pair.signers then some (k j a).opener else none := congrFun₂ eo a j
  have fit a j (m : j ∈ pair.signers) : (x a).2 j = some (g (.wCommit rid a j ((o a j).getD 0))).1 := by
    rw [ho, if_pos m]; exact (opened j m).fit a _ rfl
  clear eo
  with_reducible refine plays_next (sure_code (sure_digest ..)) fun μ eμ => ?_
  subst eμ
  rw [show D.table.pk.A = D.table.A from rfl]
  with_reducible refine plays_last (sure_code (sure_each_eq (v := fun a =>
    chosen g D.table.A (digestOf g D.table.pk msg) pair.signers rid x o a) fun a => ?_)) fun c ec => ?_
  · with_reducible refine Sure.next (sure_openAll (fun _ _ => sure_oracle _) (fit a)) ?_
    delta chosen
    dsimp only
    with_reducible exact sure_pick ..
  refine ⟨⟨_, k, ⟨_, sh⟩, fun j m => (opened j m).secrets, fun j m => (opened j m).alive, fun j m => (opened j m).run, ho, fit,
    congrFun ec, fun a => ?_⟩, fun a => ?_⟩
  · obtain ⟨id, e⟩ := batch.streams _ (List.mem_of_getElem? (eb a))
    exact ⟨_, e ▸ batch.passes _ (List.mem_of_getElem? (eb a)), fun _ _ => e⟩
  · dsimp only
    rw [ec, sum]
    dsimp only
    rw [chosen, batch.bodies a, ← sum_sub_distrib]
    refine congrArg _ (sum_congr rfl fun j m => ?_)
    rw [made, eb, Option.map_some, Option.map_some, Option.getD_some, committed_body, streamsOf, if_pos m, ho a j, if_pos m]
    exact add_sub_cancel_left ..
theorem rest_failed {D : Dealt} {b w} (h : Failed g D pair w) : Plays g (rest F msg D.table.pk b) w fun r => Failed g D pair r.2 := by
  unfold rest
  refine Plays.bind (round_stuck (.inr rfl) (fun p _ e => ?_) _ _) fun v stuck => ?_
  · simp only [input, request] at e
    split_ifs at e; cases e
  iterate 2 with_reducible refine plays_next (sure_all (P := fun _ => True) _ fun _ => trivial) fun _ _ => ?_
  with_reducible refine plays_last (sure_all (P := fun _ => True) _ fun _ => trivial) fun _ _ => ?_
  exact ⟨h.1, fun j m => stuck j (h.2 j m)⟩
variable (F g msg) in
/-- What holds before step W2, for the dealer's draws a and K. -/
def After (y : Point F Seen) : Prop := (∀ i, |y.1.1.ok i| ≤ 1) ∧ ∃ a K, y.1.2 = (dealt F 2 4 y.1.1 a K 3).share ∧
  (Failed g (dealtBy F 2 4 y.1.1 a K) pair y.2.2 ∨ ∃ rid view x k, Poised F g msg (dealtBy F 2 4 y.1.1 a K) y.2.1 y.2.2 rid view x k)
theorem sure_front : Sure g (front F msg) (After F g msg) := by
  refine sure_short.bind fun κ short a _ K _ => sure_map.2 (Sure.mono (P := fun r => Failed g (dealtBy F 2 4 κ a K) pair r.2 ∨
    ∃ rid view x k, Poised F g msg (dealtBy F 2 4 κ a K) r.1 r.2 rid view x k) ?_ fun _ h => ⟨short, a, K, rfl, h⟩)
  dsimp only
  rw [opening_eq]
  refine (plays_batch (dealtBy F 2 4 κ a K) few many good).bind fun r h => ?_
  exact h.elim (fun h => (rest_failed h).mono fun _ => .inl) fun h => (plays_rest h).mono fun _ ⟨⟨_, _, u⟩, _⟩ => .inr ⟨_, _, _, _, u⟩

/-! ## One move -/
theorem answer_step (w : Conf F 2 4) (i n x) : (model F 2 4).answer (.step i n x) w = if Out.Allowed F 2 4 w i n x then
    sample (pure ()) >>= fun _ => (fun y => (some (y.1, notes y.1), Out.after F 2 4 w i n x y)) <$>
      (Out.moved (w.state i) n x).via (primitives F (w.state i : State E).secrets.keys) else pure (none, w) := by
  rw [Model.answer]
  refine if_congr .rfl (bind_congr fun _ => ?_) rfl
  have link {β : Type} (p : Prog Oracle Oracle.Ans β) (bad) :
      (onOracles p).serve ((scheme F 2 4).link bad i) w.shared = (·, w.shared) <$> p := by
    rw [onOracles, Text.serve_via, Text.serve_kept (r := call) fun _ => rfl, Common.via_self]
  show (onOracles _).serve _ _ >>= _ = _
  erw [link, Text.map_then]
  rw [show (fun a b : types.Id => propDecidable (a = b)) = instDecidableEqFin 128 from Subsingleton.elim ..]
  unfold Out.moved
  cases input (w.state i : State E).secrets x
  · rfl
  · exact Text.map_then ..
theorem round_idle {o} (l : List Party) (w : Conf F 2 4) (idle : ∀ j ∈ l, (w.state j).run 1 = .idle) :
    Plays g (Control.round F 2 4 1 (.inr (.openers o)) l) w fun r => r.2.state = w.state ∧ ∀ j, sharesIn (r.1 j) = fun _ => none := by
  induction l generalizing w with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons i l ih =>
    refine Sure.bind (P := fun r => r.2.state = w.state ∧ sharesIn (r.1.map (·.1)) = fun _ => none) ?_ fun r h =>
      Plays.map (Sure.mono (ih r.2 fun j m => h.1 ▸ idle j (.tail _ m)) fun z u => ⟨u.1.trans h.1, fun j => ?_⟩)
    · erw [answer_step]
      split_ifs
      swap; · exact ⟨rfl, rfl⟩
      have : Out.moved (w.state i) 1 (.inr (.openers o)) = pure (.refused, w.state i) := by
        show step _ 1 (.openers o) = _
        unfold step
        simp only [idle i (.head _)]
        rfl
      rw [this]
      exact fun _ _ => ⟨update_eq_self .., rfl⟩
    · by_cases e : j = i
      · subst e; dsimp only; rw [update_self]; exact h.2
      · dsimp only; rw [update_of_ne e]; exact u.2 j

/-! ## Step W2 -/
/-- The live attempts of a party that has opened, for the challenges c. -/
def liveAt (s : State E) (c : ByAttempt Pick) : ByAttempt (Kept E × Pick) := match s.run 1 with
  | .opened _ _ _ _ _ kept => fun a => (kept a).bind fun k => (c a).map (k, ·)
  | _ => fun _ => none
def viewAt (s : State E) : Digest := match s.run 1 with | .opened _ _ view .. => view | _ => 0
variable (F) in
/-- The guess, from the states before step W2. -/
def guessAt (share : RQ) (r : Seen) (s : Party → State E) : Guess := guess share r.2 fun j => some (.valueShares fun a =>
  (liveAt (s j) r.2 a).map (valueOf F (s j).secrets pair.signers (F.hash (.openers (viewAt (s j)) r.1)) a))
/-- The states s' after step W2, from the states s before it. -/
def Ended (r : Seen) (s s' : Party → State E) : Prop := ∀ j ∈ pair.signers, (s' j).secrets = (s j).secrets ∧ ∀ a,
  formed (s' j) a = (liveAt (s j) r.2 a).map fun k => E.valueAt (s j).secrets.id (s j).secrets.table k.1.block a.position k.2.2
theorem sure_tail {y : Point F Seen} (h : After F g msg y) (win : Event E) : Sure g (tail F win y) fun p =>
    ∃ s, Ended y.2.1 y.2.2.state s ∧ (p ↔ win (guessAt F y.1.2 y.2.1 y.2.2.state) s) := by
  obtain ⟨⟨κ, share⟩, ⟨o, c⟩, w⟩ := y
  obtain ⟨-, a, K, -, failed | ⟨rid, view, x, k, h⟩⟩ := h
  · have idle j (m : j ∈ pair.signers) : (w.state j).run 1 = .idle := (failed.2 j m).2.1
    refine sure_map.2 (Sure.mono (round_idle _ w fun j m => idle j (mem_toList.1 m)) fun z ⟨same, empty⟩ =>
      ⟨z.2.state, fun j m => ?_, iff_of_eq (congrArg (win · _) (funext fun a => ?_))⟩)
    · rw [same]
      exact ⟨rfl, fun a => by simp only [formed, liveAt, idle j m, Option.map_none]⟩
    · simp only [guess, guessAt, empty, liveAt, idle 0 first]
      cases c a <;> rfl
  dsimp only at h
  obtain ⟨cmd, sh⟩ := h.shape
  refine sure_map.2 (Sure.mono (round_message sh (by omega) (fun j m => (good j m).2) fun j m => ⟨_, rfl,
    step_values (h.run j m) (h.alive j m) (fun a => ⟨fun i => ?_, fun v e => ?_⟩) fun a _ => h.fit a⟩) ?_)
  · rw [h.openers a i]
    by_cases n : i ∈ pair.signers <;> simp [n]
  · rw [h.secrets j m, ← Option.some.inj e]
    exact (h.openers a j).trans (if_pos m)
  rintro ⟨z, w'⟩ ⟨-, yes, -, -⟩
  have live j (m : j ∈ pair.signers) : (fun a => (some (k j a)).bind fun v => (chosen g (State.secrets (w.state j)).table.A
      (digestOf g κ.table.pk msg) pair.signers rid x o a).map (v, ·)) = liveAt (w.state j) c := funext fun a => by
    simp only [liveAt, h.run j m]
    rw [show c a = _ from h.picks a, h.secrets j m]
    rfl
  have one j (m : j ∈ pair.signers) : z j = some (.valueShares fun a => (liveAt (w.state j) c a).map
      (valueOf F (w.state j).secrets pair.signers (F.hash (.openers (viewAt (w.state j)) o)) a)) ∧
      w'.state j = State.put (w.state j) 1 (.told pair rid (F.hash (.openers view o)) (liveAt (w.state j) c)) := by
    obtain ⟨_, e', e, -⟩ := yes j m
    rw [← live j m, show viewAt (w.state j) = view by simp only [viewAt, h.run j m]]
    exact ⟨e'.trans (congrArg (some ·.1) e), congrArg (·.2) e⟩
  refine ⟨w'.state, fun j m => ?_, iff_of_eq (congrArg (win · _) (funext fun a => ?_))⟩
  · dsimp only
    rw [(one j m).2]
    exact ⟨rfl, fun _ => rfl⟩
  · simp only [guess, guessAt, (one 0 first).1, (one 1 second).1]
end Graupel.Builds.Value
