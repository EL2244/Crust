import Common.Threshold.Abort
/-! # Sessions of several rounds: correctness, robustness and blame

An honest *coordinator* is a program. It takes one task after another (make a key, move it, adopt it, prepare, sign), sends
rounds of requests, hears replies and ends each session with a verdict. The *cheaters* are all else: the network, the
corrupt parties and other coordinators. They pick each task, carry or hold each request, say what each party replied, and
play the common game in between. The two together are one adversary of that game, and each goal reads the last session.
`Threshold/Abort` holds a narrower form, for one round on a relay with dealt keys.

**A claim fixes and prints** the scheme with its resources, the model, the coordinator's code and terms, the numbers
`need`, `k` and `keep`, and the judge. Its goals and its claim on forgery share one model, apart from `tolerates`. Programs
have no running time, so a reader checks that the coordinator, the judge and the rules for tasks below are cheap.

**It bounds** its goals in the form `Claims`, for all corrupt sets, all `n` and all cheaters, by `n`, by counts of calls or
by written reductions, at fixed or random oracles. It is a claim of robustness only if `need` and the corrupt parties fit
into the committee together, and for keys that the coordinator makes only if `keep` is at least `need.old`. A design with further duties, such as a cap
for each key, slots or an order of epochs, states them as a premise on the tasks that the cheaters pick, with an excuse
for what other coordinators spend. Such a premise can empty a goal: pools of exactly `T` parties turn robustness into correctness.

**It shows** its rounds by `Prog.Calls Act.isRound`, and `served` beside `obedient` cheaters, for each corrupt set that the
model bears, and `servedAfter` each kind of task that makes a key. If it adopts keys or has excuses, it shows this beside a
`twin` that signed with this key and, for an adoption, made it. The twin acts before the first session, so this test leaves out a fresh key that this
coordinator generates. An excuse that reads replies, the verdict or later steps of
other coordinators escapes that test, and gives a claim for one coordinator alone.

**Left out.** Unforgeability. Sessions of one coordinator do not overlap, and its memory is never lost. A key counts only if
it is given, or if this coordinator made or adopted it, and it need not be new. Requests are never forged, and the
cheaters read all links to the coordinator. Messages on a resource arrive when the coordinator says so, or at once, so
`hung` over a log assumes that links between parties never lag. Preparation always counts as done. Parties learn no verdict,
no goal asks for a finding of cheating, and only `slandered` speaks of a corrupt coordinator. A given committee with a card
of no machine has a party that is always to blame. Only ready parties of the pool are asked to erase, and nobody is in a
move that ends with a true finding. A share that was recovered in another run does not count in an adoption. Under mobile corruption a party that has left a committee may
still vouch for a share at a newcomer, and the adoption of that share is due. Schemes whose resources filter callers by
corruption, the store of `Faults` among them, cannot be served. -/
noncomputable section
namespace Common.Threshold.Rounds
open Classical Finset Function
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO}

/-! ## Tasks, rounds and verdicts -/
/-- What the operators ask of the coordinator. The *pool* lists the parties of the old committee that it may ask, and the
*takers* those of the new one. To adopt a key is to take over a sharing that was made under any coordinator. Its holders
noted its name, the token `x`, in the run in which they noted the key. A scheme must note no other token in such a run. -/
inductive Task (τ : Types)
  | keygen (c : Committee τ) (takers : Finset τ.Card)
  | reshare (h : Holding τ) (pool : Finset τ.Card) (c : Committee τ) (takers : Finset τ.Card)
  | adopt (h : Holding τ) (pool : Finset τ.Card) (x : τ.Token)
  | prepare (h : Holding τ) (pool : Finset τ.Card)
  | sign (h : Holding τ) (pool : Finset τ.Card) (m : τ.Msg)
/-- The holding that the task uses, with the pool. -/
def Task.old : Task τ → Option (Holding τ × Finset τ.Card)
  | keygen .. => none | reshare h P .. | adopt h P _ | prepare h P | sign h P _ => some (h, P)
/-- The committee that is to get the key, with the takers. -/
def Task.new : Task τ → Option (Committee τ × Finset τ.Card) | keygen c P | reshare _ _ c P => some (c, P) | _ => none
def Task.parties (t : Task τ) : Finset τ.Card := t.old.elim ∅ (·.2) ∪ t.new.elim ∅ (·.2)
/-- The commands to which the operators consent with the task. The coordinator writes the rest of each command. -/
def Task.Covers : Task τ → Command τ → Prop
  | keygen c _, .keygen c' _ => c' = c
  | reshare h _ c _, .reshare h' c' _ => h' = h ∧ c' = c
  | sign h _ m, .sign r => r.share = h ∧ r.msg = m ∧ r.signers ⊆ h.com.parties
  | _, .other _ => True
  | _, _ => False
/-- A request: a run, and a command or a message for it. -/
abbrev Input (S : Scheme τ O RO) := ℕ × (Command τ ⊕ S.In)
/-- What a coordinator may do: call an oracle, send a round of requests and hear replies, or call a resource in the name
of the network. -/
inductive Act (S : Scheme τ O RO) | oracle (x : O) | round (ask : τ.Card → Option (Input S)) | net (x : S.Ask)
abbrev Act.Reply : Act S → Type | oracle x => RO x | round _ => τ.Card → Option S.Out | net x => Option (S.Ans x)
def Act.isRound : Act S → Bool | round _ => true | _ => false
/-- A finding names a set of parties. It says that one of them is corrupt or, if it is of silence, that one is not ready:
corrupt, late, not on record as a holder or excused. -/
structure Finding (τ : Types) where (who : Finset τ.Card) (silence : Bool)
/-- How a session ends: a key with the parties named as its holders, a signature, findings. -/
structure Verdict (τ : Types) where
  (key : Option (τ.Key × Finset τ.Card) := none) (sig : Option τ.Sig := none) (found : List (Finding τ) := [])
/-- The game's answer to a request: `none` if the network has not carried it, and `some none` if the game refused the step. -/
abbrev Taken (S : Scheme τ O RO) := Option (Option (S.Out × List (Note τ)))
/-- The open request to each party. -/
abbrev Mail (S : Scheme τ O RO) := τ.Card → Option (Input S × Taken S)
/-- A request that was open at the end of a round, with the reply that the coordinator heard. -/
structure Frame (S : Scheme τ O RO) where (card : τ.Card) (input : Input S) (step : Taken S) (heard : Option S.Out)
structure Record (S : Scheme τ O RO) where (task : Task τ) (rounds : List (List (Frame S))) (verdict : Verdict τ)
def Record.frames (r : Record S) : List (Frame S) := r.rounds.flatten
/-- An honest coordinator with a memory, and the terms of its claims. It gets no secret of the set-up. -/
structure Coordinator (S : Scheme τ O RO) where
  (Mem : Type) (fresh : Mem)
  lead : τ.Pub → ℕ → Task τ → Mem → Prog (Act S) Act.Reply (Verdict τ × Mem)
  /-- The name of the coordinator to which a run belongs. -/
  link : ℕ → ℕ := fun run => run.unpair.1
  /-- The committees for which it makes keys. -/
  makes : τ.Pub → Committee τ → Prop := fun _ _ => False
  /-- The committees to which it moves keys. -/
  moves : τ.Pub → Committee τ → Prop := fun _ _ => False
  /-- It takes over keys. -/
  adopts : Prop := False
  /-- The messages that are well formed. -/
  signs : τ.Pub → τ.Msg → Prop := fun _ _ => True
  /-- What excuses a party once any machine took a step for another coordinator, such as a move of the key or a restart. The
  rule reads the coordinator's name, the log and the record. At its widest it gives a claim for one coordinator alone. -/
  excuses : ℕ → Log S → Record S → τ.Card → Prop := fun _ _ _ _ => False
  /-- A party that was late once counts as late in all later sessions, so that enough late parties end the duties under
  `failed` and `stalled`. The goal `hung` reads this term only through `done`, on tasks that make, move or adopt a key. -/
  remembers : Prop := False
  /-- The links are authentic and ordered. If not, the network may carry a message again and may forge a reply, whose
  victim then counts as late. Commands never repeat, and `hung` and `unproved` count over authentic replies alone. -/
  authentic : Prop := True
/-- The network, the corrupt parties and all other coordinators, as one adversary with a state. -/
structure Cheaters (S : Scheme τ O RO) where
  (σ : Type) (name : ℕ) (first : τ.Pub × (τ.Id → Option S.State) → σ)
  pick : List (Record S) → σ → Prog (Move S) Move.Reply (Task τ × σ)
  answer : (τ.Card → Option (Input S)) → σ → Prog (Move S) Move.Reply ((τ.Card → Option S.Out) × σ)

/-! ## The coordinator and the cheaters as one adversary of the game -/
variable (K : Coordinator S) (B : Cheaters S) (s : ℕ) (pub : τ.Pub)
/-- The cheaters step a run of the coordinator with the name `s` only to carry an open request once, or to repeat a message on
links that are not authentic. Other moves pass. -/
def Coordinator.guard (past : List (Frame S)) : (x : Move S) → Mail S → Prog (Move S) Move.Reply (x.Reply × Mail S)
  | .step i run x, u =>
    if K.link run = s ∧ u (S.card pub i) = some ((run, x), none) then
      (fun y => (y, update u (S.card pub i) (some ((run, x), some y)))) <$> call (Move.step i run x)
    else if K.link run ≠ s ∨ ¬ K.authentic ∧ x.isRight ∧ ∃ f ∈ past, f.card = S.card pub i ∧ f.input = (run, x) then
      (·, u) <$> call (Move.step i run x)
    else pure (none, u)
  | x, u => (·, u) <$> call x
/-- A request goes to a party of the task, in a run of the coordinator. A command is one that the task covers, and the
first to that party in its run. -/
def Coordinator.Fits (t : Task τ) (past : List (Frame S)) (c : τ.Card) (x : Input S) : Prop :=
  c ∈ t.parties ∧ K.link x.1 = s ∧
    ∀ y, x.2 = .inl y → t.Covers y ∧ ∀ f ∈ past, f.card = c → f.input.1 = x.1 → f.input.2.isRight
/-- From each state, the resource answers this call of the network without regard to who is corrupt. -/
def Blind (x : S.Ask) : Prop := ∀ bad bad' z, S.ideal bad none x z = S.ideal bad' none x z
/-- How the acts of the coordinator are answered in the task `t`, after the sessions `l`. Requests that do not fit are dropped.
The network may carry a request
until the coordinator hears a reply to it or the next one to that party replaces it. The coordinator hears one reply to it, in the session that sent it. A blind
call of a resource is recorded as a round with no request, and any other call gets no answer. -/
def Coordinator.host (t : Task τ) (l : List (Record S)) : (x : Act S) → B.σ × Mail S × List (List (Frame S)) →
    Prog (Move S) Move.Reply (x.Reply × B.σ × Mail S × List (List (Frame S)))
  | .oracle x, z => (·, z) <$> call (Move.oracle x)
  | .net x, z => if Blind x then (·, z.1, z.2.1, [] :: z.2.2) <$> call (Move.ideal none x) else pure (none, z)
  | .round ask, (b, u, rs) => do
    let past := rs.flatten ++ l.flatMap (·.frames)
    let ask c := (ask c).filter fun x => decide (K.Fits B.name t past c x)
    let ((said, b), u) ← (B.answer ask b).serve (K.guard B.name pub past) fun c => (ask c).elim (u c) fun x => some (x, none)
    let due c := if (ask c).isSome ∨ ∃ f ∈ rs.flatten, f.card = c then u c else none
    let heard c := (due c).bind fun _ => said c
    pure (heard, b, fun c => if (heard c).isSome then none else u c,
      t.parties.toList.filterMap (fun c => (due c).map fun x => ⟨c, x.1, x.2, said c⟩) :: rs)
/-- `n` more sessions, one after another. The newest record is first. -/
def Coordinator.life : ℕ → K.Mem → B.σ → Mail S → List (Record S) → Prog (Move S) Move.Reply (List (Record S))
  | 0, _, _, _, l => pure l
  | n + 1, m, b, u, l => do
    let ((t, b), u) ← (B.pick l b).serve (K.guard B.name pub (l.flatMap (·.frames))) u
    let ((v, m), b, u, rs) ← (K.lead pub B.name t m).serve (K.host B pub t l) (b, u, [])
    life n m b u (⟨t, rs, v⟩ :: l)
/-- The adversary of the common game that both make in `n` sessions. -/
def Coordinator.beside (n : ℕ) : Adversary S (List (Record S)) := fun x => K.life B x.1 n K.fresh (B.first x) (fun _ => none) []
/-- The chance that the cheaters reach a goal in `n` sessions. A goal reads the coordinator's name. -/
def Coordinator.adv (M : Model S) (E : Env O RO) (C : Finset τ.Id) (n : ℕ) (win : ℕ → Goal S (List (Record S))) : ℝ :=
  M.adv E C (win B.name) (K.beside B n)

/-! ## What a session shows -/
variable (M : Model S) (w : Log S) (r : Record S)
/-- The network carried the request, and the coordinator heard what the game answered: the reply, or none if it refused. -/
def Frame.Kept (f : Frame S) : Prop := f.step.map (·.map (·.1)) = some f.heard
/-- The party missed the end of a round: the network did not carry its request, or brought no reply or another one. -/
def Record.Missed (c : τ.Card) : Prop := ∃ f ∈ r.frames, f.card = c ∧ ¬ f.Kept
/-- The party noted the key of `h` in a run that meets `P` and began on a command to make a key for the committee of `h`,
or to move this key to it. -/
def Got (h : Holding τ) (c : τ.Card) (P : τ.Id → ℕ → Command τ → Prop) : Prop := w.Party c fun i => ∃ run y,
  (∃ a, y = .keygen h.com a ∨ ∃ c', y = .reshare ⟨h.key, c'⟩ h.com a) ∧ w.Started i run y ∧ w.Noted i run (.key h.key) ∧ P i run y
/-- The party noted the key of `h` in a run to which this session sent it a request, on a command that the task covers. In an
adoption, it noted the key and the token in one run. -/
def Record.Took (h : Holding τ) (c : τ.Card) : Prop := match r.task with
  | .adopt _ _ x => Got w h c fun i run _ => w.Noted i run (.token x)
  | t => Got w h c fun _ run y => t.Covers y ∧ ∃ f ∈ r.frames, f.card = c ∧ f.input.1 = run
/-- The coordinator announced the key of `h` with the holders `D`, and those that took it reach the threshold with the
unclean ones. `D` lies within the takers, or the pool of an adoption, and may list parties that are still to get their
shares. A move keeps the key. -/
def Record.Made (h : Holding τ) (D : Finset τ.Card) : Prop :=
  (∃ P, (r.task.new = some (h.com, P) ∨ ∃ x, r.task = .adopt h P x) ∧ D ⊆ P) ∧ r.verdict.key = some (h.key, D) ∧
    (∀ x ∈ r.task.old, x.1.key = h.key) ∧ D ⊆ h.com.parties ∧ h.com.T ≤ #{c ∈ D | w.Clean c → r.Took w h c}
/-- The party is on record as a holder: the set-up gave `h` and no session made it again, or the last session that made `h` named the party, and no
session has moved the key away since. -/
def Holds : List (Record S) → Holding τ → τ.Card → Prop
  | [], h, _ => S.given w.pub h
  | r :: l, h, c => (∃ D, r.Made w h D ∧ c ∈ D) ∨
    (∀ h' D, r.Made w h' D → h' ≠ h ∧ ∀ x ∈ r.task.old, x.1 ≠ h) ∧ Holds l h c
variable (l : List (Record S))
/-- The party was a holder when the session began. For an adoption it had the sharing before each command of the session
reached it, and this coordinator has not moved or refreshed the holding. -/
def Record.Had (h : Holding τ) (c : τ.Card) : Prop := match r.task with
  | .adopt .. => r.Took w h c ∧ (∀ f ∈ r.frames, f.card = c → f.input.2.isLeft →
      ∀ v ∈ w.first (fun v => v.Party c fun i => ∃ t, v.Started i f.input.1 t), r.Took v h c) ∧
    ∀ q ∈ l, (∃ P c P', q.task = .reshare h P c P') → ∀ h' D, ¬ q.Made w h' D
  | _ => Holds w l h c
/-- A machine took a step in a run of another coordinator, and the terms excuse the party. -/
def Coordinator.Excused (c : τ.Card) : Prop :=
  (∃ i run x o n, K.link run ≠ s ∧ .step i run x o n ∈ w.events) ∧ K.excuses s w r c
/-- The party is clean and can serve the task: it was a holder if it is in the pool, and it is not excused. -/
def Coordinator.Able (c : τ.Card) : Prop := w.Clean c ∧ (∀ x ∈ r.task.old, c ∈ x.2 → r.Had w l x.1 c) ∧ ¬ K.Excused s w r c
/-- The party missed a round of this session or, if the coordinator remembers, of an earlier one. -/
def Coordinator.Late (c : τ.Card) : Prop := r.Missed c ∨ K.remembers ∧ ∃ q ∈ l, q.Missed c
/-- The party is able and on time. -/
def Coordinator.Ready (c : τ.Card) : Prop := K.Able s w r l c ∧ ¬ K.Late r l c
/-- The key was made, and each ready taker, or each ready party of the pool in an adoption, took it and is listed. -/
def Coordinator.Whole (h : Holding τ) (D : Finset τ.Card) : Prop :=
  r.Made w h D ∧ ∀ c ∈ r.task.new.elim r.task.parties (·.2), K.Ready s w r l c → c ∈ D ∧ r.Took w h c
/-- The task is done: a signature verifies, or a key is whole. Under mobile corruption a move to another holding is done only
if the ready parties of the pool erased their shares. Preparation has no result that others can check, so it always counts as done. -/
def Coordinator.done : Prog O RO Prop := match r.task with
  | .sign h _ m => r.verdict.sig.elim (pure False) (S.verify w.pub h.key m)
  | .prepare .. => pure True
  | _ => pure (∃ h D, K.Whole s w r l h D ∧ (M.mobile → ∀ x ∈ r.task.old, x.1 ≠ h → ∀ c ∈ x.2, K.Ready s w r l c →
      w.Party c fun i => ∃ run, w.Noted i run (.erased x.1)))
/-- The set has at most `k` parties, all of the task, and one of them meets `P`. -/
def Task.Names (t : Task τ) (k : ℕ) (X : Finset τ.Card) (P : τ.Card → Prop) : Prop := X ⊆ t.parties ∧ #X ≤ k ∧ ∃ c ∈ X, P c
/-- The finding names at most `k` parties of the task, and is true. -/
def Coordinator.Stands (k : ℕ) (f : Finding τ) : Prop :=
  r.task.Names k f.who fun c => ¬ w.Clean c ∨ f.silence ∧ ¬ K.Ready s w r l c
/-- Cards are distinct, and the committees of the task bear their unclean parties. Its key is protected under some
holding, and each holding from which a machine was told to move it is fit. -/
def Task.Safe (t : Task τ) : Prop := Injective (S.card w.pub) ∧ (∀ x ∈ t.new, M.Fitting w x.1) ∧ ∀ x ∈ t.old,
  M.Fitting w x.1.com ∧ (∃ h, h.key = x.1.key ∧ M.Protects w false h) ∧
    ∀ i run h c a, w.Started i run (.reshare h c a) → h.key = x.1.key → M.Fit w h
/-- The coordinator never heard a false reply in the name of a clean party. -/
def Authentic : Prop := ∀ f ∈ l.flatMap (·.frames), w.Clean f.card → f.Kept ∨ f.heard = none
/-- The task lies within the terms, and its parties lie in their committees. -/
def Coordinator.Due (t : Task τ) : Prop := (∀ x ∈ t.old, x.2 ⊆ x.1.com.parties) ∧ (∀ x ∈ t.new, x.2 ⊆ x.1.parties) ∧
  match t with
  | .keygen c _ => K.makes pub c
  | .reshare _ _ c _ => K.moves pub c
  | .adopt .. => K.adopts
  | .prepare .. => True
  | .sign _ _ m => K.signs pub m
/-- How many parties of the pool and how many takers a claim asks for: by default the threshold, and the whole new committee. -/
structure Need (τ : Types) where (old : Committee τ → ℕ := (·.T)) (new : Committee τ → ℕ := fun c => #c.parties)
/-- Enough parties of the pool and enough takers meet `P`. -/
def Task.Has (t : Task τ) (need : Need τ) (P : τ.Card → Prop := fun _ => True) : Prop :=
  (∀ x ∈ t.old, need.old x.1.com ≤ #{c ∈ x.2 | P c}) ∧ ∀ x ∈ t.new, need.new x.1 ≤ #{c ∈ x.2 | P c}

/-! ## The goals -/
/-- A goal reads the last session, given whether it is done. It counts if the task is safe and the links were as claimed.
All goals but `framed` and `misled` count only tasks that are due. -/
def Coordinator.goal (P : Log S → Record S → List (Record S) → Prop → Prog O RO Prop) : Goal S (List (Record S))
  | [], _ => pure False
  | r :: l, g => do
    pure (r.task.Safe M g.log ∧ (K.authentic → Authentic g.log (r :: l)) ∧ (← P g.log r l (← K.done s M g.log r l)))
variable (need : Need τ) (k : ℕ) (keep : Committee τ → ℕ)
/-- Correctness fails: the task has enough parties, all were ready, and it is not done. -/
def Coordinator.failed (s : ℕ) := K.goal s M fun w r l done =>
  pure (K.Due w.pub r.task ∧ r.task.Has need ∧ (∀ c ∈ r.task.parties, K.Ready s w r l c) ∧ ¬ done)
/-- Robustness fails: enough parties were ready, and the task is not done. -/
def Coordinator.stalled (s : ℕ) := K.goal s M fun w r l done =>
  pure (K.Due w.pub r.task ∧ r.task.Has need (K.Ready s w r l) ∧ ¬ done)
/-- Robustness with no clock fails: enough parties were able and owed no reply in a round that brought nothing, and the task
is not done or the coordinator waited in such a round. A round is one wait here, and a call of a resource counts as a
wait for nothing. -/
def Coordinator.hung (s : ℕ) := K.goal s M fun w r l done =>
  let Empty (fs : List (Frame S)) := ∀ f ∈ fs, f.heard = none
  pure (Authentic w (r :: l) ∧ K.Due w.pub r.task ∧ (¬ done ∨ ∃ fs ∈ r.rounds, Empty fs) ∧
    r.task.Has need fun c => K.Able s w r l c ∧ ∀ fs ∈ r.rounds, Empty fs → ∀ f ∈ fs, f.card = c → f.Kept)
/-- Local blame is unsound: a finding does not stand. -/
def Coordinator.framed (s : ℕ) := K.goal s M fun w r l _ => pure (∃ f ∈ r.verdict.found, ¬ K.Stands s w r l k f)
/-- Local blame is incomplete: the task has enough parties, it is not done, and no finding stands. -/
def Coordinator.unexplained (s : ℕ) := K.goal s M fun w r l done =>
  pure (K.Due w.pub r.task ∧ r.task.Has need ∧ ¬ done ∧ ∀ f ∈ r.verdict.found, ¬ K.Stands s w r l k f)
/-- The coordinator announces a key that is not whole, or lists fewer than `keep` clean holders. A holder counts if it took the
key or was late, so that it is still owed its share, and is not remembered as late. -/
def Coordinator.misled (s : ℕ) := K.goal s M fun w r l _ => pure (∃ x ∈ r.verdict.key, ¬ ∃ h, K.Whole s w r l h x.2 ∧
  keep h.com ≤ #{c ∈ x.2 | w.Clean c ∧ (r.Took w h c ∨ r.Missed c) ∧ (K.remembers → ¬ K.Late r l c)})
/-- The model's rule refused a request to an able party. Such refusals could tell the coordinator who is corrupt. -/
def Coordinator.refused (s : ℕ) := K.goal s M fun w r l _ =>
  pure (K.Due w.pub r.task ∧ ∃ f ∈ r.frames, K.Able s w r l f.card ∧ f.step = some none)
/-- The usual excuse of schemes that reshare: a party of the old committee began to move the key for another coordinator, and
the takers that noted it reach the new threshold with the unclean ones. It excuses each party of the pool. With this excuse a corrupt coordinator can lose the key in a move to which the
operators consented, unless the new holding can be adopted. -/
def movedAway (link : ℕ → ℕ) (s : ℕ) (w : Log S) (r : Record S) (c : τ.Card) : Prop := ∃ x ∈ r.task.old, c ∈ x.2 ∧ ∃ new a,
  (∃ i run, S.card w.pub i ∈ x.1.com.parties ∧ link run ≠ s ∧ w.Started i run (.reshare x.1 new a)) ∧ 0 < new.T ∧
    new.T ≤ #{d ∈ new.parties | w.Clean d → Got w ⟨x.1.key, new⟩ d fun _ _ y => y = .reshare x.1 new a}

/-! ## Public blame -/
/-- A signed reply: the party, the request and the reply. -/
abbrev Exhibit (S : Scheme τ O RO) := τ.Card × Input S × S.Out
/-- A judge reads signed replies, and names sets of parties that each hold a corrupt one. -/
structure Court (S : Scheme τ O RO) where convicts : τ.Pub → Task τ → List (Exhibit S) → Prog O RO (List (Finset τ.Card))
variable (J : Court S)
/-- Public blame is unsound: anyone, a corrupt coordinator too, shows replies on which the judge names a set that does not
stand. Signatures are ideal, only replies are signed, and each signature covers the run and the request too, so an exhibit in the name of a clean party is a step that it took, in
no stated order. The model's rule on steps does not bind this adversary. -/
def Court.slandered (E : Env O RO) (C : Finset τ.Id) (A : Adversary S (Task τ × List (Exhibit S))) : ℝ :=
  Model.adv { M with allows _ _ _ _ := True } E C (fun (t, es) g => do
    pure ((∃ X ∈ (← J.convicts g.log.pub t es), ¬ t.Names k X (¬ g.log.Clean ·)) ∧ t.Safe M g.log ∧
      ∀ e ∈ es, g.log.Clean e.1 → g.log.Party e.1 fun i => ∃ n, .step i e.2.1.1 e.2.1.2 e.2.2 n ∈ g.log.events)) A
/-- Public blame is incomplete: the task is not done, and the judge names no set that stands on all that the coordinator has
heard. It counts if the cheaters never held back a reply, each party of the pool is on record, nobody is excused and no
machine was told to move the holding, since silence and a rightful refusal leave no proof. So it asks nothing of a move that a machine began, of
the adoption of a foreign key, or of a holding that was refreshed under its own label. -/
def Coordinator.unproved (s : ℕ) := K.goal s M fun w r l done => do
  let fs := (r :: l).flatMap (·.frames)
  let out ← J.convicts w.pub r.task (fs.filterMap fun f => f.heard.map fun o => (f.card, f.input, o))
  pure (Authentic w (r :: l) ∧ K.Due w.pub r.task ∧ r.task.Has need ∧ ¬ done ∧ (∀ f ∈ fs, f.heard = none → w.Clean f.card ∧ f.Kept) ∧
    (∀ x ∈ r.task.old, (∀ c ∈ x.2, Holds w l x.1 c) ∧ ∀ i run c a, ¬ w.Started i run (.reshare x.1 c a)) ∧
    (∀ c ∈ r.task.parties, ¬ K.Excused s w r c) ∧ ∀ X ∈ out, ¬ r.task.Names k X (¬ w.Clean ·))

/-! ## The form of a claim -/
/-- The goals that a claim may list. -/
inductive Aim (S : Scheme τ O RO)
  | failed (n : Need τ) | stalled (n : Need τ) | hung (n : Need τ) | framed (k : ℕ) | unexplained (n : Need τ) (k : ℕ)
  | unproved (n : Need τ) (k : ℕ) (J : Court S)
def Aim.needs : Aim S → Need τ | failed n | stalled n | hung n | unexplained n _ | unproved n .. => n | framed _ => {}
def Aim.goal : Aim S → ℕ → Goal S (List (Record S))
  | failed n => K.failed M n | stalled n => K.stalled M n | hung n => K.hung M n | framed k => K.framed M k
  | unexplained n k => K.unexplained M n k | unproved n k J => K.unproved M n k J
/-- A claim on the goals `aims` with the error `ε`, which also bounds refusals and false keys. A given committee without its cards
of no machine is given too. Each committee that is given, or that `makes` or `moves` admits, and whose threshold is between 1
and its size, bears the empty set and can meet the need of each goal. -/
def Coordinator.Claims (E : Env O RO) (aims : List (Aim S)) (ε : Cheaters S → Finset τ.Id → ℕ → ℝ) : Prop :=
  Leaves (fun z => (∀ h, S.given z.1 h → ∃ h', S.given z.1 h' ∧ h'.com.T = h.com.T ∧
      h'.com.parties = {c ∈ h.com.parties | ∃ i, S.card z.1 i = c}) ∧
    ∀ c, (∃ y, S.given z.1 ⟨y, c⟩) ∨ K.makes z.1 c ∨ K.moves z.1 c → 0 < c.T → c.T ≤ #c.parties →
      M.tolerates c ∅ ∧ ∀ a ∈ aims, a.needs.old c ≤ #c.parties ∧ a.needs.new c ≤ #c.parties) S.setup ∧
  ∀ B C n, ∀ win ∈ K.refused M :: K.misled M keep :: aims.map (·.goal K M), K.adv B M E C n win ≤ ε B C n

/-! ## The positive claim -/
/-- The code of machine `i`, run by the cheaters through the moves of the game. -/
def obey (i : τ.Id) : Prog (O ⊕ S.Ask) (Two RO S.Ans) α → Prog (Move S) Move.Reply (Option α)
  | .ret a => pure (some a)
  | .draw p k => .draw p fun b => obey i (k b)
  | .ask (.inl x) k => .ask (.oracle x) fun y => obey i (k y)
  | .ask (.inr x) k => .ask (.ideal (some i) x) fun | some y => obey i (k y) | none => pure none
/-- Cheaters that do not cheat. They pick tasks by the rule `next`, carry each request, bring each reply, and run the code
of the corrupt machines. -/
def obedient (name : ℕ) (next : τ.Pub → List (Record S) → Task τ) : Cheaters S where
  σ := τ.Pub × (τ.Id → Option S.State) × List τ.Card
  name := name
  first x := (x.1, x.2, [])
  pick l s := pure (next s.1 l, s.1, s.2.1, (next s.1 l).parties.toList)
  answer ask s := (fun y => (y.1, s.1, y.2, s.2.2)) <$> s.2.2.foldlM (fun y c =>
    if h : (ask c).isSome ∧ ∃ i, S.card s.1 i = c then
      let x := (ask c).get h.1; let i := h.2.choose
      match y.2 i with
      | none => (fun o => (update y.1 c (o.map (·.1)), y.2)) <$> call (Move.step i x.1 x.2)
      | some z => do
        let o ← obey i (S.step i x.1 x.2 (← sample S.coins) z)
        pure (update y.1 c (o.map (·.1.1)), update y.2 i (some (o.elim z (·.2))))
    else pure y) (fun _ => none, s.2.1)
/-- `life`, with the last state of the cheaters. -/
def Coordinator.lives : ℕ → K.Mem → B.σ → Mail S → List (Record S) → Prog (Move S) Move.Reply (List (Record S) × B.σ)
  | 0, _, b, _, l => pure (l, b)
  | n + 1, m, b, u, l => do
    let ((t, b), u) ← (B.pick l b).serve (K.guard B.name pub (l.flatMap (·.frames))) u
    let ((v, m), b, u, rs) ← (K.lead pub B.name t m).serve (K.host B pub t l) (b, u, [])
    lives n m b u (⟨t, rs, v⟩ :: l)
/-- Obedient cheaters that first let the same code lead `n` sessions under the name `other`, on tasks by the rule `first`. The
rule `next` reads these records too. -/
def Coordinator.twin (name other n : ℕ) (first next : τ.Pub → List (Record S) → Task τ) : Cheaters S where
  σ := (obedient other first).σ × List (Record S)
  name := name
  first x := ((obedient other first).first x, [])
  pick l z := do
    let (q, b) ← if l = [] then K.lives (obedient other first) z.1.1 n K.fresh z.1 (fun _ => none) [] else pure (z.2, z.1)
    (fun y => (y.1, y.2, q)) <$> (obedient name next).pick (l ++ q) b
  answer ask z := (fun y => (y.1, y.2, z.2)) <$> (obedient name next).answer ask z.1
/-- No call of a machine to a resource reads who is corrupt. -/
def Impartial (S : Scheme τ O RO) : Prop := ∀ bad bad' i x z, S.ideal bad (some i) x z = S.ideal bad' (some i) x z
/-- The positive goal: a signature is made with a whole committee as the pool, which meets the need and whose cards machines
carry, and no session has a finding. Each clean party is able, and the resources are impartial. -/
def Coordinator.served (s : ℕ) := K.goal s M fun w r l done => pure (Impartial S ∧ K.Due w.pub r.task ∧ r.task.Has need ∧ done ∧
  (∃ h m, r.task = .sign h h.com.parties m) ∧ (∀ q ∈ r :: l, q.verdict.found = []) ∧
  ∀ c ∈ r.task.parties, w.Party c (fun _ => True) ∧ (w.Clean c → K.Able s w r l c))
/-- The same, under a key that an earlier task of the kind `P` made. -/
def Coordinator.servedAfter (P : Task τ → Prop) (s : ℕ) : Goal S (List (Record S)) := fun l g =>
  (· ∧ ∃ r ∈ l.head?, ∃ x ∈ r.task.old, ∃ q ∈ l.tail, P q.task ∧ ∃ D, q.Made g.log x.1 D) <$> K.served M need s l g
end Common.Threshold.Rounds
