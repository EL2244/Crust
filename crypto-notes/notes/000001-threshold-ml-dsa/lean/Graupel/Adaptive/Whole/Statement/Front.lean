import Graupel.Adaptive.Whole.Statement.Requests
/-! # Graupel under adaptive corruption: the reduction to the hash, and from the real game to single attempts

The reduction to the hash plays the real game and lists what honest parties hash. The layer front runs an adversary of
the real game on the requests for single attempts. It keeps the log and, for each party, a state with no secret: 0
stands for the share, the keys, the shares of nonces and the openers of w. It draws the batches' strings itself. At a
corruption it gets the share and the keys from below, and it forms the party's history by running the party's earlier
steps again on them. -/
noncomputable section
namespace Graupel.Falls
open Classical Finset Function Common Common.Threshold Graupel.Adaptive Graupel.Proof
open Common (Layer Nothing)
open Graupel.Falls.Wide (Setting Content)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) {β : Type}

/-- What the adversary gets at the start, and the replies to its moves. -/
abbrev Given (E : Evaluator) := Table × (Party → Option (State E × List (State E)))
abbrev Moves := Move.Reply (S := Adaptive.scheme F T N)
/-- The game's tests on the log for a step. -/
def Steps (w : Log (Adaptive.scheme F T N)) (i : Party) (run : ℕ) (x : Command types ⊕ Input) : Prop :=
  ¬ w.Corrupt i ∧ (Adaptive.model F T N).allows w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t)

/-! ## The reduction to the hash -/
/-- The answers to a party's calls. The state lists the inputs of the hash. -/
def listing (keys : Party → Key) (x : Call E) (l : List (HashInput E)) : Prog Query Query.Ans (x.Ans × List (HashInput E)) :=
  (·, match x with | .hash y => y :: l | _ => l) <$> answers F keys x
/-- The real game's answers, with this list. -/
def hosting : (x : Move (Adaptive.scheme F T N)) → Config (Adaptive.scheme F T N) × List (HashInput E) →
    Prog Query Query.Ans (x.Reply × Config (Adaptive.scheme F T N) × List (HashInput E))
  | .step i run x, (g, l) => if Steps F T N g.log i run x then
      let s : State E × List (State E) := g.state i
      (fun y => (some (y.1.1, notes y.1.1), ⟨g.log.add (.step i run x y.1.1 (notes y.1.1)), update g.state i y.1.2, ()⟩, y.2)) <$>
        (input s.1.secrets x).elim (pure ((.refused, s), l)) fun x =>
          (fun y => ((y.1.1, y.1.2, s.1 :: s.2), y.2)) <$> (step s.1 run x).serve (listing F s.1.secrets.keys) l
    else pure (none, g, l)
  | x, (g, l) => (fun r => (r.1, r.2, l)) <$> (Adaptive.model F T N).answer x g
/-- The reduction to the hash plays the real game, with all oracles as its own. It keeps all inputs that parties hashed
in their steps, whole blocks among them, and at the end it searches them for a collision. -/
def toCollision : Layer (Given E) (Moves F T N) (Forgery types) Unit Nothing (Option (HashInput E × HashInput E)) where
  σ := Config (Adaptive.scheme F T N) × List (HashInput E)
  Z := Query
  V := Query.Ans
  ν := Query.law
  first _ := (fun d => ((d.1, fun _ => none), ⟨⟨d.1, []⟩, d.2.1, ()⟩, [])) <$> Hop.lower (Adaptive.scheme F T N).setup
  host x g := Hop.lower (hosting F T N x g)
  last _ g := pure ((g.2 ×ˢ g.2).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)

/-! ## The parties' public work -/
/-- Programs that make requests on single attempts. -/
abbrev Lower (E : Evaluator) := Prog (Wide.Call E ⊕ Empty) (Two Wide.Call.Reply Nothing)
/-- One request. -/
def wide (x : Wide.Call E) : Lower E x.Reply := call (Sum.inl x)
/-- Runs f on each attempt that has an entry. -/
def along {γ : Type} (L : ByAttempt β) (f : Attempt → β → Lower E (Option γ)) : Lower E (ByAttempt γ) :=
  each 56 fun a => (L a).elim (pure none) (f a)
/-- Fixes w on the view W for each attempt, and then opens the signers' commitments. The rules refuse these requests
until all honest signers have taken the attempt on W. -/
def tidy (W : Content E) : Lower E Unit := do
  W.I.sort.forM fun a => wide (.settle W a)
  W.I.sort.forM fun a => W.t.signers.sort.forM fun k => wide (.unseal k W.toFixed a)
/-- What the layer keeps beside the log and the states: the data of each party's batches, its inputs with the strings,
newest first, and all attempts and views so far. -/
structure Notes (E : Evaluator) where
  (fixed : Party → Digest → Option (Wide.Fixed E)) (past : Party → List (ℕ × Input × Seed))
  (tries : List (Party × Wide.Fixed E × Attempt)) (views : List (Content E))
/-- The step of Protocol on a state with no secret, where string is the fresh string. Each step on the share, on coins or
on commitments is a request below. -/
def thin (P : Setting E) (s : State E) (g : Notes E) (r : ℕ) (x : Input) (string : Seed) : Lower E (Output × State E × Notes E) :=
  let j := s.secrets.id
  let refuse := pure (.refused, s, g)
  let stop := pure (.dropped, s.put r .idle, g)
  let drop (rid : Digest) := pure (.dropped, (s.put r .idle).store rid .dropped, g)
  match s.run r, x with
  | .idle, .start t => if j ∈ t.signers ∧ P.n ≤ #t.signers ∧ ∀ k ∈ t.signers, k.val < P.N then
      (·.elim (.refused, s, g) fun c => (.coinCommitment c, s.put r (.coinCommitted t string (P.tid t) 0 c), g)) <$>
        wide (.coin j string t)
    else refuse
  | .coinCommitted t string tid _ c, .coinCommitments L => if On (· ∈ t.signers) L ∧ L j = some c then
      (fun o => (.coinOpener (o.getD 0), s.put r (.coinOpened t string tid (o.getD 0) L), g)) <$> wide (.reveal j string L) else stop
  | .coinOpened t string _ own _, .coinOpeners o => if ¬ (On (· ∈ t.signers) o ∧ o j = some own) then stop else
      wide (.toss j string o) >>= fun
      | none => stop
      | some B => let rid := B.rid P
        if (∀ b ∈ B.blocks, E.passes b) ∧ s.batch rid = none then do
          wide (.bind j string)
          let y ← along (fun a => B.blocks[a.val / 7]?) fun a b => Option.map (b, ·) <$> wide (.fix j B a)
          pure (.commitments rid fun a => (y a).map (·.2), (s.put r (.bound rid)).store rid
            (.committed t fun a => (y a).map fun v => (⟨string, v.1, 0, 0⟩, v.2.1)), { g with
              fixed := update g.fixed j (update (g.fixed j) rid (some B))
              tries := (List.finRange 56).map (j, B, ·) ++ g.tries })
        else stop
  | .bound rid, .bodies x => match s.batch rid with
    | some (.committed t kept) =>
      if ∀ a, On (fun k => k ∈ t.signers ∧ t.Has a) (x a).2 ∧ (kept a).elim ((x a).1 = 0) fun v => (x a).2 j = some v.2 then
        pure (.done, (s.put r .idle).store rid (.ready t (P.F.hash (.bodies rid x)) x fun a => (kept a).map (·.1)), g)
      else drop rid
    | _ => refuse
  | .idle, .sign signers rid I msg => match s.batch rid, g.fixed j rid with
    | some (.ready t view x kept), some B => if signers = t.signers ∧ I.Nonempty ∧ ∀ a ∈ I, (kept a).isSome then do
        let μ ← (·.getD []) <$> wide (.ask j B x I msg); let W : Content E := ⟨B, x, I, μ⟩
        tidy W
        let y ← (·.getD (fun _ => none, fun _ => none)) <$> wide (.emit j W)
        pure (.openers (W.view P) y.1 y.2, (s.put r (.opened t rid (W.view P) μ x fun a => if a ∈ I then kept a else none)).store rid
          (.ready t view x fun a => if a ∈ I then none else kept a), { g with views := W :: g.views })
      else refuse
    | _, _ => refuse
  | .opened t rid view _ _ kept, .openers o => (g.fixed j rid).elim refuse fun B =>
      if ¬ s.Alive rid then refuse else if ¬ ∀ a, On (fun k => k ∈ t.signers ∧ (kept a).isSome) (o a) then drop rid else do
        let c ← along kept fun a _ => some <$> wide (.steer j B a o)
        if ∃ a, c a = some none then drop rid else
          let live a := do pure (← kept a, ← (c a).join.join)
          (fun y => (.valueShares y, s.put r (.told t rid (P.F.hash (.openers view o)) live), g)) <$>
            along live fun a _ => wide (.tell j B a)
  | .told _ rid _ live, .values v' => (g.fixed j rid).elim refuse fun B =>
      if ¬ s.Alive rid then refuse else if ¬ On (fun a => (live a).isSome) v' then drop rid else
        (fun y => (.responseShares y, s.put r .idle, g)) <$> along live fun a _ => wide (.close j B a v')
  | _, _ => refuse

/-! ## A corruption -/
/-- The state after a step of Protocol, with the given string in place of the draw of step B1. -/
def redo (s : State E) (r : ℕ) (x : Input) (string : Seed) : Code E (State E) :=
  let p := s.secrets
  match s.run r, x with
  | .idle, .start t => if p.id ∈ t.signers ∧ p.T ≤ #t.signers ∧ ∀ j ∈ t.signers, j.val < p.N then do
      let tid ← hash (.task p.handle t)
      let o ← coins p string .coinOpener ⟨tid, 0, 0⟩; let c ← oracle (.coinCommit tid p.id o)
      pure (s.put r (.coinCommitted t string tid o c.1))
    else pure s
  | _, _ => Prod.snd <$> step s r x
/-- The present state and all earlier ones, from the secrets p and the inputs, newest first. -/
def history (p : Secrets) : List (ℕ × Input × Seed) → Code E (State E × List (State E))
  | [] => pure (⟨p, fun _ => .idle, fun _ => none⟩, [])
  | y :: l => history p l >>= fun s => (·, s.1 :: s.2) <$> redo s.1 y.1 y.2.1 y.2.2
/-- The requests for the corruption of party i with the public part p of its secrets, and its history. -/
def falling (g : Notes E) (p : Secrets) : Lower E (State E × List (State E)) := do
  let share ← (·.getD 0) <$> wide (.mark p.id)
  (g.past p.id).forM fun y => wide (.bare p.id y.2.2)
  g.tries.forM fun y => wide (.unseal p.id y.2.1 y.2.2)
  g.views.forM tidy
  g.tries.forM fun y => [Masked.w, .value, .response, .lock].forM fun k => wide (.sync y.1 y.2.1 y.2.2 k)
  let keys ← (·.getD 0) <$> wide .finish
  (history { p with share := share, keys := keys } (g.past p.id)).via fun x => (answers F keys x).via fun z => wide (.ora z)

/-! ## The layer -/
/-- The log of the real game, the states with no secret, and the notes. -/
structure Holding where (log : Log (Adaptive.scheme F T N)) (state : Party → State E) (notes : Notes E)
/-- The answers to the adversary's moves. They meet the same tests on the log as in the real game. -/
def fronting : (x : Move (Adaptive.scheme F T N)) → Holding F T N → Lower E (x.Reply × Holding F T N)
  | .oracle z, g => (·, g) <$> wide (.ora z)
  | .step i run x, g => if Steps F T N g.log i run x then
      let s := g.state i
      (fun y => (some (y.1, notes y.1), ⟨g.log.add (.step i run x y.1 (notes y.1)), update g.state i y.2.1, y.2.2⟩)) <$>
        (input s.secrets x).elim (pure (.refused, s, g.notes)) fun x => sample (unif Seed) >>= fun string =>
          thin ⟨F, T, N, g.log.pub⟩ s { g.notes with past := update g.notes.past i ((run, x, string) :: g.notes.past i) } run x string
    else pure (none, g)
  | .corrupt i, g => if (Adaptive.model F T N).corruptible g.log i ∧ ¬ g.log.Corrupt i then
      (fun h => (some h, { g with log := g.log.add (.corrupt i) })) <$> falling F g.notes (g.state i).secrets else pure (none, g)
  | .ideal _ x, _ => x.elim
/-- **From the real game to single attempts.** The layer reads A and the uniform halves of the table by three oracle
calls, and answers each move by fronting. An oracle call costs one oracle call below. At the end it passes the message
and the signature below if the signature has at most 55 hints. -/
def front : Layer (Given E) (Moves F T N) (Forgery types) (Wide.Public engine) (Wide.Call.Reply (E := E)) Wide.Output where
  σ := Holding F T N
  Z := Empty
  V := Nothing
  ν e := e.elim
  first y := do
    let A ← wide (.ora (.inl (.expandA y.rho))); let a ← wide (.ora (.inl (.halvesSk y.seed)))
    let a' ← wide (.ora (.inl (.halvesOk y.seed)))
    let table := Table.above ⟨y, A, a, a'⟩
    pure ((table, fun _ => none), ⟨⟨table, []⟩, fun i => ⟨⟨i, T, N, table, F.hash (.sharing table.toPublished T N), 0, 0⟩,
      fun _ => .idle, fun _ => none⟩, ⟨fun _ _ => none, fun _ => [], [], []⟩⟩)
  host := fronting F T N
  last f _ := pure (if weight f.sig.h ≤ 55 then some (f.msg, f.sig) else none)
end Graupel.Falls
