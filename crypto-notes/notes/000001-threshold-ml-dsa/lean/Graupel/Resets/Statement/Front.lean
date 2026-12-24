import Graupel.Resets.Statement.Requests
/-! # Graupel under copies: from processes to single attempts

The layer front runs an adversary of the real game on the requests for single attempts. It keeps each process with no
secret: 0 stands for the share, the keys, the shares of nonces and the openers of w. Beside the state it keeps what the
process has seen, which names its requests. A copy is a copy of these public data. -/
noncomputable section
namespace Graupel.Resets
open Classical Finset Function Common Graupel.Proof
open Common (Layer Nothing)
open Graupel.Resets.Wide (Content Fixed Seeds Spot)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {β : Type}

/-- Programs that make requests on single attempts. -/
abbrev Lower (E : Evaluator) := Prog (Wide.Call E ⊕ Empty) (Two Wide.Call.Reply Nothing)
/-- One request. -/
def wide (x : Wide.Call E) : Lower E x.Reply := call (Sum.inl x)
/-- Runs f on each attempt that has an entry. -/
def along {γ : Type} (L : ByAttempt β) (f : Attempt → β → Lower E (Option γ)) : Lower E (ByAttempt γ) :=
  each 56 fun a => (L a).elim (pure none) (f a)
/-- Fixes w on the view W for each attempt, and then opens the signers' commitments. The rules refuse these requests
until all honest signers have taken the attempts on W. -/
def tidy (W : Content E) : Lower E Unit := do
  W.I.sort.forM fun a => wide (.settle W a)
  W.I.sort.forM fun a => W.t.signers.sort.forM fun k => wide (.unseal k W a)
/-- A process with no secret: the start, the state, the runs of its steps, its batch, and for each signing run the view of
step W1 with the openers of step W2. -/
structure Thin (E : Evaluator) where
  (start : Start) (state : State E) (used : List ℕ) (batch : Option (Fixed E)) (view : ℕ → Option (Content E × Seeds))
/-- The step of Protocol on such a process. Each step on the share, on coins or on commitments is a request below. -/
def thin (P : Falls.Wide.Setting E) (q : Thin E) (r : ℕ) (x : Input) : Lower E (Output × Thin E) :=
  let s := q.state; let j := q.start.party
  let next (s : State E) : Thin E := { q with state := s, used := r :: q.used }
  let refuse := pure (.refused, q)
  let stop := pure (.dropped, next (s.put r .idle))
  let drop (rid : Digest) := pure (.dropped, next ((s.put r .idle).store rid .dropped))
  match s.run r, x with
  | .coinCommitted t string tid _ c, .coinCommitments L => if On (· ∈ t.signers) L ∧ L j = some c then
      (fun o => (.coinOpener (o.getD 0), next (s.put r (.coinOpened t string tid (o.getD 0) L)))) <$> wide (.reveal q.start L) else stop
  | .coinOpened t string _ own L, .coinOpeners o => if ¬ (On (· ∈ t.signers) o ∧ o j = some own) then stop else
      wide (.toss q.start L o) >>= fun
      | none => stop
      | some B => let rid := B.rid P
        if (∀ b ∈ B.blocks, E.passes b) ∧ s.batch rid = none then
          (fun y => (.commitments rid fun a => (y a).map (·.2), { next ((s.put r (.bound rid)).store rid
            (.committed t fun a => (y a).map fun v => (⟨string, v.1, 0, 0⟩, v.2.1))) with batch := some B })) <$>
            along (fun a => B.blocks[a.val / 7]?) fun a b => Option.map (b, ·) <$> wide (.fix j B a)
        else stop
  | .bound rid, .bodies x => match s.batch rid with
    | some (.committed t kept) =>
      if ∀ a, On (fun k => k ∈ t.signers ∧ t.Has a) (x a).2 ∧ (kept a).elim ((x a).1 = 0) fun v => (x a).2 j = some v.2 then
        pure (.done, next ((s.put r .idle).store rid (.ready t (P.F.hash (.bodies rid x)) x fun a => (kept a).map (·.1))))
      else drop rid
    | _ => refuse
  | .idle, .sign signers rid I msg => match s.batch rid, q.batch with
    | some (.ready t view x kept), some B => if signers = t.signers ∧ I.Nonempty ∧ ∀ a ∈ I, (kept a).isSome then do
        let μ ← (·.getD []) <$> wide (.ask j B x I msg); let W : Content E := ⟨B, x, I, μ⟩
        tidy W
        let y ← (·.getD (fun _ => none, fun _ => none)) <$> wide (.emit j W)
        pure (.openers (W.view P) y.1 y.2, { next ((s.put r (.opened t rid (W.view P) μ x fun a => if a ∈ I then kept a else none)).store rid
          (.ready t view x fun a => if a ∈ I then none else kept a)) with view := update q.view r (some (W, fun _ _ => none)) })
      else refuse
    | _, _ => refuse
  | .opened t rid view _ _ kept, .openers o => (q.view r).elim refuse fun w =>
      if ¬ s.Alive rid then refuse else if ¬ ∀ a, On (fun k => k ∈ t.signers ∧ (kept a).isSome) (o a) then drop rid else do
        let c ← along kept fun a _ => some <$> wide (.steer ⟨j, w.1, o, a⟩)
        if ∃ a, c a = some none then drop rid else
          let live a := do pure (← kept a, ← (c a).join.join)
          (fun y => (.valueShares y, { next (s.put r (.told t rid (P.F.hash (.openers view o)) live)) with
            view := update q.view r (some (w.1, o)) })) <$> along live fun a _ => wide (.tell ⟨j, w.1, o, a⟩)
  | .told _ rid _ live, .values v' => (q.view r).elim refuse fun w =>
      if ¬ s.Alive rid then refuse else if ¬ On (fun a => (live a).isSome) v' then drop rid else
        (fun y => (.responseShares y, next (s.put r .idle))) <$> along live fun a _ => wide (.close ⟨j, w.1, w.2, a⟩ v')
  | _, _ => refuse
/-- The state that the dealer gives party i, for the share v and the keys K. -/
def dealt (table : Table) (v : RQ) (K : Party → Key) (i : Party) : State E :=
  ⟨⟨i, T, N, table, F.hash (.sharing table.toPublished T N), v, K⟩, fun _ => .idle, fun _ => none⟩
/-- The answers to the adversary's moves. They meet the same tests as in the real game. -/
def fronting (table : Table) : (x : Move) → List (Thin E) → Lower E (x.Reply × List (Thin E))
  | .oracle z, l => (·, l) <$> wide (.ora z)
  | .start x, l => let P : Falls.Wide.Setting E := ⟨F, T, N, table⟩; let t := x.task
      if x.party ∉ C ∧ x.party ∈ t.signers ∧ T ≤ #t.signers ∧ ∀ k ∈ t.signers, k.val < N then
        (fun c => (.coinCommitment (c.getD 0), l ++ [⟨x, (dealt F T N table 0 0 x.party).put 0
          (.coinCommitted t x.string (P.tid t) 0 (c.getD 0)), [], none, fun _ => none⟩])) <$> wide (.coin x)
      else pure (.refused, l)
  | .copy p, l => pure (l[p]?.elim (.refused, l) fun q => (.done, l ++ [q]))
  | .feed p r x, l => match l[p]? with
    | some q => if Takes q.used r x then (fun y => (y.1, l.set p y.2)) <$> thin ⟨F, T, N, table⟩ q r x else pure (.refused, l)
    | none => pure (.refused, l)
/-- **From processes to single attempts.** The layer reads A and the uniform halves of the table by three oracle calls,
gives the corrupt parties their shares and keys, and answers each move by fronting. An oracle call costs one oracle call
below. At the end it passes the message and the signature below if the signature has at most 55 hints. -/
def front : Layer (Given E) Move.Reply (Bytes × Sig) Wide.Handed (Wide.Call.Reply (E := E)) Wide.Output where
  σ := Table × List (Thin E)
  Z := Empty
  V := Nothing
  ν e := e.elim
  first y := do
    let A ← wide (.ora (.expandA y.1.rho)); let a ← wide (.ora (.halvesSk y.1.seed)); let a' ← wide (.ora (.halvesOk y.1.seed))
    let table := Table.above ⟨y.1, A, a, a'⟩
    pure ((table, fun i => if i ∈ C then some (dealt F T N table ((y.2.1 i).getD 0) (fun j => y.2.2 (min i j, max i j)) i) else none),
      table, [])
  host x g := (fun r => (r.1, g.1, r.2)) <$> fronting F T N C g.1 x g.2
  last f _ := pure (if weight f.2.h ≤ 55 then some f else none)
end Graupel.Resets
