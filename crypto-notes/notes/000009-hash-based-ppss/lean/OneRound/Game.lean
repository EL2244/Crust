import OneRound.Oracle

/-! Section 2's full game, with a PPSS of any number of rounds, many sessions, and honest recoveries that run to completion. -/

open scoped BigOperators Classical

namespace OneRound

variable {X X' : Type} {Y : X → Type} {Y' : X' → Type} {α σ : Type}

instance : Monad (Alg Y) where
  pure := .ret
  bind := Alg.bind

def Alg.query (x : X) : Alg Y (Y x) := .ask x .ret

/-- Answers each query by an algorithm that has another oracle. -/
def Alg.sub (f : ∀ x, Alg Y' (Y x)) : Alg Y α → Alg Y' α
  | .ret a => .ret a
  | .ask x next => (f x).bind fun y => (next y).sub f

/-- Runs one algorithm for each index in a list, in order. -/
noncomputable def Alg.list {ι : Type} {γ : ι → Type} (f : ∀ i, Alg Y (γ i)) : ∀ l : List ι, Alg Y (∀ i ∈ l, γ i)
  | [] => .ret fun _ h => nomatch h
  | i :: l => (f i).bind fun y => (list f l).bind fun g => .ret fun j h =>
    if e : j = i then e ▸ y else g j ((List.mem_cons.1 h).resolve_left e)

/-- Runs one algorithm for each index. -/
noncomputable def Alg.each {ι : Type} [Fintype ι] {γ : ι → Type} (f : ∀ i, Alg Y (γ i)) : Alg Y (∀ i, γ i) :=
  (list f Finset.univ.toList).bind fun g => .ret fun i => g i (by simp)

/-- Answers each query by `step`, which keeps a state. The run stops with output 0, in the state before, at a step
that would leave `ok`. -/
noncomputable def Alg.play (step : σ → ∀ x, Alg Y' (Y x × σ)) (ok : σ → Prop) : Alg Y Bool → σ → Alg Y' (Bool × σ)
  | .ret a, s => .ret (a, s)
  | .ask x next, s => (step s x).bind fun r => if ok r.2 then (next r.1).play step ok r.2 else .ret (false, s)

/-- The sets of `T` servers. -/
abbrev Sets (Server : Type) (T : ℕ) := {S : Finset Server // S.card = T}

/-- A PPSS with threshold `T`, passwords `W` and keys `K`. A server has the values of the set-up (`Stored`), a state
across sessions (`State`) and a state for each session (`Session`); `none` is a refusal. In a step the client reads
the replies to its last requests and the password typed now, and gives new requests and perhaps a key or `⊥`. -/
structure Scheme (Y : X → Type) (Server : Type) (T : ℕ) (W K : Type) where
  (Stored State Session Req Rep Shown Client Coins₀ Coins : Type)
  [finite₀ : Fintype Coins₀]
  [nonempty₀ : Nonempty Coins₀]
  [finite : Fintype Coins]
  [nonempty : Nonempty Coins]
  /-- the points that the adversary may query -/
  Public : X → Prop
  /-- the points whose queries count for `q_H` -/
  Counted : X → Prop
  setup : W → Coins₀ → Alg Y (K × (Server → Stored))
  state : State
  session : Session
  serve : Server → Stored → State → Session → Req → Alg Y (Option Rep × State × Session)
  /-- the requests of the last round of an attempt -/
  Last : Req → Prop
  /-- what the channel to an honest server shows of a request -/
  shown : Req → Shown
  start : Sets Server T → Client
  next : Client → W → Coins → (Server → Option Rep) → Alg Y (Client × (Server → Option Req) × Option (Option K))

attribute [instance] Scheme.finite₀ Scheme.nonempty₀ Scheme.finite Scheme.nonempty

variable {Server W K : Type} {T : ℕ}

/-- The parameters of a game: the corrupt servers `M`, the dictionary `D`, names `C` for honest clients, the password
`typed m pw` that a user types under the index `m`, and the law of the oracle. -/
structure Scheme.Game (P : Scheme Y Server T W K) where
  (D C I Ω : Type)
  [finiteD : Fintype D]
  [finiteC : Fintype C]
  [finiteΩ : Fintype Ω]
  M : Finset Server
  word : D ↪ W
  typed : I → D → W
  oracle : Ω → Oracle Y

attribute [instance] Scheme.Game.finiteD Scheme.Game.finiteC Scheme.Game.finiteΩ

variable {P : Scheme Y Server T W K} (G : P.Game)

namespace Scheme.Game

/-- What the adversary can do. -/
inductive Move
  /-- query the oracle -/
  | query (x : X) (h : P.Public x)
  /-- send a request to the honest server `k` in its own session number `n` -/
  | request (k : Server) (n : ℕ) (req : P.Req)
  /-- start the honest client `c` on the set `S` -/
  | start (c : G.C) (S : Sets Server T)
  /-- deliver the request of `c` to the honest server `k`, and its reply to `c` -/
  | deliver (c : G.C) (k : Server)
  /-- reply to `c` for the corrupt server `k` -/
  | reply (c : G.C) (k : Server) (rep : P.Rep)
  /-- make `c` read a refusal from `k` -/
  | refuse (c : G.C) (k : Server)
  /-- let `c` take its step, with the password typed under `m` -/
  | advance (c : G.C) (m : G.I)

/-- What the adversary sees after a move: of a delivery whether the server served, of a step of a client its requests
to corrupt servers, what the channels show of the others, and its output. -/
@[reducible] def Move.Seen : G.Move → Type
  | .query x _ => Y x
  | .request .. => Option P.Rep
  | .deliver .. => Bool
  | .advance .. => (Server → Option (P.Req ⊕ P.Shown)) × Option (Option K)
  | _ => Unit

/-- The state of all honest parties, and the records that the bounds speak of. -/
structure Run where
  state : Server → P.State
  session : Server → ℕ ⊕ G.C → P.Session
  client : G.C → Option P.Client
  sent : G.C → Server → Option P.Req
  inbox : G.C → Server → Option (Option P.Rep)
  /-- the queries of the adversary -/
  asked : List X
  /-- the requests of the adversary to honest servers, each with whether it was served -/
  requests : List (Server × P.Req × Bool)
  /-- the steps of honest clients on replies to requests of the last round, none of them a refusal -/
  tests : ℕ
  /-- an honest client returned another key than that of the set-up -/
  wrong : Prop

def Run.init : G.Run :=
  ⟨fun _ => P.state, fun _ _ => P.session, fun _ => none, fun _ _ => none, fun _ _ => none, [], [], 0, False⟩

variable {G}

noncomputable def Run.answers (s : G.Run) : ℕ := s.requests.countP fun r => r.2.2 ∧ P.Last r.2.1

noncomputable def Run.hashes (s : G.Run) : ℕ := s.asked.countP fun x => P.Counted x

variable (G) in
/-- What the honest parties compute, with an oracle `Y'`: answers to queries, replies of servers (in a session of the
adversary or of an honest client) and steps of clients. `key` is the key of the set-up, and the adversary is shown
`hide k` for a key `k`. -/
structure Parties (Y' : X' → Type) where
  ask : ∀ x, Alg Y' (Y x)
  serve : Server → ℕ ⊕ G.C → P.State → P.Session → P.Req → Alg Y' (Option P.Rep × P.State × P.Session)
  next : G.C → G.I → P.Client → (Server → Option P.Rep) →
    Alg Y' (P.Client × (Server → Option P.Req) × Option (Option K))
  key : K
  hide : K → K

/-- The server `k` handles a request in the session `n`. -/
noncomputable def Parties.handle (H : G.Parties Y') (s : G.Run) (k : Server) (n : ℕ ⊕ G.C) (req : P.Req) :
    Alg Y' (Option P.Rep × G.Run) := do
  let r ← H.serve k n (s.state k) (s.session k n) req
  pure (r.1, { s with state := Function.update s.state k r.2.1
                      session := Function.update s.session k (Function.update (s.session k) n r.2.2) })

noncomputable def Run.keep (s : G.Run) (c : G.C) (k : Server) (rep : Option P.Rep) : G.Run :=
  { s with inbox := Function.update s.inbox c (Function.update (s.inbox c) k (some rep)) }

/-- One move. -/
noncomputable def Parties.step (H : G.Parties Y') (s : G.Run) : ∀ move : G.Move, Alg Y' (move.Seen × G.Run)
  | .query x _ => do
    let y ← H.ask x
    pure (y, { s with asked := x :: s.asked })
  | .request k n req =>
    if k ∈ G.M then pure (none, s) else do
      let r ← H.handle s k (.inl n) req
      pure (r.1, { r.2 with requests := (k, req, r.1.isSome) :: s.requests })
  | .start c S =>
    pure ((), if s.client c = none then { s with client := Function.update s.client c (some (P.start S)) } else s)
  | .deliver c k =>
    match s.sent c k with
    | none => pure (false, s)
    | some req =>
      if k ∈ G.M ∨ s.inbox c k ≠ none then pure (false, s) else do
        let r ← H.handle s k (.inr c) req
        pure (r.1.isSome, r.2.keep c k r.1)
  | .reply c k rep => pure ((), if k ∈ G.M ∧ s.inbox c k = none then s.keep c k (some rep) else s)
  | .refuse c k => pure ((), s.keep c k none)
  | .advance c m =>
    match s.client c with
    | none => pure ((fun _ => none, none), s)
    | some now =>
      if ∃ k, s.sent c k ≠ none ∧ s.inbox c k = none then pure ((fun _ => none, none), s) else do
        let r ← H.next c m now fun k => if s.sent c k = none then none else (s.inbox c k).join
        let test := (∃ k req, s.sent c k = some req ∧ P.Last req) ∧ ∀ k, s.sent c k ≠ none → s.inbox c k ≠ some none
        pure ((fun k => (r.2.1 k).map fun req => if k ∈ G.M then .inl req else .inr (P.shown req),
               r.2.2.map (Option.map H.hide)),
          { s with client := Function.update s.client c (some r.1)
                   sent := Function.update s.sent c r.2.1
                   inbox := Function.update s.inbox c fun _ => none
                   tests := if test then s.tests + 1 else s.tests
                   wrong := s.wrong ∨ ∃ k, r.2.2 = some (some k) ∧ k ≠ H.key })

variable (G)

/-- An adversary gets the challenge key and the values that the set-up gives to the corrupt servers. -/
abbrev Adversary := K → (G.M → P.Stored) → Alg (Move.Seen (G := G)) Bool

/-- The password, the random key, and the coins of the set-up and of the honest clients. -/
abbrev Draw := G.D × K × P.Coins₀ × (G.C → P.Coins)

variable {G} (A : G.Adversary)

/-- The game with challenge bit `real`, stopped at a move that would leave `ok`. -/
noncomputable def play (ok : G.Run → Prop) (real : Bool) : G.Draw → Alg Y (Bool × G.Run)
  | (pw, random, r₀, coins) => do
    let (key, stored) ← P.setup (G.word pw) r₀
    let H : G.Parties Y :=
      { ask := Alg.query, key, hide k := if real then k else random
        serve k _ := P.serve k (stored k)
        next c m now := P.next now (G.typed m pw) (coins c) }
    (A (H.hide key) fun k => stored k).play H.step ok (Run.init G)

/-- The output and the last state of the game that is never stopped. -/
noncomputable def result (real : Bool) (ω : G.Ω × G.Draw) : Bool × G.Run :=
  (play A (fun _ => True) real ω.2).run (G.oracle ω.1)

noncomputable def advantage [Fintype K] : ℝ :=
  |Pr (fun ω => (result A true ω).1 = true) - Pr fun ω => (result A false ω).1 = true|

/-- At most `qS` answers, `qH` counted queries and `qU` tests. -/
def Run.Within (qS qH qU : ℕ) (s : G.Run) : Prop := s.answers ≤ qS ∧ s.hashes ≤ qH ∧ s.tests ≤ qU

def Within (qS qH qU : ℕ) : Prop := ∀ real ω, (result A real ω).2.Within qS qH qU

end Scheme.Game

/-- An undisturbed recovery with honest servers returns `key`: every request is served at once, and the reply arrives. -/
inductive Scheme.Recovers (P : Scheme Y Server T W K) (O : Oracle Y) (stored : Server → P.Stored) (pw : W) (r : P.Coins)
    (key : K) : P.Client → (Server → Option P.Rep) → (Server → P.State × P.Session) → Prop
  | done {now replies st} : ((P.next now pw r replies).run O).2.2 = some (some key) →
      Recovers P O stored pw r key now replies st
  | round {now replies st later sent} {served : Server → Option P.Rep × P.State × P.Session} :
      (P.next now pw r replies).run O = (later, sent, none) →
      (∀ k, served k = match sent k with
        | none => (none, st k)
        | some req => (P.serve k (stored k) (st k).1 (st k).2 req).run O) →
      Recovers P O stored pw r key later (fun k => (served k).1) (fun k => (served k).2) →
      Recovers P O stored pw r key now replies st

end OneRound
