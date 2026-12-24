import Resets.Statement.Counts
/-! # One good quorum in each session bears copies and bad sources

A protocol whose sessions share nothing but a constant store is compiled into a *guarded* form.

* A session has a header: its signers, and one string from the random source of each.
* The coins of a step are the value of the party's private random function at the whole transcript so far.
* A party echoes the inputs of a round, and runs the round once `quorum` signers have echoed the same transcript.

The adversary chooses each string, so sources may be known, biased or repeat. It copies any process at any time, which
covers snapshots, resumed machines and, since the store never changes, restored disks. The claim is that this gives it
nothing beyond an attack on the protocol itself, as long as two quorums of each session share a signer that is honest
and has one process.

*The budget* reads the whole game: a copied process, or a repeated string, counts in each session that lists its string,
whenever that session runs. With `c` corrupt and `e` hit signers among `m` and a quorum `h`, it asks for
`c + e < 2 h - m`. That bears 8 hits at `m = h = 17`, `c = 8`, and none at `m = h`, `c = m - 1` or at `m = 25`,
`h = 17`, `c = 8`. The network picks the header, so the bound must hold for each header that parties do not refuse.

*Ideal or left out.* The private random functions and the echoes are ideal here (`Statement/Keyed` makes them from keys),
and a transcript stands where a real party holds its hash (`Statement/Digests` hashes it). A party waits for the echoes
before it steps (`Statement/Sealed` has the form that does not wait). Corruption is static. The set-up is sound, and the
store never changes, so a key that outlives a session comes from the set-up. The signers of a session are fixed before
its first coins. The plain protocol uses no ideal resource. A command is spent once in each process, so it can run in
each session whose header it fits: caps on runs, the one-more forms and the strong forms do not carry over. No claim says
that the guarded form signs when the plain one does, beyond the runs in `Witness/Copy`. `MoulinMajority/Sessions` writes
the batches and online phases of majority Moulin as an instance. -/
noncomputable section
namespace Resets
open Classical Finset Function Common Common.Threshold

/-- A protocol in sessions. A step reads the party's store, the memory and the number of one session, an input and
coins, and writes that memory alone. A session may hold several runs, such as a batch of nonces and the signings that spend it: each input
carries the number of its run. -/
structure Sessions (τ : Types) (O : Type) (RO : O → Type) where
  (In Out Store Mem Coins : Type)
  setup : Prog O RO (τ.Pub × (τ.Id → Store))
  card : τ.Pub → τ.Id → τ.Card
  given : τ.Pub → Holding τ → Prop
  coins : PMF Coins
  fresh : Mem
  next : τ.Id → Store → Mem → ℕ → ℕ × (Command τ ⊕ In) → Coins → Prog O RO ((Out × List (Note τ)) × Mem)
  /-- A step draws from its coins alone. -/
  tossed : ∀ i s m n x c, NoDraw (next i s m n x c)
  verify : τ.Pub → τ.Key → τ.Msg → τ.Sig → Prog O RO Prop
  echo : τ.Aux → τ.Card → Option τ.Token
variable {τ : Types} {O α : Type} {RO : O → Type} (P : Sessions τ O RO)

/-- The protocol as it stands: the game's run `⟨n, k⟩` is run `k` of session `n`. -/
abbrev Sessions.plain : Scheme τ O RO := { P with
  State := P.Store × (ℕ → P.Mem)
  setup := (fun r => (r.1, fun i => (r.2 i, fun _ => P.fresh), ())) <$> P.setup
  step := fun i run x c s => onOracles <| (fun r => (r.1, s.1, update s.2 run.unpair.1 r.2)) <$>
    P.next i s.1 (s.2 run.unpair.1) run.unpair.1 (run.unpair.2, x) c
  ideal := fun _ _ x _ => x.elim }

/-! ## The guarded form -/
/-- The headers of sessions. A header names its signers, the string that each drew from its random source, and the
quorum of echoes. Its number encodes the whole header with no collisions, so it is no short digest, and the protocol gets
it as the number of the session (`Statement/Named` hashes it). A party takes a command in a session only if it fits the
header, which can ask for the request's name, or for its signers when cards are fixed before the set-up. -/
structure Headers (τ : Types) where
  (Head Str : Type) (signers : Head → Finset τ.Id) (string : Head → τ.Id → Str) (quorum : Head → ℕ)
  (number : Head ↪ ℕ) (fits : Head → Command τ → Prop)
variable (U : Headers τ)
/-- The inputs of all parties in one round. The network knows them all. -/
abbrev Sessions.Round := τ.Id → ℕ × (Command τ ⊕ P.In)
/-- A transcript: the header, and the rounds, newest first. -/
abbrev Sessions.Node := U.Head × List P.Round
/-- What a process has seen: the rounds that it has run, and the round that it has echoed and not yet run. -/
structure Sessions.View where (head : U.Head) (past : List P.Round) (pending : Option P.Round)
/-- What the network may ask of a machine, for its process `p`. -/
inductive Sessions.Order
  /-- Start a process. Its source gave the string that the header lists for it. -/
  | start (p : ℕ) (head : U.Head)
  /-- The fault: `p'` becomes a copy of `p`, memory included. -/
  | copy (p p' : ℕ)
  /-- Take the inputs of the next round, and echo them. -/
  | offer (p : ℕ) (X : P.Round)
  /-- Run the round that was echoed. -/
  | go (p : ℕ)
inductive Sessions.Said
  | refused | done
  /-- The new process `p` holds the string `u`. -/
  | holds (p : ℕ) (u : U.Str)
  /-- A round of this session ran and sent `y`. -/
  | ran (head : U.Head) (y : P.Out)
/-- The public part of a machine's state: the commands that its operator gave, with their runs, and its processes. The number of a run is the game's, so a
machine gets one command under each number for all sessions, where the plain protocol takes one in each session. -/
structure Sessions.Desk where (armed : List (ℕ × Command τ)) (procs : ℕ → Option (P.View U))
/-- A machine: its store, its desk, the memory of each process, and the values of its private random function that were
read so far. All processes share that function, as they share the key of a PRF. -/
structure Sessions.Machine where
  (store : P.Store) (desk : P.Desk U) (mem : ℕ → P.Mem) (table : P.Node U → Option P.Coins)
/-- Ideal echoes: a party echoes a transcript in its own name, and asks how many signers have echoed one. -/
inductive Sessions.Echo | post (n : P.Node U) | heard (n : P.Node U)
variable {P U}
abbrev Sessions.Echo.Ans : P.Echo U → Type | .post _ => Unit | .heard _ => ℕ
def Sessions.Echo.serve (caller : Option τ.Id) : (x : P.Echo U) → Set (τ.Id × P.Node U) → x.Ans × Set (τ.Id × P.Node U)
  | .post n, z => ((), caller.elim z fun i => insert (i, n) z)
  | .heard n, z => (#{j ∈ U.signers n.1 | (j, n) ∈ z}, z)
/-- A process of party `i` takes a command that its operator gave, once, and messages for runs that it has begun. -/
def Sessions.Takes (H : U.Head) (i : τ.Id) (armed : List (ℕ × Command τ)) (past : List P.Round) :
    ℕ × (Command τ ⊕ P.In) → Prop
  | (k, .inl t) => (k, t) ∈ armed ∧ U.fits H t ∧ ∀ Y ∈ past, ∀ t', Y i ≠ (k, .inl t')
  | (k, .inr _) => ∃ Y ∈ past, ∃ t', Y i = (k, .inl t')
/-- What an order asks for beyond a change of the desk. -/
inductive Sessions.Deed (P : Sessions τ O RO) (U : Headers τ)
  | none | fresh (p : ℕ) | clone (p p' : ℕ) | post (n : P.Node U)
  | run (p : ℕ) (head : U.Head) (past : List P.Round) (X : P.Round)
/-- The rules of the desk of party `i`: the new desk, the answer and the deed. For `run` the desk moves on
with no test of the quorum. The forms that wait for echoes keep the new desk only if the quorum is there. -/
def Sessions.Desk.take (i : τ.Id) (run : ℕ) (d : P.Desk U) : Command τ ⊕ P.Order U → P.Desk U × P.Said U × P.Deed U
  | .inl t => ({ d with armed := (run, t) :: d.armed }, .done, .none)
  | .inr (.start p H) => if d.procs p = none ∧ i ∈ U.signers H then
      ({ d with procs := update d.procs p (some ⟨H, [], none⟩) }, .holds p (U.string H i), .fresh p) else (d, .refused, .none)
  | .inr (.copy p p') => match d.procs p, d.procs p' with
    | some v, none => ({ d with procs := update d.procs p' (some v) }, .holds p' (U.string v.head i), .clone p p')
    | _, _ => (d, .refused, .none)
  | .inr (.offer p X) => match d.procs p with
    | some ⟨H, past, none⟩ => if P.Takes H i d.armed past (X i) then
        ({ d with procs := update d.procs p (some ⟨H, past, some X⟩) }, .done, .post (H, X :: past))
      else (d, .refused, .none)
    | _ => (d, .refused, .none)
  | .inr (.go p) => match d.procs p with
    | some ⟨H, past, some X⟩ => if (X i).1 = run then
        ({ d with procs := update d.procs p (some ⟨H, X :: past, none⟩) }, .done, .run p H past X)
      else (d, .refused, .none)
    | _ => (d, .refused, .none)
variable (P U)
/-- The guarded form. A header that parties refuse has a quorum above its number of signers. -/
abbrev Sessions.guarded : Scheme τ O RO := { P with
  In := P.Order U
  Out := P.Said U
  State := P.Machine U
  Shared := Set (τ.Id × P.Node U)
  Ask := P.Echo U
  Ans := Echo.Ans
  setup := (fun r => (r.1, fun i => ⟨r.2 i, ⟨[], fun _ => none⟩, fun _ => P.fresh, fun _ => none⟩, ∅)) <$> P.setup
  step := fun i run x c s =>
    let (d, a, deed) := s.desk.take i run x
    match deed with
    | .none => pure ((a, []), { s with desk := d })
    | .fresh p => pure ((a, []), { s with desk := d, mem := update s.mem p P.fresh })
    | .clone p p' => pure ((a, []), { s with desk := d, mem := update s.mem p' (s.mem p) })
    | .post n => do
      let _ ← call (R := Two RO Echo.Ans) (.inr (.post n))
      pure ((a, []), { s with desk := d })
    | .run p H past X => do
      let n : P.Node U := (H, X :: past)
      if U.quorum H ≤ (← call (R := Two RO Echo.Ans) (.inr (.heard n))) then
        let c := (s.table n).getD c
        let r ← onOracles (P.next i s.store (s.mem p) (U.number H) (X i) c)
        pure ((.ran H r.1.1, r.1.2), ⟨s.store, d, update s.mem p r.2, update s.table n (some c)⟩)
      else pure ((.refused, []), s)
  ideal := fun _ caller x z => pure (x.serve caller z) }

/-! ## The budget -/
variable {P U} (w : Log (P.guarded U))
/-- Party `j` is honest, and at most one of its processes ever held the string `u`: its source did not give the
string twice, and the process was not copied. -/
def Good (j : τ.Id) (u : U.Str) : Prop := ¬ w.Corrupt j ∧ ∀ p p' r r' x x' n n',
  .step j r x (.holds p u) n ∈ w.events → .step j r' x' (.holds p' u) n' ∈ w.events → p = p'
/-- In each session in which an honest party ran a round, `b` of the `m` signers are not good, with
`m + b < 2 h` for the quorum `h`. At `h = m` this asks for one good signer. -/
def Budget : Prop := ∀ (H : U.Head) i r x y n, .step i r x (.ran H y) n ∈ w.events →
  #(U.signers H) + #{j ∈ U.signers H | ¬ Good w j (U.string H j)} < 2 * U.quorum H
/-- The goal, reached within the budget. -/
def within (win : Goal (P.guarded U) α) : Goal (P.guarded U) α := fun a g => do
  pure ((← win a g) ∧ Budget g.log)

/-! ## The reduction -/
/-- What the reduction keeps, all of it public: desks, begun runs, echoes, and the answer of each round that ran. -/
structure Books (P : Sessions τ O RO) (U : Headers τ) where
  (desk : τ.Id → P.Desk U) (begun : List (τ.Id × ℕ)) (echoed : Set (τ.Id × P.Node U))
  (sent : τ.Id × P.Node U → Option (P.Out × List (Note τ)))
variable (C : Finset τ.Id)
/-- The reduction keeps the desks itself. The first time that a round runs at a transcript it passes the input to the
plain protocol, in the session with the header's number. Each later time it repeats the answer. -/
def replay : (x : Move (P.guarded U)) → Books P U → Prog (Move P.plain) Move.Reply (x.Reply × Books P U)
  | .oracle x, b => (·, b) <$> call (R := Move.Reply) (Move.oracle x)
  | .corrupt _, b => pure (none, b)
  | .ideal c x, b => pure <| if ∀ i ∈ c, i ∈ C then
      (some (x.serve c b.echoed).1, { b with echoed := (x.serve c b.echoed).2 }) else (none, b)
  | .step i run x, b => if i ∈ C ∨ x.isLeft ∧ (i, run) ∈ b.begun then pure (none, b) else
    let (d, a, deed) := (b.desk i).take i run x
    let b' := { b with desk := update b.desk i d, begun := if x.isLeft then (i, run) :: b.begun else b.begun }
    match deed with
    | .post n => pure (some (a, []), { b' with echoed := insert (i, n) b.echoed })
    | .run _ H past X =>
      let n : P.Node U := (H, X :: past)
      if U.quorum H ≤ #{j ∈ U.signers H | (j, n) ∈ b.echoed} then
        match b.sent (i, n) with
        | some y => pure (some (.ran H y.1, y.2), b')
        | none => (fun r => (r.map fun y => (.ran H y.1, y.2), { b' with sent := update b.sent (i, n) r })) <$>
            call (R := Move.Reply) (Move.step i (Nat.pair (U.number H) (X i).1) (X i).2)
      else pure (some (.refused, []), b)
    | _ => pure (some (a, []), b')
/-- The reduction corrupts the same machines, runs the adversary once and makes at most one move for each of its moves. -/
def unguard (A : Adversary (P.guarded U) α) : Adversary P.plain α := fun (pub, st) =>
  Prod.fst <$> (A (pub, fun i => (st i).map fun s => ⟨s.1, ⟨[], fun _ => none⟩, fun _ => P.fresh, fun _ => none⟩)).serve
    (replay C) ⟨fun _ => ⟨[], fun _ => none⟩, [], ∅, fun _ => none⟩

/-- The oracles give one answer to one call, as random oracles and fixed functions do. -/
def Repeats (E : Env O RO) : Prop := ∀ x s, ∀ r ∈ (E.answer x s).support,
  E.answer x r.2 = .pure r ∧ ∀ y v, E.answer y s = .pure (v, s) → E.answer y r.2 = .pure (v, r.2)

/-- Within the budget, an attack on the guarded form with chosen strings and copies succeeds no more often than the
reduction's attack on the plain protocol with neither: forgery at each level and for each way of counting, and recovery
of a secret that the stores fix. The reduction costs no more than the adversary. -/
def Guarded : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (P : Sessions τ O RO) (U : Headers τ)
  (f : Committee τ → ℕ) (E : Env O RO) (C : Finset τ.Id), Repeats E →
  let G : Model (P.guarded U) := .static f; let M : Model P.plain := .static f
  (∀ (A : Adversary (P.guarded U) (Forgery τ)) (l : Fin 5),
    G.adv E C (within (G.unapproved l)) A ≤ M.adv E C (M.unapproved l) (unguard C A) ∧
    G.adv E C (within (G.unanswered l)) A ≤ M.adv E C (M.unanswered l) (unguard C A) ∧
    G.adv E C (within (G.unreleased l)) A ≤ M.adv E C (M.unreleased l) (unguard C A)) ∧
  (∀ (β : Type) (secret : (τ.Id → P.Store) → Holding τ → β → Prop) (A : Adversary (P.guarded U) (Holding τ × β)),
    G.adv E C (within (G.recovered fun g => secret fun i => (g.state i).store)) A ≤
      M.adv E C (M.recovered fun g => secret fun i => (g.state i).1) (unguard C A)) ∧
  ∀ (α : Type) (A : Adversary (P.guarded U) α), Cheap A (unguard C A)
end Resets
