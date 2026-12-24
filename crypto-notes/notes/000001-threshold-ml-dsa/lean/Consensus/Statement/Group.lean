import Consensus.Statement.Side
import Common.Threshold
import Common.Threshold.Statement.Lists
/-! # A client on one signature under the group key

A threshold scheme signs beside consensus, and a client accepts a header on one valid signature under a key that it
trusts. The scheme is a black box of `Common.Threshold`: its game runs as it is, in any environment and under any model of
corruption, and the nodes of the chain stand between it and the adversary. A message names a header by its digest, or
names none, as the certificate of a short-lived key does. The parties of the scheme hold keys of their own, apart from
the vote keys. For a signer that uses the vote keys themselves, `SideClient` bears the part of the chain, and the part of
the signer needs a proof of its own. -/
noncomputable section
namespace Consensus
open Common Common.Threshold Classical Finset

variable {τ : Types} {O α : Type} {RO : O → Type} (TS : Scheme τ O RO) (M : Model TS) (G : Setting) (n : ℕ)

/-- How the scheme meets the chain: the digest of a header that a message names, if any, and the steps before which a
party asks its node. -/
structure Signing where
  (names : τ.Msg → Option Digest) (gate : Command τ ⊕ TS.In → Prop)
/-- Where the test stands. Counted at approval, each command to sign is tested. Counted at release (`late`), each step that
can release a last message is tested, and earlier rounds may run before the header is final. -/
def Signing.Gates (sg : Signing TS) : (late : Bool) → Prop
  | false => ∀ r, sg.gate (.inl (.sign r))
  | true => ∀ i run x c st, ¬ sg.gate x → Leaves (fun r => ∀ y, .release y ∉ r.1.2) (TS.step i run x c st)

/-- The calls of the joint adversary: calls to the chain's honest parties, and moves of the threshold game. -/
abbrev JCall := Call ⊕ Move TS
abbrev JReply : JCall TS → Type := Two (fun _ => Option Bytes) Move.Reply
/-- The joint adversary starts as the threshold game's adversary starts. It outputs a key, a message and a signature,
with the header that the client is shown. -/
abbrev Joint := τ.Pub × (τ.Id → Option TS.State) → Prog (JCall TS) (JReply TS) (Forgery τ × Header)
/-- A test is named by the machine and the run that ask for it. -/
abbrev Tag (τ : Types) := τ.Id × ℕ
/-- A program that makes moves of the threshold game and calls to the chain. -/
abbrev Both := Prog (Move TS ⊕ Ask (Tag τ)) (Two Move.Reply Ask.Reply)
/-- The command that started each run of each machine. -/
abbrev Runs (τ : Types) := τ.Id → ℕ → Option (Command τ)

variable (sg : Signing TS)
/-- The test before a step. It passes in a run that signs no header, asks the chain in a run that signs one, and fails in
a run that no command has started. -/
def test (i : τ.Id) (run : ℕ) : Option (Command τ) → Both TS Bool
  | some (.sign r) => match sg.names r.msg with
    | some d => call (R := Two Move.Reply Ask.Reply) (.inr (.inr ((i, run), d)))
    | none => pure true
  | some _ => pure true
  | none => pure false
/-- The nodes. A step at the gate goes on only if its test passes. Other moves, and calls to the chain, go on as they
are. -/
def nodes : (x : JCall TS) → Runs τ → Both TS (JReply TS x × Runs τ)
  | .inl c, a => (·, a) <$> call (R := Two Move.Reply Ask.Reply) (.inr (.inl c))
  | .inr (.step i run x), a => do
    let t := x.elim some fun _ => a i run
    if ← (if sg.gate x then test TS sg i run t else pure true) then
      let y ← call (R := Two Move.Reply Ask.Reply) (.inl (.step i run x))
      pure (y, if y.isSome then fun j k => if j = i ∧ k = run then t else a j k else a)
    else pure (none, a)
  | .inr m, a => (·, a) <$> call (R := Two Move.Reply Ask.Reply) (.inl m)
/-- The joint adversary with the nodes. -/
def fronted (J : Joint TS) (x : τ.Pub × (τ.Id → Option TS.State)) : Both TS (Forgery τ × Header) :=
  Prod.fst <$> (J x).serve (nodes TS sg) fun _ _ => none

/-- A closed program as part of any other. -/
def lift {Q : Type} {R : Q → Type} (p : Closed α) : Prog Q R α := p.via fun x => x.elim

/-! ## The joint game, as a threshold game -/

/-- The chain's honest parties and the store of vote keys answer the calls to the chain. -/
def chainInside : (x : Move TS ⊕ Ask (Tag τ)) → Record (Tag τ) × Store →
    Prog (Move TS) Move.Reply (Two Move.Reply Ask.Reply x × (Record (Tag τ) × Store))
  | .inl m, s => (·, s) <$> call (R := Move.Reply) m
  | .inr q, (s, st) => (fun r => (r.1.1, r.1.2, r.2)) <$> lift ((sideAnswer G q s).serve (store (S G) n) st)
/-- The threshold game's adversary that holds the joint adversary, the nodes and the whole chain. -/
def embed (J : Joint TS) : Common.Threshold.Adversary TS ((Forgery τ × Header) × Record (Tag τ)) := fun x =>
  (fun r => (r.1, r.2.1)) <$> (fronted TS sg J x).serve (chainInside TS G n) (([], []), [], [])
/-- The reduction to the threshold game: the same adversary, with the forgery alone as output. -/
def groupForger (J : Joint TS) : Common.Threshold.Adversary TS (Forgery τ) := fun x => (·.1.1) <$> embed TS G n sg J x

/-- Party c took part in the request r, at approval or at release, in a run that passed a test on the digest that the
request's message names, at a time when the premises did not hold: a member that lags behind, say, and is shown a list
made with keys that leaked late. -/
def Misled (late : Bool) (tests : List (Tag τ × Digest × Log)) (w : Common.Threshold.Log TS) (c : τ.Card)
    (r : Request τ) : Prop :=
  w.Party c fun i => ∃ run, w.Started i run (.sign r) ∧ (late → ∃ y, w.Noted i run (.release y)) ∧
    ∃ d early, sg.names r.msg = some d ∧ ((i, run), d, early) ∈ tests ∧ ¬ Covered G early d
/-- The client accepts a header that is off the chain, on a valid signature under a protected key on a message that names
it, though the misled parties alone do not excuse the message. At level 0 this premise says that no party was misled on
this message, and at level 1 that the misled and the corrupt parties stay under the threshold. -/
def clientWrong (late : Bool) (level : Fin 5) : Goal TS ((Forgery τ × Header) × Record (Tag τ)) :=
  fun ((f, h), log, tests) g => do
    let ok ← M.valid g.log level f
    pure (ok ∧ sg.names f.msg = some (digest (S G) h) ∧ M.New g.log (Misled TS G sg late tests g.log) late level f ∧
      Off G log h)

/-! ## The joint game, as a game of lists -/

/-- The environment as a host. -/
def envHost (E : Env O RO) (x : O) (s : E.σ) : Closed (RO x × E.σ) := sample (E.answer x s)
/-- The threshold game and its environment answer the moves. -/
def signerInside (E : Env O RO) : (x : Move TS ⊕ Ask (Tag τ)) → Config TS × E.σ →
    Prog (Ask (Tag τ)) Ask.Reply (Two Move.Reply Ask.Reply x × (Config TS × E.σ))
  | .inl m, (g, s) => (fun r => (r.1.1, r.1.2, r.2)) <$> lift ((M.answer m g).serve (envHost E) s)
  | .inr q, s => (·, s) <$> call (R := Ask.Reply) q
/-- The adversary of the game of lists that holds the joint adversary, the nodes, all parties of the threshold scheme
and its environment. The forgers of votes and the finder of collisions run it once. -/
def around (E : Env O RO) (C : Finset τ.Id) (J : Joint TS) : Prog (Ask (Tag τ)) Ask.Reply (Header × Unit) := do
  let ((pub, state, shared), s) ← lift (TS.setup.serve (envHost E) (← sample E.start))
  let r ← (fronted TS sg J (pub, fun i => if i ∈ C then some (state i) else none)).serve (signerInside TS M E)
    (⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩, s)
  pure (r.1.2, ())
/-- The part of the bound that the lists bear. -/
def listsTerm (A : SideAdversary (Tag τ) Unit) : ℝ :=
  ∑ i ∈ range n, (S G).euf (forger (S G) n i (sideRun G A)) + (S G).coll (sideFinder G n A)

/-- **A client on one signature under the group key.** With the test at the gate, under a protected key and on a message that misled parties do not excuse, it
accepts a header that is off the chain only by a forgery of the
threshold scheme, a forgery under one of the n honest vote keys or a collision of the hash. This holds at each level of
unforgeability, counted at approval or at release. -/
def GroupClient : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (TS : Scheme τ O RO) (M : Model TS) (E : Env O RO)
  (C : Finset τ.Id) (G : Setting) (n : ℕ) (sg : Signing TS) (J : Joint TS) (late : Bool) (level : Fin 5),
  2 ≤ G.length → sg.Gates TS late →
  M.adv E C (clientWrong TS M G sg late level) (embed TS G n sg J) ≤
    M.adv E C (if late then M.unanswered level else M.unapproved level) (groupForger TS G n sg J) +
      listsTerm G n (around TS M sg E C J)

/-- **The same for a key that is a list of members.** In the list of `Common.Threshold` each member signs the message with
a key of its own, from a trusted set-up and apart from the vote keys. The corrupt members C are fixed before the run, and
the oracle is fixed. The code of statements is one-to-one, and the members' verifier draws nothing. Counted at approval, the threshold scheme's term is then the
sum, over the N - |C| honest members, of the advantages of
forging their signature scheme. -/
def GroupList : Prop := ∀ (Q : Type) (R : Q → Type) (N : ℕ) (Γ : SigScheme Q R) [Nonempty Γ.Sig]
  (code : Witness.Statement N → Bytes) (g : (x : Q) → R x) (C : Finset (Fin N)) (G : Setting) (n : ℕ)
  (sg : Signing (Witness.list (Γ := Γ) code)) (J : Joint (Witness.list (Γ := Γ) code)) (level : Fin 5),
  2 ≤ G.length → sg.Gates _ false → Function.Injective code → (∀ pk m s, NoDraw (Γ.verify pk m s)) →
  (Witness.listModel code).adv (.fixed g) C (clientWrong _ (Witness.listModel code) G sg false level) (embed _ G n sg J) ≤
    ∑ j ∈ univ \ C, Γ.euf (.fixed g) (Witness.toEuf code C (groupForger _ G n sg J) j) +
      listsTerm G n (around _ (Witness.listModel code) sg (.fixed g) C J)

end Consensus
