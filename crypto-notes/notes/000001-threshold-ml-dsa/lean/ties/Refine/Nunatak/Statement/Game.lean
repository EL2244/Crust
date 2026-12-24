import Refine.Nunatak.Statement.Party
/-!
# The signing game, played with the translated calls

The honest parties of this game are values of the crate, and the adversary sends them bytes. As in the model, key generation
and the preparation of batches are ideal: Protocol.parties draws the records of a batch, and each honest signer takes its part
through the crate's own call keep. The values that a party expands from a pair key are read from these records, so the
expansion counts as a random function under the pair key that the corrupt party lacks, and the adversary names the values
under the other two. The key of a link is uniform if both signers are honest, and the adversary names it otherwise. The MAC is
any function. H is SHAKE256, the matrix is that of ExpandA, and the crate mldsa's verifier judges the forgery, on any formatted message
(Algorithm 8, on which Algorithms 3 and 5 rest). A call that does
not return counts as a win.

The claim: such an adversary wins at most as often as the adversary toModel A wins the model's game, apart from the chance
that a MAC passes between two honest signers on bytes for which neither made one. So the model's bounds hold for the code.
Statement.Link shows that this chance is the win of a written forger against the MAC.

**Limits.** At most 2^20 batches run in all, a message to sign has under 2^29 bytes, one between signers under 2^40, and words have 64 bits. Not covered: the
engine that prepares a batch and key generation, which the model takes as ideal too; the security of KMAC as the expansion and
as the MAC; copies or rollbacks of a party's state; timing. The game does not count signatures for each approval. A signer keeps a
batch once by the game's rule; the crate keeps a name once by its list seen, which the claims on batches cover.
-/
noncomputable section
namespace Refine.Nunatak.Code
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function Wire Finset
open nunatak (Abort)
open scoped BigOperators

/-! ## The ideal preparation -/

/-- What the adversary names for a batch, of which the model reads what P* holds, and the key of the link. -/
structure Named where
  (keys : Signer → BatchKey) (tags : Signer → Fin 256 → Tag) (X : ℕ → Piece → NoncePiece) (P : ℕ → Piece → AttemptPiece)
  (eta : ℕ → Signer → Eta) (once : ℕ → Signer → AttemptKey etaMac) (dealt : ℕ → Signer → AttemptTags etaMac)
  (link : Fin 32 → Fin 256)
/-- What the model shows of a batch. -/
abbrev Shown := Option (Fin 256 → Tag) × List (Option (Vec 5 (ZMod 8))) × List (Option (Eta × AttemptTags etaMac))
/-- A batch runs under a new name, on a valid plan whose old nonces exist under the same roles. -/
def Runnable (N : Names) (roles : Roles) (sid : Bytes) (plan : nunatak.engine.Plan) : Prop :=
  sid.length = 64 ∧ sid ∉ N.batches ∧ N.batches.length < 2 ^ 20 ∧ nunatak.engine.Plan.valid plan = ok true ∧ IsRoles plan.roles roles ∧
  ∀ o ∈ plan.old.val, (oldName o, roles) ∈ N.nonces
def askModel (x : Protocol.Ask etaMac) : Below x.Reply := call (R := Two world.R Protocol.Ask.Reply) (Sum.inr x)
/-- The model's batch, its fresh nonces and its attempts, with their names. -/
def prepare (N : Names) (roles : Roles) (sid : Bytes) (plan : nunatak.engine.Plan) (v : Named) : Below (Shown × Names) := do
  let fresh := (List.range plan.fresh.val).map (sid, ·)
  let nonces := N.nonces ++ fresh.map (·, roles)
  let tags ← askModel (.batch roles v.keys v.tags)
  let gs ← (List.range plan.fresh.val).mapM fun j => askModel (.nonce N.batches.length (v.X j))
  let shown ← plan.attempts.val.zipIdx.mapM fun (a, t) => askModel (.prepare N.batches.length
    ((nonces.map (·.1)).idxOf (fresh ++ plan.old.val.map oldName)[a.val]!) (v.P t) (v.eta t) (v.once t) (v.dealt t))
  pure ((tags, gs, shown), ⟨N.batches ++ [sid], nonces, N.attempts ++ (List.range plan.attempts.val.length).map (sid, ·),
    N.plans ++ [(roles, plan)]⟩)
/-- The key of a batch's link. -/
def linkKey (c : Corruption) (roles : Roles) (v : Named) (uniform : Fin 32 → Fin 256) : Bytes :=
  .ofFn (if c.At roles 1 ∨ c.At roles 2 then v.link else uniform)

/-- The role, under these roles, of the party that lacks the pair key k, if k is a pair key. -/
def roleAt (pair : Party → Bytes) (roles : Roles) (k : Bytes) : Option Role := (List.finRange 3).find? fun r => pair (roles r) = k
/-- The signer that lacks the pair key k. -/
def signerAt (pair : Party → Bytes) (roles : Roles) (k : Bytes) : Option Signer :=
  (List.finRange 2).find? fun i => pair (roles (roleOf i)) = k
/-- The values that the parties expand, read from the model's records by name. The pair key that a party lacks gives the piece
that it lacks. The one that a signer lacks also gives the other signer's η and the keys that check its own values, and the one
that the dealer lacks gives the key of the link. All other inputs give zero. -/
def oracles (mac : Mac) (pair : Party → Bytes) (N : Names) (link : Bytes → Bytes) (st : Protocol.State etaMac) : Oracles :=
  let batch {α : Type} [Zero α] (k s : Bytes) (f : BatchRec → Signer → α) : α :=
    ((st.batches[N.batch s]?).bind fun B => (signerAt pair B.roles k).map (f B)).getD 0
  let once {α : Type} [Zero α] (k s : Bytes) (n : ℕ) (f : Protocol.AttemptRec etaMac → Signer → α) : α :=
    ((st.attempts[N.attempt (s, n)]?).bind fun r => (signerAt pair r.batch.roles k).map (f r)).getD 0
  { mac := mac
    nonce := fun k s n => ((st.nonces[N.nonce (s, n)]?).bind fun r => (roleAt pair r.roles k).map (r.X <| lackedBy ·)).getD 0
    attempt := fun k s n =>
      ((st.attempts[N.attempt (s, n)]?).bind fun r => (roleAt pair r.batch.roles k).map (r.P <| lackedBy ·)).getD 0
    eta := fun k s n => once k s n fun r i => r.eta i.rev
    etaKey := fun k s n => once k s n fun r i => (r.key i).2.2
    masks := fun k s n => once k s n fun r i => ((r.key i).1, (r.key i).2.1)
    chi := fun k s => batch k s fun B i => (B.key i).1
    keyMasks := fun k s => batch k s fun B i => (B.key i).2
    link := fun k s => if ∃ B ∈ st.batches[N.batch s]?, k = pair (B.roles 0) then fix 32 (link s) else 0 }
/-- Three distinct pair keys of 32 bytes. -/
def PairKeys (pair : Party → Bytes) : Prop := Injective pair ∧ ∀ J, (pair J).length = 32
/-- Outside calls for each choice of these values. -/
structure Outside where (X : Oracles → nunatak.Ext) (runs : ∀ O, @Runs (X O) O)
/-- A vector of the crate from a list. It fails unless the length fits. -/
def vecOf {α : Type} (l : List α) : Result (alloc.vec.Vec α) :=
  if h : l.length ≤ Usize.max then ok (.from l h) else fail .panic
/-- The batch of this name, as the engine hands it to signer i. -/
def prepared (st : Protocol.State etaMac) (N : Names) (sid : Std.Array U8 64#usize) (plan : nunatak.engine.Plan) (i : Signer) :
    Result nunatak.engine.Prepared :=
  match st.batches[N.batch (bytes sid.val)]? with
  | none => fail .panic
  | some B =>
    let ns := (List.range plan.fresh.val).filterMap fun j => st.nonces[N.nonce (bytes sid.val, j)]?
    let rs := (List.range plan.attempts.val.length).filterMap fun t => st.attempts[N.attempt (bytes sid.val, t)]?
    do let g ← ns.mapM (fun n => words .U8 (.ofFn fun j => (n.g j).val)) >>= vecOf
       let w ← rs.mapM (fun r => words .U8 (.ofFn fun k => (r.maskedW1 k).val)) >>= vecOf
       let tags ← vec (dealtTags i B rs)
       ok ⟨sid, plan, g, w, tags⟩
/-- One part of the three pieces of the key, as party p holds them: empty for the piece that it lacks. -/
def partsOf (K : Keys) (p : Party) (f : ModPair → List ℕ) : Result (Std.Array (alloc.vec.Vec U32) 3#usize) := do
  let a ← words .U32 (if p = 0 then [] else f (K.piece 0))
  let b ← words .U32 (if p = 1 then [] else f (K.piece 1))
  let c ← words .U32 (if p = 2 then [] else f (K.piece 2))
  ok (.make 3#usize [a, b, c])
/-- Party p of the crate, from the key, its two pieces and its two pair keys, with zeros for the pair key that it lacks. It comes from
the private call new, so its salts and seal are zero, where from_share takes them from a share. -/
def party [nunatak.Ext] (K : Keys) (p : Party) : Result (Option nunatak.party.Party) := do
  let s1 ← partsOf K p fun v => .ofFn fun j => (v.1 j).val
  let s2 ← partsOf K p fun v => .ofFn fun k => (v.2 k).val
  let pk ← vec (PK.of K.a (image K.a.2 K.s)).encode
  let t0 ← words .U32 (.ofFn fun k => (modq (low (image K.a.2 K.s)) k).val)
  nunatak.party.Party.new ⟨BitVec.ofNat _ p⟩
    (.make 3#usize (.ofFn fun J : Party => arr 32#usize (fix _ (if J = p then [] else K.pair J)))) s1 s2 pk t0

/-! ## The game -/

/-- The calls of signing. -/
inductive Step
  | sign (p : Party) (roles : nunatak.Roles) (ctx msg : Slice U8) (width : Usize)
  | signing (p : Party) (reply : Slice U8)
  | approve (p : Party) (roles : nunatak.Roles) (ctx msg : Slice U8)
  /-- A message for p under its approval k. -/
  | cosign (p : Party) (k : ℕ) (incoming : Slice U8)
  | abandon (p : Party)
  | discard (p : Party) (roles : nunatak.Roles)
inductive Move
  /-- The records of a batch are drawn. -/
  | batch (roles : Roles) (sid : Bytes) (plan : nunatak.engine.Plan) (v : Named)
  /-- Signer i finishes the batch, once. If it refuses the batch, it drops the old nonces of the plan. -/
  | keep (sid : Std.Array U8 64#usize) (i : Signer)
  /-- A batch fails at p. -/
  | drop (p : Party) (plan : nunatak.engine.Plan)
  /-- The batch in work at p, which the engine would hold, is set or cleared. -/
  | work (p : Party) (y : Option nunatak.party.Preparing)
  | step (m : Step)
/-- A reply or an abort, or none if the move is not played. -/
abbrev Said (α : Type) := Option (Except Abort α)
abbrev Step.Reply : Step → Type
  | .sign .. | .cosign .. => Said Bytes
  | .signing .. => Said (Bool × Bytes)
  | _ => Said Unit
abbrev Move.Reply : Move → Type
  | .batch .. => Option Shown
  | .step m => m.Reply
  | _ => Said Unit
/-- The parties and their approvals, the message of each party's last call of sign that began a session, the model's records with their names and
the keys of the links, the attempts that each party took with their messages, those on which it spent a nonce, the batches
that it finished, and whether a call did not return. -/
structure State where
  (party : Party → Option nunatak.party.Party) (approvals : Party → List nunatak.party.Approval) (signs : Party → Bytes)
  (records : Protocol.State etaMac) (names : Names) (link : Bytes → Bytes) (took : List (Name × Party × Bytes))
  (spent : List (Name × Party)) (kept : List (Bytes × Party)) (broke : Bool)
/-- The value of a call, if it returns. -/
def value {α : Type} (r : Result α) : Option α := if h : ∃ a, r = ok a then some h.choose else none
def said {α β : Type} (f : α → β) : core.result.Result α Abort → Except Abort β
  | .Ok a => .ok (f a)
  | .Err e => .error e
/-- The name of the party's attempt t. -/
def nameOf (x : nunatak.party.Party) (t : ℕ) : Option Name :=
  (x.attempts.val[t]?).bind fun a => (x.batches.val[a.batch.val]?).map fun b => (bytes b.sid.val, a.number.val)
def InFlight (x : nunatak.party.Party) (t : ℕ) : Prop := ∃ y ∈ x.signing, ∃ u ∈ y.steps.val,
  match u with | .Started k _ | .Opened k _ | .Answered k _ => k.val = t | .Done => False
/-- The names of the party's attempts that P marks. -/
def named (x : nunatak.party.Party) (P : ℕ → Prop) : List Name :=
  ((List.range x.attempts.val.length).filter fun t => P t).filterMap (nameOf x)
/-- After a call from x to x', the party holds the nonce of attempt t spent, or no longer holds it. -/
def Spent (x x' : nunatak.party.Party) (t : ℕ) : Prop := ∃ a ∈ x.attempts.val[t]?, ∃ n ∈ x.nonces.val[a.nonce.val]?,
  ∀ n' ∈ x'.nonces.val, n'.name = n.name → n'.spent = true
/-- The attempts in flight after a call of E₁ that succeeded. -/
def flying (done : Bool) (_ x : nunatak.party.Party) : List Name := if done then named x (InFlight x) else []
def Used (x : nunatak.party.Party) (t : ℕ) : Prop := ∃ a ∈ x.attempts.val[t]?, a.used = true
/-- The attempts that E₂ marks used on a message of E₁, read before it forgets. -/
def answered [nunatak.Ext] (x : nunatak.party.Party) (y : nunatak.party.Approval) (incoming : Slice U8) : List Name :=
  (value (nunatak.party.Party.cosign_frame x y incoming)).elim [] fun r => named x fun t => Used r.2.1 t ∧ ¬ Used x t
/-- A call of the honest party p on the message msg, which is empty for a call that is no step of signing. The party takes on
msg the attempts that takes names, from whether the call succeeded and from the states before and after it. Those that it takes or had in flight count as
spent if msg is not empty and their nonce is spent after the call. -/
def act {α : Type} (c : Corruption) (p : Party) (msg : Bytes) (takes : Bool → nunatak.party.Party → nunatak.party.Party → List Name)
    (s : State)
    (f : nunatak.party.Party → Result (Except Abort α × nunatak.party.Party × List nunatak.party.Approval)) :
    Said α × State :=
  match s.party p with
  | none => (none, s)
  | some x => if c.active = true ∧ c.party = p then (none, s) else match value (f x) with
    | none => (none, { s with broke := true })
    | some (r, x', l) => (some r, { s with
        party := update s.party p (some x'), approvals := update s.approvals p l,
        took := (takes r.toBool x x').map (·, p, msg) ++ s.took,
        spent := (named x fun t => (InFlight x t ∨ ∃ id ∈ nameOf x t, id ∈ takes r.toBool x x') ∧ Spent x x' t ∧ msg ≠ []).map (·, p) ++
          s.spent })
/-- A call of signing, on the outside calls X. -/
def steps [nunatak.Ext] (c : Corruption) : (m : Step) → State → m.Reply × State
  | .sign p roles ctx msg width, s => if 2 ^ 29 ≤ msg.val.length then (none, s) else
      let m := formatted (bytes ctx.val) (bytes msg.val)
      let r := act c p m flying s fun x => do
        let (r, x) ← nunatak.party.Party.sign x roles ctx msg width
        ok (said (bytes ·.val) r, x, s.approvals p)
      match r.1 with
      | some (.ok _) => (r.1, { r.2 with signs := update s.signs p m })
      | _ => r
  | .signing p reply, s => if 2 ^ 40 ≤ reply.val.length then (none, s) else
      act c p (s.signs p) flying s fun x => do
        let (r, x) ← nunatak.party.Party.impl.signing x reply
        ok (said (fun | .Send m => (false, bytes m.val) | .Signature σ => (true, bytes σ.val)) r, x, s.approvals p)
  | .approve p roles ctx msg, s => if 2 ^ 29 ≤ msg.val.length then (none, s) else act c p [] (fun _ _ _ => []) s fun x => do
      let r ← nunatak.party.Party.approve x roles ctx msg
      ok (said (fun _ => ()) r, x, s.approvals p ++ match r with | .Ok y => [y] | .Err _ => [])
  | .cosign p k incoming, s => match (s.approvals p)[k]? with
    | none => (none, s)
    | some y => if 2 ^ 40 ≤ incoming.val.length then (none, s) else
      act c p (bytes y.formatted.val) (fun _ x _ => answered x y incoming) s fun x => do
        let (r, x, y) ← nunatak.party.Party.cosign x y incoming
        ok (said (bytes ·.val) r, x, (s.approvals p).set k y)
  | .abandon p, s => act c p [] (fun _ _ _ => []) s fun x => do
      let x ← nunatak.party.Party.abandon x
      ok (.ok (), x, s.approvals p)
  | .discard p roles, s => act c p [] (fun _ _ _ => []) s fun x => do
      let x ← nunatak.party.Party.discard x roles
      ok (.ok (), x, s.approvals p)
variable (C : Outside) (mac : Mac) (c : Corruption) (K : Keys)
def host : (m : Move) → State → world.Prog (m.Reply × State)
  | .batch roles sid plan v, s => if Runnable s.names roles sid plan then do
      let key ← sample (unif (Fin 32 → Fin 256))
      let ((shown, names), records) ← (prepare s.names roles sid plan v).serve
        (@Protocol.parties _ EarlyRule.specified world c K.a K.s K.piece) s.records
      pure (some shown, { s with records, names, link := update s.link sid (linkKey c roles v key) })
    else pure (none, s)
  | .keep sid i, s => pure (match s.names.plans[s.names.batch (bytes sid.val)]? with
      | none => (none, s)
      | some (roles, plan) => if (bytes sid.val, roles (roleOf i)) ∈ s.kept then (none, s) else
        act c (roles (roleOf i)) [] (fun _ _ _ => []) { s with kept := (bytes sid.val, roles (roleOf i)) :: s.kept } fun x => do
        let y ← prepared s.records s.names sid plan i
        let (r, x) ← nunatak.party.Party.keep { x with preparing := none } y
        let x ← (match r with | .Ok _ => ok x | .Err _ => nunatak.party.Party.drop_plan x plan)
        let x ← nunatak.party.Party.forget x
        ok (said id r, x, s.approvals (roles (roleOf i))))
  | .drop p plan, s => pure (act c p [] (fun _ _ _ => []) s fun x => do
      let x ← nunatak.party.Party.drop_plan { x with preparing := none } plan
      let x ← nunatak.party.Party.forget x
      ok (.ok (), x, s.approvals p))
  | .work p y, s => pure (act c p [] (fun _ _ _ => []) s fun x => ok (.ok (), { x with preparing := y }, s.approvals p))
  | .step m, s => pure (@steps (C.X (oracles mac K.pair s.names s.link s.records)) c m s)

/-- The forgery: a formatted message, which may be any bytes, and a signature. -/
structure Output where (msg sig : Slice U8)
/-- The signature of the games that bytes stand for. -/
def sigOf (σ : Bytes) : Sig := let d := Fips204.sigDecode Fips204.ml65 σ; Fips204.toSig d.1 d.2.1 (d.2.2.getD default)
/-- Every honest signer of attempt j took it on m: E₁ started it, and E₂ took its start under an approval of m. -/
def Took (s : State) (m : Bytes) (j : ℕ) (roles : Roles) : Prop :=
  ∀ i, ¬ c.At roles (roleOf i) → (s.names.attempts[j]!, roles (roleOf i), m) ∈ s.took
/-- In the ordinary game, m is signed once every honest signer of some attempt took it. In the strong game, the pair counts as
given if moreover the true values of that attempt pass the test and give σ, and an honest E₂ spent its nonce on it, or E₁ if P*
is E₂. A signer also spends the nonce of an attempt that it drops or skips, and one call can close an attempt and spend its nonce on another, so this holds of
some attempts that never opened. -/
def Given (strong : Bool) (s : State) (m : Bytes) (σ : Sig) : Prop := ∃ j, ∃ r ∈ s.records.find j, Took c s m j r.2.roles ∧
  (strong = true → (¬ c.At r.2.roles 2 ∧ (s.names.attempts[j]!, r.2.roles 2) ∈ s.spent ∨
      c.role r.2.roles = 2 ∧ (s.names.attempts[j]!, r.2.roles 1) ∈ s.spent) ∧
    logEntry world c K.a K.s r.2 r.1 m = .ret [(m, some σ)])
/-- A call did not return, or the verifier accepts a pair that was not given. -/
def wins (strong : Bool) (o : Output) (s : State) : Prop := s.broke = true ∨
  ∀ pk : Slice U8, bytes pk.val = (PK.of K.a (image K.a.2 K.s)).encode →
    mldsa.verify.verify_internal .MlDsa65 pk o.msg o.sig ≠ ok false ∧
    ¬ Given c K strong s (bytes o.msg.val) (sigOf (bytes o.sig.val))
/-- An adversary in two stages, as in the model, with an output of type β. -/
structure Adversary (β : Type) where
  (σ : Type) (first : Key → world.Prog ((Party → ModPair) × σ)) (rest : σ → Prog Move Move.Reply β)
/-- The key of a run: the piece that P* lacks is the key less the two that the adversary names. -/
def keysOf (pair : Party → Bytes) (a : Rho × Mat) (s : Pair) (named : Party → ModPair) : Keys :=
  ⟨a, s, update named c.party ((modq s.1, modq s.2) - ∑ p ∈ univ.erase c.party, named p), pair⟩
/-- A run on the code, with its key, the adversary's output and the last state. -/
def run {β : Type} (pair : Party → Bytes) (A : Adversary β) : world.Prog (Keys × β × State) := do
  let a ← world.matrix; let s ← sample Stock.key
  let (named, x) ← A.first (a, image a.2 s)
  let K := keysOf c pair a s named
  let made (p : Party) := value (@party (C.X (oracles mac pair ⟨[], [], [], []⟩ (fun _ => []) ⟨[], [], [], []⟩)) K p)
  let start : State :=
    ⟨fun p => (made p).join, fun _ => [], fun _ => [], ⟨[], [], [], []⟩, ⟨[], [], [], []⟩, fun _ => [], [], [], [],
      decide (∃ p, made p = none)⟩
  pure (K, ← (A.rest x).serve (host C mac c K) start)
def game (pair : Party → Bytes) (strong : Bool) (A : Adversary Output) : world.Prog Prop := do
  let r ← run C mac c pair A
  pure (wins c r.1 strong r.2.1 r.2.2)

/-! ## The reduction to the model's game -/

/-- A program of Statement.Wire as a move of the honest party p. No party exists if ExpandA passes its bound on ρ. -/
def play {Q : Type} {R : Q → Type} {α : Type} (rho : Rho) (p : Party) (N : Notes) (prog : RunOn Q R α) :
    Prog Q R (Said α × Notes) :=
  if (Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used (.ofFn rho)).isSome ∧ ¬ (c.active = true ∧ c.party = p) then
    (fun r => (some r.1, r.2)) <$> prog.run.run N
  else pure (none, N)
def relayStep {Q : Type} {R : Q → Type} [Base Q R] (rho : Rho) : (m : Step) → Notes → Prog Q R (m.Reply × Notes)
  | .sign p roles ctx msg width, N => if 2 ^ 29 ≤ msg.val.length then pure (none, N) else
      play c rho p N (sign mac p roles (bytes ctx.val) (bytes msg.val) width.val)
  | .signing p reply, N => if 2 ^ 40 ≤ reply.val.length then pure (none, N) else
      play c rho p N (signing mac c p (bytes reply.val))
  | .approve p roles ctx msg, N => if 2 ^ 29 ≤ msg.val.length then pure (none, N) else play c rho p N do
      if ¬ Valid roles ∨ roles.second.val ≠ p ∨ 255 < ctx.val.length then throw .Malformed
      let l := N.approvals p ++ [((formatted (bytes ctx.val) (bytes msg.val), roles), false)]
      modify fun N => { N with approvals := update N.approvals p l }
  | .cosign p k incoming, N => match (N.approvals p)[k]? with
    | none => pure (none, N)
    | some y => if 2 ^ 40 ≤ incoming.val.length then pure (none, N) else
      play c rho p N (cosign mac c p k true y.1.1 y.1.2 (bytes incoming.val))
  | .abandon p, N => play c rho p N (abandon p)
  | .discard p roles, N => play c rho p N (discard p roles)
def relay (rho : Rho) : (m : Move) → Notes → Below (m.Reply × Notes)
  | .batch roles sid plan v, N => if Runnable N.names roles sid plan then do
      let key ← sample (unif (Fin 32 → Fin 256))
      let (shown, names) ← prepare N.names roles sid plan v
      pure (some shown, { N with names, link := update N.link sid (linkKey c roles v key) })
    else pure (none, N)
  | .keep sid i, N => match N.names.plans[N.names.batch (bytes sid.val)]? with
    | none => pure (none, N)
    | some (roles, plan) => if (bytes sid.val, roles (roleOf i)) ∈ N.kept then pure (none, N) else
      play c rho (roles (roleOf i)) { N with kept := (bytes sid.val, roles (roleOf i)) :: N.kept } <|
      thenForget (roles (roleOf i)) do
        change (roles (roleOf i)) ({ · with working := none })
        match keep (bytes sid.val) plan (← me (roles (roleOf i))) with
        | .ok n => change (roles (roleOf i)) fun _ => n
        | .error e => change (roles (roleOf i)) (dropPlan plan); throw e
  | .drop p plan, N => play c rho p N (change p fun n => (dropPlan plan { n with working := none }).forget)
  | .work p y, N => play c rho p N (change p ({ · with working := y.map workOf }))
  | .step m, N => relayStep mac c rho m N
def noNotes : Notes := ⟨fun _ => ⟨[], [], [], none, 0, none⟩, fun _ => [], ⟨[], [], [], []⟩, fun _ => [], [], false, []⟩
/-- The forger of the model's game. It runs the adversary once, through relay. -/
def toModel (A : Adversary Output) : Protocol.Forger world etaMac where
  σ := A.σ × Rho
  first k := (fun r => (r.1, r.2, k.1.1)) <$> A.first k
  rest x := (fun r => (bytes r.1.msg.val, sigOf (bytes r.1.sig.val))) <$>
    (A.rest x.1).serve (relay mac c x.2) noNotes
/-- The same run against the model's parties, with the adversary's output and the notes. -/
def modelRun {β : Type} (A : Adversary β) : world.Prog (β × Notes) := do
  let a ← world.matrix; let s ← sample Stock.key
  let (named, x) ← A.first (a, image a.2 s)
  Prod.fst <$> ((A.rest x).serve (relay mac c a.1) noNotes).serve
    (@Protocol.parties _ EarlyRule.specified world c a s (keysOf c (fun _ => []) a s named).piece) ⟨[], [], [], []⟩
/-- The chance that a MAC passes between two honest signers on bytes for which neither made one. The keys of these links are uniform, and
the run reads them only to make and test MACs. -/
def forgery {β : Type} (A : Adversary β) : ℝ := world.Pr ((·.2.forged = true) <$> modelRun mac c A)

/-! ## The claims -/

/-- **No call fails to return, and the adversary sees what the model's run shows**, apart from a forged MAC. -/
def Simulates : Prop := Words64 → ∀ (C : Outside) (mac : Mac) (c : Corruption) (pair : Party → Bytes) (β : Type)
  (A : Adversary β), PairKeys pair → world.Pr ((·.2.2.broke = true) <$> run C mac c pair A) = 0 ∧ ∀ E : β → Prop,
    world.Pr ((E ·.2.1) <$> run C mac c pair A) ≤ world.Pr ((E ·.1) <$> modelRun mac c A) + forgery mac c A
/-- **A win on the code is a win in the model**, in the ordinary and in the strong game. -/
def Carried : Prop := Words64 → ∀ (C : Outside) (mac : Mac) (c : Corruption) (pair : Party → Bytes) (strong : Bool)
  (A : Adversary Output), PairKeys pair → world.Pr (game C mac c pair strong A) ≤
    world.Pr (@Protocol.game EarlyRule.specified world etaMac strong c (toModel mac c A)) + forgery mac c A
def Move.isBatch : Move → Bool | .batch .. => true | _ => false
/-- An adversary that runs B batches makes at most 128 B signing requests: each of at most 64 attempts, at two signers. -/
def Counted : Prop := ∀ (mac : Mac) (c : Corruption) (A : Adversary Output) (B : ℕ),
  (∀ x, (A.rest x).Calls Move.isBatch B) → (toModel mac c A).Requests (128 * B)
/-- **The code is unforgeable**, with the terms of Protocol.Unforgeable for the forger toModel A, and the chance of a false
value under a tag at 1/q^9 + 24/2^256 a request. -/
def Secure : Prop := Words64 → ∀ (C : Outside) (mac : Mac) (c : Corruption) (pair : Party → Bytes) (N L : ℕ)
  (A : Adversary Output), PairKeys pair → (toModel mac c A).Requests N → 6 ≤ L →
  let B := @toOnline _ EarlyRule.specified world c (toModel mac c A)
  let rare := N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine
    (Fips204.toMat (Mldsa.matrixOf Fips204.ml65 Fips204.real Mldsa.used (.ofFn (rho : Rho)))))) + N / 2 ^ 299 +
    N * (1 / q ^ 9 + 24 / 2 ^ 256) + forgery mac c A
  world.Pr (game C mac c pair false A) ≤ world.euf65 true L (toStock world L B) +
    ∑ τ ∈ range N, (world.mlwe maskKey (detachTest world false B τ) - world.mlwe maskKey (detachTest world true B τ) +
      world.mlwe maskKey (maskTest world L N B τ)) + rare ∧
  world.Pr (game C mac c pair true A) ≤ world.suf65 true L (toStock world L B) +
    ∑ τ ∈ range N, (world.mlwe maskKey (strongDetachTest world false B τ) - world.mlwe maskKey (strongDetachTest world true B τ) +
      world.mlwe maskKey (nearTest world N B τ) + world.mlwe maskKey (strongMaskTest world L N B τ)) +
    N * Nunatak.count + N * L / 2 ^ 25600 + rare

end Refine.Nunatak.Code
