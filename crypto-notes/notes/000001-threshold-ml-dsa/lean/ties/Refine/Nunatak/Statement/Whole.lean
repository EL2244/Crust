import Refine.Nunatak.Statement.Batch
import Refine.Nunatak.Statement.Signer
import Refine.Nunatak.Statement.Total
import Nunatak.Engine.Statement.Labels
/-!
# The game on the code with real batches

The honest parties are values of the crate's Party, and the adversary makes the six calls of a batch and the six
of signing on any bytes. It wins as in Statement.Game. toWire runs it once as a forger of
Nunatak.Engine.Wire's game, through the programs of Statement.Batch and Statement.Wire, so the bounds of the model with
its engine hold for the code, apart from the chance that a MAC of signing passes between two honest signers on bytes for which
neither made one.

**The outside calls.** The streams under pair keys are any sponge streams that meet Defined, the expansions are any functions,
and the model's PRF Fw is read from them. Some fields of one record read the same stream, so Fw is never uniform as a record,
and its term has content through the solver alone; CostKmac takes it to KMAC. The hashes that the model takes as random
oracles (the name of a request, H', the weights, the digests, the names of pads and the MACs of a batch) are answered from
uniform tables, at the values that the bytes name under the plan of the call. The MAC of signing is any function. A signer's
seed is uniform, and hash::hedge under the right pair key returns it. So in a batch the hedge and the oracles are stand-ins:
the crate's own hedge hashes its seed and does not meet this law, and no term pays for that step.

**Limits.** At most one party is corrupt, from the start, and the adversary's calls of the oracles are classical. Fewer than
2^20 calls of the parties run in all, messages have under 2^30 bytes (messages to sign under 2^29), and words have 64 bits.
The adversary's first stage calls no table. Equal bytes under two plans hash apart, and unequal bytes that name one value hash
alike. The adversary does not see the kind of an abort of dealt or exchange (Statement.Total binds the kinds that the marks
decide, and Statement.Signer the others). The count of 64 signing requests for each call of begin or join counts refused calls
too. Key generation is ideal here, as in the model (Statement.Keygen ties it apart). The chance of a forged MAC of signing is
read through the run that defines it. Statement.WholeLink bounds it only with a term that no assumption bounds, and its claims
ReducedPrf and SecurePrf do without it. That Fw is read from KMAC is shown of the crate only where KMAC's streams hold enough
values to keep (AmpleEngine), which is not proved. Not covered: copies or rollbacks of a party's state,
a party made again from its share with no names seen, the clock of the hedge, which is fixed here, and timing.
-/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function Finset MeasureTheory
open _root_.Nunatak.Engine (Call Plan Request Sid B32 PairKey hiddenKey)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code (Step Said Output value said act steps relayStep sigOf wins keysOf)
open nunatak (Abort)
open scoped BigOperators

abbrev Hash := Nunatak.Engine.Wire.Hash
abbrev Prf := PairKey → Sid → Nunatak.Engine.Wire.Record gfField etaMac Refine.Nunatak.Engine.Exchange.padLen
/-- The tables of the engine's oracles and of the link's. -/
abbrev Tables := ((z : Call gfField etaMac) → z.Reply) × ((y : Hash) → y.Reply)
/-- **The outside calls.** Signing runs on sign. A call of a batch runs on batch, for the key's hash, the tables, the plan of
the call and the pair key that hash::hedge should take. -/
structure Outside where
  (O : Oracles) (Fw : Prf) (pad : Bytes → Bytes → Signer → ℕ → ℕ → Fin 256) (mac : Bytes → Tables → Plan → Mac)
  (sign : nunatak.Ext) (batch : Bytes → Tables → Plan → Bytes → nunatak.Ext)
  signs : @Runs sign O
  expands : ∀ tr T p n, @Runs (batch tr T p n) { O with mac := mac tr T p }
  returns : @Defined sign ∧ ∀ tr T p n, @Defined (batch tr T p n) ∧ SameSeeds sign (batch tr T p n)
  fresh : ∀ tr T p n seed clock key, @nunatak.hash.hedge (batch tr T p n) seed clock key ⦃ r =>
    bytes r.val = if bytes key.val = n then bytes seed.val else .replicate 32 0 ⦄
  serves : ∀ tr T n (I : In) (own common : PairKey), I.rq.plan.Ok → I.seedD = (fun s => (Fw own s).1) → I.seedC = (fun s => (Fw common s).1) →
    let S : Setup := ⟨tr, b32Bytes own, b32Bytes common, mac tr T I.rq.plan, fun s x => b64Bytes (T.2 (.name (toB64 s) x)),
      pad (b32Bytes common), T.1⟩
    @Serves (batch tr T I.rq.plan n) S I ∧ Links S I T.2 fun s => (Fw common s).2
  deals : ∀ tr T n (rq : Request) (k : PairKey), rq.plan.Ok → let s := T.1 (.sid rq)
    @Digests (batch tr T rq.plan n) rq.plan s T.1 ∧ @SealsOne (batch tr T rq.plan n) rq.plan (Fw k s).1.linkMac T.1 ∧
      @SealsTwo (batch tr T rq.plan n) rq.plan (Fw k s).1.linkMac T.1

/-! ## The game -/

inductive Move
  | begin (p : Party) (plan : nunatak.engine.Plan)
  | ask (p : Party) (x : Slice U8)
  | deal (p : Party) (roles : nunatak.Roles) (x : Slice U8)
  | dealt (p : Party) (x : Slice U8)
  | join (p : Party) (roles : nunatak.Roles) (x : Slice U8)
  | exchange (p : Party) (x : Slice U8)
  | step (m : Step)
  /-- A call of an oracle of the engine or of the link. -/
  | oracle (z : Call gfField etaMac)
  | hash (y : Hash)
abbrev Move.Reply : Move → Type
  | .begin .. | .ask .. | .deal .. | .join .. => Said Bytes
  | .dealt .. => Option (Option Bytes)
  | .exchange .. => Option (Option (Option Bytes))
  | .step m => m.Reply
  | .oracle z => z.Reply
  | .hash y => y.Reply
/-- A call of signing on a message of 2^30 bytes or more, or of sign on such a context, is not played. -/
def long : (m : Step) → Option m.Reply
  | .signing _ x => if 2 ^ 30 ≤ x.val.length then some none else none
  | .cosign _ _ x => if 2 ^ 30 ≤ x.val.length then some none else none
  | .sign _ _ ctx .. => if 2 ^ 30 ≤ ctx.val.length then some none else none
  | _ => none
/-- The hash of the public key. -/
def trOf (a : Rho × Mat) (t : Vec 6 Fq) : Bytes := Fips204.real.h (PK.of a t).encode 64
def noPlan : Plan := ⟨1, 0, [], []⟩
def seedOf (n : B32) : Std.Array U8 32#usize := (the fun a => bytes a.val = b32Bytes n).getD default
/-- The plan of the batch in work. -/
def inWork (s : Code.State) (p : Party) : Plan := (((s.party p).bind (·.preparing)).bind fun
  | .Begun r _ | .Asked r _ | .Joined r .. | .Running r _ => the (IsPlan r)).getD noPlan
/-- The signer finishes its exchange on x. -/
def Finishes [nunatak.Ext] (s : Code.State) (p : Party) (x : Slice U8) (plan : nunatak.engine.Plan) (sid : Bytes) : Prop :=
  ∃ y ∈ s.party p, ∃ e e' out, y.preparing = some (.Running plan e) ∧ bytes e.sid.val = sid ∧
    nunatak.engine.Signer.exchange e x = ok (.Ok out, e') ∧ nunatak.engine.Signer.finished e' = ok true
/-- The attempts of a batch count once a signer finishes it, with the pieces that the pair keys give. -/
def counted (O : Oracles) (K : Keys) (s : Code.State) (roles : Roles) (plan : nunatak.engine.Plan) (sid : Bytes) : Code.State :=
  let names := joinNames s.names roles sid plan
  let pair (J : Piece) := K.pair (roles (lacking J))
  let ids := (List.range plan.fresh.val).map (sid, ·) ++ plan.old.val.map oldName
  let B : BatchRec := ⟨roles, 0, 0⟩
  if sid ∈ s.names.batches then s else { s with
    names, link := update s.link sid (.ofFn (O.link (pair 2) sid))
    records := ⟨s.records.batches ++ [B],
      s.records.nonces ++ (List.range plan.fresh.val).map fun j =>
        ⟨roles, fun J => O.nonce (pair J) sid j, 0, fun _ => none, fun _ => false⟩,
      s.records.attempts ++ plan.attempts.val.zipIdx.map fun a => ⟨B, names.nonce ids[a.1.val]!,
        fun J => O.attempt (pair J) sid a.2, 0, 0, 0, 0, fun _ => none, fun _ => none, none, none, none, none, none, false⟩, []⟩ }
variable (C : Outside) (T : Tables) (c : Corruption) (K : Keys)
/-- A call of a batch at the honest party p, on a message under 2^30 bytes, or for begin on a plan with under 2^30 old nonces. -/
def calls {α β : Type} (p : Party) (len : ℕ) (s : Code.State) (f : α → β)
    (g : nunatak.party.Party → Result (core.result.Result α Abort × nunatak.party.Party)) : Said β × Code.State :=
  if 2 ^ 30 ≤ len then (none, s) else act c p [] (fun _ _ _ => []) s fun x => do
    let (r, x) ← g x
    ok (said f r, x, s.approvals p)
/-- A reply without the kind of its abort. -/
def hide {α σ ε : Type} (r : Option (Except ε α) × σ) : Option (Option α) × σ := (r.1.map (·.toOption), r.2)
def host : (m : Move) → Code.State → world.Prog (m.Reply × Code.State) :=
  let X := C.batch (trOf K.a (image K.a.2 K.s)) T
  fun
  | .begin p plan, s => do
      let n ← sample (unif B32)
      let m := (the (IsPlan plan)).getD noPlan
      pure (calls c p plan.old.val.length s (bytes ·.val) fun x =>
        @nunatak.party.Party.begin (X m (K.pair (m.roles (lacking 0)))) x plan (seedOf n) default)
  | .ask p y, s => pure (calls c p y.val.length s (bytes ·.val) fun x => @nunatak.party.Party.ask (X (inWork s p) []) x y)
  | .deal p roles y, s =>
      let plan := (readRequest (trOf K.a (image K.a.2 K.s)) ((bytes y.val).take (y.val.length - 64))).elim noPlan (·.plan)
      pure (calls c p y.val.length s (bytes ·.val) fun x => do
        let r ← @nunatak.party.Party.deal (X plan []) x roles y
        ok (r, x))
  | .dealt p y, s => pure (hide (calls c p y.val.length s (bytes ·.val) fun x => @nunatak.party.Party.dealt (X (inWork s p) []) x y))
  | .join p roles y, s => do
      let n ← sample (unif B32)
      let plan := (readBegin (bytes y.val)).elim noPlan (·.2.1)
      pure (calls c p y.val.length s (bytes ·.val) fun x =>
        @nunatak.party.Party.join (X plan (K.pair (plan.roles (lacking 1)))) x roles y (seedOf n) default)
  | .exchange p y, s =>
      let r := calls c p y.val.length s (·.map (bytes ·.val)) fun x => @nunatak.party.Party.exchange (X (inWork s p) []) x y
      pure (hide (r.1, match r.1, the fun z : nunatak.engine.Plan × Bytes => @Finishes (X (inWork s p) []) s p y z.1 z.2 with
        | some _, some z => { counted C.O K r.2 (inWork s p).roles z.1 z.2 with kept := (z.2, p) :: r.2.kept }
        | _, _ => r.2))
  | .step m, s => pure ((long m).elim (@steps C.sign c m s) (·, s))
  | .oracle z, s => pure (T.1 z, s)
  | .hash y, s => pure (T.2 y, s)
/-- An adversary in two stages. It names the pieces and the pair keys that a corrupt party holds. -/
structure Adversary (β : Type) where
  (σ : Type) (first : Key → world.Prog ((Party → ModPair) × (Party → PairKey) × σ)) (rest : σ → Prog Move Move.Reply β)
/-- A run on the code. The pair keys that the adversary lacks are uniform. -/
def run {β : Type} (A : Adversary β) : world.Prog (Keys × β × Code.State) := do
  let k ← sample (unif (Party → PairKey))
  let a ← world.matrix; let s ← sample Stock.key
  let (named, keys, x) ← A.first (a, image a.2 s)
  let K := keysOf c (fun p => b32Bytes (if hiddenKey c p then k p else keys p)) a s named
  let made (p : Party) := value (@Code.party C.sign K p)
  pure (K, ← (A.rest x).serve (host C T c K) ⟨fun p => (made p).join, fun _ => [], fun _ => [], ⟨[], [], [], []⟩,
    ⟨[], [], [], []⟩, fun _ => [], [], [], [], decide (∃ p, made p = none)⟩)
instance (z : Call gfField etaMac) : MeasurableSpace z.Reply := ⊤
instance (y : Hash) : MeasurableSpace y.Reply := ⊤
/-- Uniform tables. -/
def uniform : Measure Tables := (Measure.infinitePi fun z => (Nunatak.Engine.ν gfField etaMac z).toMeasure).prod
  (Measure.infinitePi fun y => (Nunatak.Engine.Wire.Hash.ν y).toMeasure)
/-- The chance of a win on the code: its mean from above over uniform tables. -/
def chance (strong : Bool) (A : Adversary Output) : ℝ := (⨅ (u : Tables → ENNReal) (_ : Measurable u)
  (_ : ∀ T, .ofReal (world.Pr ((fun r => wins c r.1 strong r.2.1 r.2.2) <$> run C T c A)) ≤ u T), ∫⁻ T, u T ∂uniform).toReal

/-! ## The reduction to the model's game -/

variable (mac : Mac) (k : Key)
/-- A program of Statement.Batch as a move of the honest party p. -/
def play {α : Type} (p : Party) (len : ℕ) (B : Books) (prog : Act α) : Above (Option (Except (Option Abort) α) × Books) :=
  if len < 2 ^ 30 ∧ (Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used (.ofFn k.1.1)).isSome ∧
      ¬ (c.active = true ∧ c.party = p) then (fun r => (some r.1, r.2)) <$> prog.run.run B
  else pure (none, B)
/-- A reply with the kind of its abort, which these calls always have. -/
def shown {α : Type} (r : Option (Except (Option Abort) α) × Books) : Said α × Books :=
  (r.1.map (·.mapError (·.getD .Order)), r.2)
/-- The fresh bytes of a call that the party refuses, which it does not read. -/
def spare {α : Type} (B : Books) (r : α × Books) : Above (α × Books) :=
  if r.2.runs = B.runs then (fun _ => r) <$> sample (unif B32) else pure r
/-- A program of signing asks the model's parties through the engine. -/
def signing {α : Type} (q : Below α) : Above α := q.via fun
  | .inl y => call (R := Two (Two world.R (Call.Reply gfField etaMac)) (Nunatak.Engine.Wire.Ask.Reply gfField etaMac))
      (Sum.inl (Sum.inl y))
  | .inr x => call (R := Two (Two world.R (Call.Reply gfField etaMac)) (Nunatak.Engine.Wire.Ask.Reply gfField etaMac))
      (Sum.inr (.pass (.sign x) rfl))
def relay : (m : Move) → Books → Above (m.Reply × Books)
  | .begin p plan, B => shown <$> play c k p plan.old.val.length B (begin p plan) >>= spare B
  | .ask p y, B => shown <$> play c k p y.val.length B (ask (trOf k.1 k.2) p (bytes y.val))
  | .deal p roles y, B => shown <$> play c k p y.val.length B (deal (trOf k.1 k.2) p roles (bytes y.val))
  | .dealt p y, B => hide <$> play c k p y.val.length B (dealt p (bytes y.val))
  | .join p roles y, B => shown <$> play c k p y.val.length B (join p roles (bytes y.val)) >>= spare B
  | .exchange p y, B => hide <$> play c k p y.val.length B (Batch.exchange p (bytes y.val))
  | .step m, B => (long m).elim (do
      let (r, N) ← signing (relayStep mac c k.1.1 m B.notes)
      pure (r, { B with notes := N, stage := fun p => if (N.party p).working.isSome then B.stage p else none })) fun r => pure (r, B)
  | .oracle z, B => (·, B) <$> call (R := Two (Two world.R (Call.Reply gfField etaMac))
      (Nunatak.Engine.Wire.Ask.Reply gfField etaMac)) (Sum.inl (Sum.inr z))
  | .hash y, B => (·, B) <$> call (R := Two (Two world.R (Call.Reply gfField etaMac))
      (Nunatak.Engine.Wire.Ask.Reply gfField etaMac)) (Sum.inr (.hash y))
def noBooks : Books := ⟨Code.noNotes, fun _ => none, fun _ => [], 0⟩
/-- The forger of the byte game. It runs the adversary once, through relay. -/
def toWire (A : Adversary Output) : Nunatak.Engine.Wire.Forger gfField etaMac world where
  σ := A.σ × Key
  first k := (fun r => (r.1, r.2.1, r.2.2, k)) <$> A.first k
  rest x := (fun r => (bytes r.1.msg.val, sigOf (bytes r.1.sig.val))) <$> (A.rest x.1).serve (relay c mac x.2) noBooks
variable (h : Coded)
section
variable {Q : Type} {R : Q → Type} (lift : (y : world.Q ⊕ Call gfField etaMac) → Prog Q R (Two world.R (Call.Reply gfField etaMac) y))
  (hash : (y : Hash) → Prog Q R y.Reply)
/-- The honest parties of the byte game, with the oracles reached by lift and hash. -/
abbrev parties (k keys : Party → PairKey) :=
  letI := EarlyRule.specified
  Nunatak.Engine.Wire.host (crateCode h)
    (Nunatak.Engine.Wire.hook world c C.Fw lift (fun p sd => pure (C.Fw (k p) sd).1) K.a K.s K.piece keys) hash
    (fun p s i j => pure ((C.Fw (if hiddenKey c p then k p else keys p) s).2 i j)) K.a.2 c K.piece
/-- The same run against the byte game's parties: the output, whether a MAC of signing was forged, and whether the byte game
noted a slip or a forged body, which it counts as a win. -/
def wireRun {β : Type} (A : Adversary β) : Prog Q R (β × Prop × Prop) := do
  let k ← sample (unif (Party → PairKey))
  let a ← world.matrix.via fun y => lift (.inl y); let s ← sample Stock.key
  let (named, keys, x) ← (A.first (a, image a.2 s)).via fun y => lift (.inl y)
  let r ← ((A.rest x).serve (relay c C.O.mac (a, image a.2 s)) noBooks).serve
    (parties C c (keysOf c (fun _ => []) a s named) h lift hash k keys) ((.init gfField etaMac, .init), False)
  pure (r.1.1, r.1.2.notes.forged = true, Nunatak.Engine.Bad r.2.1.1 ∨ r.2.2)
end
/-- The run with the oracles answered from the tables T. -/
def tableRun {β : Type} (A : Adversary β) : world.Prog (β × Prop × Prop) :=
  wireRun C c h (Q := world.Q) (R := world.R) (fun | .inl y => call y | .inr z => pure (T.1 z)) (fun y => pure (T.2 y)) A
/-- The chance, with random oracles, that a MAC of signing passes between two honest signers on bytes for which neither made
one, in a run with no slip and no forged body. The run reads the keys of these links only to make and test MACs. -/
def forgery {β : Type} (A : Adversary β) : ℝ :=
  world.Pr (aside (Nunatak.Engine.ν gfField etaMac) (aside Nunatak.Engine.Wire.Hash.ν ((fun r => r.2.1 ∧ ¬ r.2.2) <$>
    wireRun C c h (Q := (world.Q ⊕ Call gfField etaMac) ⊕ Hash) (R := Two (Two world.R (Call.Reply gfField etaMac))
      Nunatak.Engine.Wire.Hash.Reply) (fun y => call (Sum.inl y)) (fun y => call (Sum.inr y)) A)))

/-! ## The claims -/

def Move.calls : Move → Bool | .oracle _ | .hash _ => false | _ => true
def Move.starts : Move → Bool | .begin .. | .join .. => true | _ => false
def Move.batch : Move → Bool | .step _ | .oracle _ | .hash _ => false | _ => true
def Adversary.Short {β : Type} (A : Adversary β) : Prop := ∀ x, (A.rest x).Calls Move.calls (2 ^ 20 - 1)
/-- The adversary makes at most m calls of begin and join, d calls of a batch in all, and o calls of the oracles. -/
def Adversary.Makes {β : Type} (A : Adversary β) (m d o : ℕ) : Prop :=
  ∀ x, (A.rest x).Calls Move.starts m ∧ (A.rest x).Calls Move.batch d ∧ (A.rest x).Calls (!·.calls) o
/-- **No call fails to return, no party finishes one name twice, and the adversary sees what the byte game shows**, apart from
a forged MAC or a slip. -/
def Simulates : Prop := Words64 → ∀ (h : Coded) (C : Outside) (T : Tables) (c : Corruption) (β : Type) (A : Adversary β),
  A.Short → world.Pr ((fun r => r.2.2.broke = true ∨ ¬ r.2.2.kept.Nodup) <$> run C T c A) = 0 ∧ ∀ E : β → Prop,
    world.Pr ((E ·.2.1) <$> run C T c A) ≤
      world.Pr ((fun r => E r.1 ∨ r.2.2) <$> tableRun C T c h A) + world.Pr ((·.2.1) <$> tableRun C T c h A)
/-- **A win on the code is a win of the byte game**, in the ordinary and in the strong game. -/
def Carried : Prop := Words64 → ∀ (h : Coded) (C : Outside) (c : Corruption) (strong : Bool) (A : Adversary Output),
  A.Short → chance C c strong A ≤ world.Pr (@Nunatak.Engine.Wire.game gfField etaMac _ EarlyRule.specified world c
    (crateCode h) C.Fw strong (toWire c C.O.mac A)) + forgery C c h A
/-- The budget of the engine's slips. -/
def budget (m d o : ℕ) : Nunatak.Engine.Budget := ⟨m, m, d + o, o, 3 * d, d, d, o, o, d⟩
/-- The forger makes at most 64 m signing requests, since each batch that a signer keeps began in a call of begin or join. -/
def Counted : Prop := ∀ (c : Corruption) (mac : Mac) (A : Adversary Output) (m d o : ℕ), A.Makes m d o →
  (toWire c mac A).Requests (64 * m) ∧ (toWire c mac A).Counts (2 * d) o ∧ (toWire c mac A).Within (budget m d o)
/-- What the engine costs: the PRF, its slips, the loss of the link and a forged MAC of signing. -/
def cost (strong : Bool) (A : Adversary Output) (m d o : ℕ) : ℝ :=
  letI := EarlyRule.specified
  Common.Channels.prfMany world.env C.Fw
      (Nunatak.Engine.Wire.openProg world c (crateCode h) C.Fw strong (toWire c C.O.mac A)) +
    Nunatak.Engine.slipBound gfField (budget m d o) + Nunatak.Engine.Wire.linkLoss (2 * d) o + forgery C c h A
/-- The forger of the model with ideal preprocessing. -/
def toIdeal (A : Adversary Output) : Protocol.Forger world etaMac :=
  letI := EarlyRule.specified
  Nunatak.Engine.sim world c (Nunatak.Engine.Wire.seeds C.Fw)
    (Nunatak.Engine.Wire.toLink c (crateCode h) C.Fw (toWire c C.O.mac A))
/-- **The code with its engine is no easier to forge against than the model with ideal preprocessing**, up to that cost. -/
def Reduced : Prop := Words64 → ∀ (h : Coded) (C : Outside) (c : Corruption) (strong : Bool) (A : Adversary Output) (m d o : ℕ),
  A.Short → A.Makes m d o → chance C c strong A ≤
    world.Pr (@Protocol.game EarlyRule.specified world etaMac strong c (toIdeal C c h A)) + cost C c h strong A m d o
open _root_.Nunatak.Engine.Labels in
/-- **The same under KMAC**: if the records are those that the design reads from KMACXOF256, the PRF term is one for KMAC. -/
def ReducedKmac : Prop := Words64 → ∀ (h : Coded) (C : Outside) (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F) (c : Corruption)
  (strong : Bool) (A : Adversary Output) (m d o : ℕ), C.Fw = wireDesign e e' _ kmac → A.Short → A.Makes m d o →
  letI := EarlyRule.specified
  chance C c strong A ≤ world.Pr (Protocol.game world etaMac strong c (toIdeal C c h A)) +
    Common.Channels.prfMany world.env kmac
      ((toStreams e e' (splitProg world c (crateCode h) C.Fw strong (toWire c C.O.mac A))).via padReads) + 3 * d / 2 ^ 304 +
    Nunatak.Engine.slipBound gfField (budget m d o) + Nunatak.Engine.Wire.linkLoss (2 * d) o + forgery C c h A
/-- **The code with its engine is unforgeable**, in both games, with the terms of Statement.Game's claim for toIdeal A. -/
def Secure : Prop := Words64 → ∀ (h : Coded) (C : Outside) (c : Corruption) (A : Adversary Output) (m d o L : ℕ),
  A.Short → A.Makes m d o → 6 ≤ L →
  let B := @toOnline _ EarlyRule.specified world c (toIdeal C c h A)
  let N := 64 * m
  let rare := N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine
    (Fips204.toMat (Mldsa.matrixOf Fips204.ml65 Fips204.real Mldsa.used (.ofFn (rho : Rho)))))) + N / 2 ^ 299 +
    N * (1 / q ^ 9 + 24 / 2 ^ 256)
  chance C c false A ≤ world.euf65 true L (toStock world L B) +
    ∑ τ ∈ range N, (world.mlwe maskKey (detachTest world false B τ) - world.mlwe maskKey (detachTest world true B τ) +
      world.mlwe maskKey (maskTest world L N B τ)) + rare + cost C c h false A m d o ∧
  chance C c true A ≤ world.suf65 true L (toStock world L B) +
    ∑ τ ∈ range N, (world.mlwe maskKey (strongDetachTest world false B τ) - world.mlwe maskKey (strongDetachTest world true B τ) +
      world.mlwe maskKey (nearTest world N B τ) + world.mlwe maskKey (strongMaskTest world L N B τ)) +
    N * Nunatak.count + N * L / 2 ^ 25600 + rare + cost C c h true A m d o
open _root_.Nunatak.Engine.Labels in
/-- The cost of the engine with its PRF term read at KMAC. -/
def costUnderKmac (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F) (strong : Bool) (A : Adversary Output) (m d o : ℕ) : ℝ :=
  letI := EarlyRule.specified
  Common.Channels.prfMany world.env kmac
      ((toStreams e e' (splitProg world c (crateCode h) C.Fw strong (toWire c C.O.mac A))).via padReads) + 3 * d / 2 ^ 304 +
    Nunatak.Engine.slipBound gfField (budget m d o) + Nunatak.Engine.Wire.linkLoss (2 * d) o + forgery C c h A
open _root_.Nunatak.Engine.Labels in
/-- **The cost under KMAC**, if the records are those that the design reads from KMACXOF256. -/
def CostKmac : Prop := ∀ (h : Coded) (C : Outside) (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F) (c : Corruption)
  (strong : Bool) (A : Adversary Output) (m d o : ℕ), C.Fw = wireDesign e e' _ kmac → A.Makes m d o →
  cost C c h strong A m d o ≤ costUnderKmac C c h e e' strong A m d o
open _root_.Nunatak.Engine.Labels in
/-- **Secure under KMAC.** -/
def SecureKmac : Prop := Words64 → ∀ (h : Coded) (C : Outside) (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F) (c : Corruption)
  (A : Adversary Output) (m d o L : ℕ), C.Fw = wireDesign e e' _ kmac → A.Short → A.Makes m d o → 6 ≤ L →
  let B := @toOnline _ EarlyRule.specified world c (toIdeal C c h A)
  let N := 64 * m
  let rare := N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine
    (Fips204.toMat (Mldsa.matrixOf Fips204.ml65 Fips204.real Mldsa.used (.ofFn (rho : Rho)))))) + N / 2 ^ 299 +
    N * (1 / q ^ 9 + 24 / 2 ^ 256)
  chance C c false A ≤ world.euf65 true L (toStock world L B) +
    ∑ τ ∈ range N, (world.mlwe maskKey (detachTest world false B τ) - world.mlwe maskKey (detachTest world true B τ) +
      world.mlwe maskKey (maskTest world L N B τ)) + rare + costUnderKmac C c h e e' false A m d o ∧
  chance C c true A ≤ world.suf65 true L (toStock world L B) +
    ∑ τ ∈ range N, (world.mlwe maskKey (strongDetachTest world false B τ) - world.mlwe maskKey (strongDetachTest world true B τ) +
      world.mlwe maskKey (nearTest world N B τ) + world.mlwe maskKey (strongMaskTest world L N B τ)) +
    N * Nunatak.count + N * L / 2 ^ 25600 + rare + costUnderKmac C c h e e' true A m d o

end Refine.Nunatak.Whole
