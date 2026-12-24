import Refine.Stateless.Statement.Steps
import Refine.Stateless.Statement.Relay
import Refine.Mldsa.Statement.Samplers
/-!
# The game of sessions, played with the translated calls

The honest evaluators of this game run the crate's calls: they read their requests, start their sessions, test facts, run
steps 6 to 9 and report. As in the model, key generation, steps 1 to 5 of a session and the links are ideal: a session that
starts gives its evaluators the true g or w₁ and the dealer's tags, and a message of an honest sender is the one that its code
sends. A corrupt dealer adds errors of its choice to the tags. The values that a party expands from a seed are read from
the game's tables, uniform for the seed that J lacks and named by the adversary for the others. Cookie keys, and the pair keys
of two honest parties, are uniform, and the MAC is any function. H is SHAKE256, the matrix is that of ExpandA, and the crate
mldsa's verifier judges the forgery. A call that does not return counts as a win.

The claim: such an adversary wins at most as often as toModel A wins the model's game, apart from the chance that all facts of
a request hold, one of them under a cookie or a directed MAC on a fact that its honest giver did not report. That chance stays
a term here, read through the run that defines it, and Statement/Forger reduces it to the MAC. So the model's bounds hold for these calls in this game.

**Limits.** Words have 64 bits. Not covered: steps 1 to 5, the views, pads and MACs of links and key generation, which the
model takes as ideal too; stored keys that lack a pair key or a set of key tags, or hold a false set, as key generation with
no dealer can leave them; stored keys that change, as in a repair, what the name of a pair key binds or shows, and the hash of key tags that a named link carries; the security
of KMAC; timing. The header of Refine.Stateless.Statement lists how far the claim reaches.
-/
noncomputable section
namespace Refine.Stateless.Code
open Aeneas Aeneas.Std Result Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function Finset
open _root_.Nunatak (NoncePiece)
open Refine.Nunatak (H)
open nunatak_stateless

/-- The matrix of ExpandA, with zeros where the sampler passes its bound. -/
abbrev expand (rho : Rho) : Mat := Fips204.toMat (Mldsa.matrixOf Fips204.ml65 Fips204.real Mldsa.used (.ofFn rho))
abbrev world : World := .plain H expand
/-- ExpandA ends within its bound. -/
def Expands (rho : Rho) : Prop := (Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used (.ofFn rho)).isSome

/-! ## The tables -/

/-- The names of the seeds, the key's digest, the version of the key tags, the MAC, and the names of the pair keys. -/
structure Names where (seed : Party → Bytes) (kd : Bytes) (rules : U32) (mac : Mac) (named : ℕ → ℕ → Fin 64 → Fin 256)
/-- Four distinct seeds of 32 bytes, and a digest of 64. -/
def Names.Ok (M : Names) : Prop := Injective M.seed ∧ (∀ j, (M.seed j).length = 32) ∧ M.kd.length = 64
/-- The values that the parties expand. Seed j gives piece j of each item, and the keys under which party j proves. All other
inputs give zero. -/
def oracles (M : Names) (F : Pieces) (κ : Party → Party → TagKey) : Oracles :=
  let at' {α : Type} [Zero α] (k d : Bytes) (P : Prop) (f : Party → α) : α :=
    if d = M.kd ∧ P then (((List.finRange 4).find? (M.seed · = k)).map f).getD 0 else 0
  { mac := M.mac
    nonce := fun k d mu ν => at' k d (ν < 1024 ∧ mu.length = 64) (F (label mu) (.ofNat _ ν)).1
    attempt := fun k d mu ν a => at' k d (ν < 1024 ∧ a < 1024 ∧ mu.length = 64) ((F (label mu) (.ofNat _ ν)).2 (.ofNat _ a))
    lasting := fun k d v w => at' k d (v = M.rules.val ∧ w < 4) fun j => ((κ j (.ofNat _ w)).1, (κ j (.ofNat _ w)).2.1)
    mask := fun k d mu item r w => if h : ∃ x : Item × Poly, item = itemCode x.1 x.2 ∧ r = place x.2 then
      at' k d (w < 4 ∧ mu.length = 64) fun j => (κ j (.ofNat _ w)).2.2 (label mu) (maskAt h.choose.1 h.choose.2) h.choose.2
      else 0 }
/-- Outside calls for each choice of these values. -/
structure Outside where (X : Oracles → nunatak_stateless.Ext) (runs : ∀ O, @Runs (X O) O)
/-- Cookie keys, and a key for each pair of parties. -/
abbrev Drawn := (Party → Fin 32 → Fin 256) × (Party → Party → Fin 32 → Fin 256)
/-- The keys of cookies and MACs: J names the pair keys that it holds. -/
def seals (M : Names) (J : Party) (named : Party → Fin 32 → Fin 256) (d : Drawn) : Seals :=
  ⟨M.mac, M.kd, fun e => .ofFn (d.1 (.ofNat _ e)), fun i l => .ofFn (if i = J then named (.ofNat _ l) else
    if l = J then named (.ofNat _ i) else d.2 (.ofNat _ (min i l)) (.ofNat _ (max i l)))⟩

/-! ## The game -/

/-- What a run fixes: the keys, the secret, the pieces and the tag keys, and then the stored keys of the parties. -/
structure Dealt where (K : Keys) (s : Pair) (F : Pieces) (κ : Party → Party → TagKey)
structure Live extends Dealt where stored : Party → keys.Keys
/-- The sessions for attempts that passed, by their requests, the approved messages, and whether a call did not return. -/
structure State where (passed : List (Slice U8 × Slice U8 × Errors)) (approved : Set Bytes) (broke : Bool)
/-- A move of the code: its value, an abort, or none if it is not played. -/
abbrev Play := ExceptT (Option Abort) Result
def refused {α : Type} : core.result.Result α Abort → Play α
  | .Ok a => pure a
  | .Err e => throw (some e)
def lift {α : Type} (x : Result α) : Play α := ExceptT.lift x
/-- The message of an honest sender is not named. -/
def unnamed : Slice U8 := .from [] (by simp)
/-- If an honest sender stops, no message comes. -/
def silent {α : Type} (x : Play α) : Play α := tryCatch x fun _ => throw none
/-- A vector that holds these tags. -/
def tagsOf (l : List Tag) : Result (alloc.vec.Vec Nunatak.RustTag) :=
  if h : ∃ v : alloc.vec.Vec Nunatak.RustTag, List.Forall₂ Nunatak.IsTag v.val l then ok h.choose else fail .panic
variable (J : Party)
section Calls
variable [nunatak_stateless.Ext] (D : Live)
/-- The session and the facts of a request Start of this kind, as the crate reads them. -/
def request (attempts : Bool) (rq : Slice U8) : Play (link.Session × alloc.vec.Vec link.Given) :=
  lift (link.Request.decode rq) >>= fun
    | .Ok (.Start s l) => if (listing s).attempts = attempts then pure (s, l) else throw none
    | _ => throw none
/-- The evaluator e starts. -/
def begin (e : Party) (x : link.Session × alloc.vec.Vec link.Given) : Play party.Run :=
  lift (party.Run.start (D.stored e) x.1 x.2.deref) >>= refused >>= fun y => pure y.1
/-- The true values on the message of a session. -/
abbrev truth (s : Listing) : Values := trueValues H D.K.a.2 D.s D.K.piece D.F D.κ (muAt D.K.a D.K.t s)
/-- The tags that the dealer makes for proving piece W. -/
def made (s : Listing) (P W : Party) (i : Item) : Poly → Tag := let l := label (muAt D.K.a D.K.t s)
  itemTags (D.κ P W) l i (itemPart D.K.a.2 ((D.F l i.1).1 W) ((D.F l i.1).2 i.2 W))
/-- The reports of e on the facts that it has not yet reported. -/
def told (e : Party) (r : party.Run) : Play (List Bytes) :=
  lift (party.Run.reported r (D.stored e)) >>= fun l => l.val.mapM fun x =>
    lift (link.Fact.encode x.fact) >>= fun f => pure (reportBytes x (bytes f.val))
/-- The evaluator after the rounding of w, in a session that passed: E₁ if first, and else E₂. -/
def ready (p : Slice U8 × Slice U8 × Errors) (first : Bool) : Play (Party × party.Run) :=
  request true (if first then p.1 else p.2.1) >>= fun x =>
  let s := listing x.1
  let e := if first then s.model.E₁ else s.model.E₂
  let tag (i : Item) (r : Poly) := made D s e (s.model.other e) i r + if s.model.D = J then p.2.2 e (maskAt i r) r else 0
  if e = J then throw none else begin D e x >>= fun r =>
  lift (tagsOf ((s.listed.flatMap fun i => lows.map (tag i)) ++
    (s.listed.map (·.1)).dedup.flatMap fun ν => highs.map (tag (ν, 0)))) >>= fun tags =>
  lift (words .U32 (s.listed.flatMap fun i => .ofFn fun k => ((truth D s).w1 i k).val)) >>= fun h =>
  lift (party.Run.prepare_attempts { r with dealer_tags := tags } (D.stored e) h.deref) >>= fun r => pure (e, r)
/-- The corrupt party is E₁ (first) or E₂ of the session. -/
def Corrupt (p : Slice U8 × Slice U8 × Errors) (first : Bool) : Prop :=
  ∃ x ∈ started true p.1, (if first then x.1.model.E₁ else x.1.model.E₂) = J
def run6 (p : Slice U8 × Slice U8 × Errors) : Play (alloc.vec.Vec U8) :=
  ready J D p false >>= fun y => lift (party.Run.step_six y.2 (D.stored y.1))
def run7 (p : Slice U8 × Slice U8 × Errors) (m6 : Slice U8) : Play (alloc.vec.Vec U8 × Party × party.Run) :=
  ready J D p true >>= fun y => (if Corrupt J p false then pure m6 else (·.deref) <$> run6 J D p) >>= fun x =>
  lift (party.Run.step_seven y.2 (D.stored y.1) x) >>= fun z => refused z.1 >>= fun m => pure (m, y.1, z.2)
def run8 (p : Slice U8 × Slice U8 × Errors) (m7 : Slice U8) : Play (alloc.vec.Vec U8 × Party × party.Run) :=
  ready J D p false >>= fun y => (if Corrupt J p true then pure m7 else silent ((·.1.deref) <$> run7 J D p unnamed)) >>= fun x =>
  lift (party.Run.step_eight y.2 (D.stored y.1) x) >>= fun z => refused z.1 >>= fun m => pure (m, y.1, z.2)
def run9 (p : Slice U8 × Slice U8 × Errors) (m6 m8 : Slice U8) : Play (Party × party.Run) :=
  run7 J D p m6 >>= fun y => (if Corrupt J p false then pure m8 else silent ((·.1.deref) <$> run8 J D p unnamed)) >>= fun x =>
  lift (party.Run.step_nine { y.2.2 with reported_until := y.2.2.report.len } (D.stored y.2.1) x) >>= fun z =>
  refused z.1 >>= fun _ => pure (y.2.1, z.2)
/-- A valid session and its honest evaluators. -/
def honest (s : link.Session) : Play (List Party) := lift (link.Session.valid s) >>= fun b =>
  if b then pure ([(listing s).model.E₁, (listing s).model.E₂].filter (· ≠ J)) else throw (some .Order)
def entryAt (st : State) (k : ℕ) : Play (Slice U8 × Slice U8 × Errors) := (st.passed[k]?).elim (throw none) pure
def play : (m : Move) → State → Play ((match m with
    | .nonces _ => List (Vec 5 (ZMod 8)) × List Bytes | .attempts .. => List (Vec 6 (ZMod 16) × (Poly → Tag))
    | .step6 _ => Bytes | .step7 .. | .step8 .. => Bytes × List Bytes | .step9 .. => List Bytes × Option Bytes) × State)
  | .nonces rq, st => request false rq >>= fun x => honest J x.1 >>= fun es =>
    let s := listing x.1
    lift (words .U32 (s.listed.flatMap fun i => .ofFn fun k => ((truth D s).g i.1 k).val)) >>= fun h =>
    es.mapM (fun e => begin D e x >>= fun r => lift (party.Run.record_roundings r h.deref) >>= told D e) >>= fun l =>
    pure ((s.listed.map fun i => (truth D s).g i.1, l.flatten), { st with approved := insert s.msg st.approved })
  | .attempts rq₁ rq₂ err, st => request true rq₁ >>= fun x => request true rq₂ >>= fun y =>
    let s := listing x.1
    if listing y.1 ≠ s then throw none else honest J x.1 >>= fun es =>
    es.mapM (fun e => begin D e (if e = s.model.E₁ then x else y)) >>= fun _ =>
    pure (s.listed.map fun i => ((truth D s).w1 i,
        if J = s.model.E₁ ∨ J = s.model.E₂ then made D s J (s.model.other J) i else 0),
      { st with passed := st.passed ++ [(rq₁, rq₂, err)], approved := insert s.msg st.approved })
  | .step6 k, st => entryAt st k >>= run6 J D >>= fun m => pure (bytes m.val, st)
  | .step7 k m6, st => entryAt st k >>= (run7 J D · m6) >>= fun y => told D y.2.1 y.2.2 >>= fun l =>
    pure ((bytes y.1.val, l), st)
  | .step8 k m7, st => entryAt st k >>= (run8 J D · m7) >>= fun y => told D y.2.1 y.2.2 >>= fun l =>
    pure ((bytes y.1.val, l), st)
  | .step9 k m6 m8, st => entryAt st k >>= (run9 J D · m6 m8) >>= fun y => told D y.1 y.2 >>= fun l =>
    pure ((l, y.2.signature.map (bytes ·.val)), st)
/-- The honest parties, if their keys exist. -/
def host (live : Option Live) (m : Move) (st : State) : world.Prog (m.Reply × State) := pure (match live with
  | none => (by cases m <;> exact none, st)
  | some D => if h : ∃ y, (play J D m st).run = ok y then match h.choose with
      | .ok y => (by cases m <;> exact some (.ok y.1), y.2)
      | .error e => (by cases m <;> exact e.map .error, st)
    else (by cases m <;> exact none, { st with broke := true }))
end Calls

/-- An adversary in two stages, as in the model. It also names the pair keys that J holds. -/
structure Adversary (β : Type) where
  (σ : Type) (first : (Rho × Mat) × Vec 6 Fq → PMF (Named × (Party → Fin 32 → Fin 256) × σ))
  (rest : σ → (Party → Poly → Fin 256 → Tag) → Prog Move Move.Reply β)
set_option synthInstance.maxSize 2048 in
/-- A run on the code. The parties store keys that hold the dealt values, with all pair keys, under any names, and the true
key tags from both givers, which exist if ExpandA ends within its bound. -/
def run {β : Type} (C : Outside) (M : Names) (A : Adversary β) : world.Prog (Dealt × β × State) := do
  let a ← world.matrix; let s ← sample Stock.key
  let t := image a.2 s
  let (n, pair, x) ← sample (A.first (a, t))
  let d ← sample (unif Drawn)
  let key := update n.key J ((modq s.1, modq s.2) - ∑ j ∈ univ.erase J, n.key j)
  let own ← sample (unif (Dig → Index → NoncePiece × (Index → AttemptPiece)))
  let F : Pieces := fun l ν =>
    (update (n.pieces l ν).1 J (own l ν).1, fun i => update ((n.pieces l ν).2 i) J ((own l ν).2 i))
  let κ := update n.tagKey J (← sample (unif (Party → TagKey)))
  let K : Keys := ⟨a, t, key, M.seed, M.rules.val, fun P W _ => keyTags (κ P W) (key W), seals M J pair d, .full M.named⟩
  let live : Option Live := if h : ∃ stored : Party → keys.Keys, ∀ e, HoldsKeys K e (stored e) then
    some ⟨⟨K, s, F, κ⟩, h.choose⟩ else none
  pure (⟨K, s, F, κ⟩, ← (A.rest x fun W => keyTags (κ J W) (key W)).serve (@host J (C.X (oracles M F κ)) live)
    ⟨[], ∅, decide (live.isSome ≠ decide (Expands a.1))⟩)
/-- The forgery: a formatted message M' of FIPS 204, of any form, and a signature. -/
structure Output where (formatted sig : Slice U8)
/-- The message and the signature of the games that these bytes stand for. -/
def Output.message (o : Output) : Bytes := bytes o.formatted.val
def Output.signature (o : Output) : Sig :=
  let d := Fips204.sigDecode Fips204.ml65 (bytes o.sig.val); Fips204.toSig d.1 d.2.1 (d.2.2.getD default)
/-- A call did not return, or the verifier accepts a signature on a message that is not approved, or other than the signature
of its μ, in a run whose count of attempts meets cap. -/
def wins (D : Dealt) (cap : ℕ → Prop) (o : Output) (st : State) : Prop := st.broke = true ∨
  (∀ pk : Slice U8, bytes pk.val = (PK.of D.K.a D.K.t).encode →
    mldsa.verify.verify_internal .MlDsa65 pk o.formatted o.sig ≠ ok false) ∧
  (o.message ∉ st.approved ∨ ¬ IsSignature H D.K.a.2 D.s J D.F (muOf H (.of D.K.a D.K.t) o.message) o.signature) ∧
  cap (settledCount H D.K.a.2 (.of D.K.a D.K.t) D.s D.F
    ⟨{S | ∃ p ∈ st.passed, ∃ x ∈ started true p.1, S = x.1.model}, st.approved, ∅⟩)
def game (C : Outside) (M : Names) (cap : ℕ → Prop) (A : Adversary Output) : world.Prog Prop :=
  (fun r => wins J r.1 cap r.2.1 r.2.2) <$> run J C M A

/-! ## The reduction -/

/-- The adversary's second stage, through the relay. -/
def through {β : Type} (A : Adversary β) (x : A.σ × ((Rho × Mat) × Vec 6 Fq) × Named × Seals)
    (U : Party → Poly → Fin 256 → Tag) : Below (β × Notes) :=
  (A.rest x.1 U).serve (relay x.2.1.1 x.2.1.2 J x.2.2.1 x.2.2.2 (Expands x.2.1.1.1)) ⟨[], 0, [], false⟩
/-- The forger of the model's game, with its output read by out. It draws the keys of cookies and MACs. -/
def forger {β : Type} (M : Names) (A : Adversary β) (out : β × Notes → Bytes × Sig) : Forger where
  σ := A.σ × ((Rho × Mat) × Vec 6 Fq) × Named × Seals
  first k := (A.first k).bind fun y => (unif Drawn).map fun d => (y.1, y.2.2, k, y.1, seals M J y.2.1 d)
  rest x U := out <$> through J A x U
def toModel (M : Names) (A : Adversary Output) : Forger := forger J M A fun r => (r.1.message, r.1.signature)
set_option synthInstance.maxSize 2048 in
/-- The chance of an event of the adversary's output and the notes, in the run against the model's parties. -/
def chance {β : Type} (M : Names) (A : Adversary β) (E : β × Notes → Prop) : ℝ :=
  world.Pr (do
    let a ← world.matrix; let s ← sample Stock.key
    let t := image a.2 s
    let (n, x) ← sample ((forger J M A fun _ => ([], ⟨[], 0, fun _ => false⟩)).first (a, t))
    let key := update n.key J ((modq s.1, modq s.2) - ∑ j ∈ univ.erase J, n.key j)
    let own ← sample (unif (Dig → Index → NoncePiece × (Index → AttemptPiece)))
    let F : Pieces := fun l ν =>
      (update (n.pieces l ν).1 J (own l ν).1, fun i => update ((n.pieces l ν).2 i) J ((own l ν).2 i))
    let κ := update n.tagKey J (← sample (unif (Party → TagKey)))
    let held (mu : Bytes) (W : Party) (i : Item) :=
      itemTags (κ J W) (label mu) i (itemPart a.2 ((F (label mu) i.1).1 W) ((F (label mu) i.1).2 i.2 W))
    (E ·.1) <$> (through J A x fun W => keyTags (κ J W) (key W)).serve
      (fun y b => pure (respond H a.2 (.of a t) t J (trueValues H a.2 s key F κ) held y b)) ⟨∅, ∅, ∅⟩)
/-- The chance that all facts of a request hold, one of them under a cookie or a directed MAC on a fact that its honest giver
did not report. The keys are uniform,
and the run reads them only to make and test MACs. -/
def forgery {β : Type} (M : Names) (A : Adversary β) : ℝ := chance J M A (·.2.forged = true)

/-! ## The claims -/

/-- **No call fails to return, and the adversary sees what the model's run shows**, apart from a forged cookie or MAC. -/
def Simulates : Prop := Words64 → ∀ (C : Outside) (M : Names) (J : Party) (β : Type) (A : Adversary β), M.Ok →
  world.Pr ((·.2.2.broke = true) <$> run J C M A) = 0 ∧ ∀ E : β → Prop,
    world.Pr ((E ·.2.1) <$> run J C M A) ≤ chance J M A (E ·.1) + forgery J M A
/-- **A win on the code is a win in the model**, with a cap on the count of attempts or with none. -/
def Carried : Prop := Words64 → ∀ (C : Outside) (M : Names) (J : Party) (A : Adversary Output) (cap : ℕ → Prop), M.Ok →
  world.Pr (game J C M cap A) ≤
    world.Pr (gameOn (fun valid new count => valid ∧ new ∧ cap count) H expand J (toModel J M A)) + forgery J M A
def Move.isStep : Move → Bool | .step7 .. | .step8 .. | .step9 .. => true | _ => false
def Move.isAttempts : Move → Bool | .attempts .. => true | _ => false
/-- A move of steps 7 to 9 makes at most nine requests on which tags are checked, and a move that asks for a session for attempts makes at most one request for it. -/
def Counted : Prop := ∀ (M : Names) (J : Party) (A : Adversary Output) (n m : ℕ),
  ((∀ x U, (A.rest x U).Calls Move.isStep n) → (toModel J M A).Requests (9 * n)) ∧
  ((∀ x U, (A.rest x U).Calls Move.isAttempts m) → (toModel J M A).Lists m)
/-- **In this game the code is unforgeable and gives one signature for a message**, with the bounds of Sessions.Unique65 under a cap N on
the count of attempts, and of Sessions.UniqueAll65 with no cap. -/
def Secure : Prop := Words64 → ∀ (C : Outside) (M : Names) (J : Party) (A : Adversary Output) (N m n L : ℕ), M.Ok →
  (∀ x U, (A.rest x U).Calls Move.isStep n) → 6 ≤ L →
  world.Pr (game J C M (· ≤ N) A) ≤
    Listed.bound65 H expand J N (toListed H J (toModel J M A)) L + 9 * n / (q : ℝ) ^ 9 + forgery J M A ∧
  ((∀ x U, (A.rest x U).Calls Move.isAttempts m) → world.Pr (game J C M (fun _ => True) A) ≤
    Listed.bound65 H expand J (2 ^ 20 * m) (toListed H J (toModel J M A)) L + 9 * n / (q : ℝ) ^ 9 + forgery J M A)

end Refine.Stateless.Code
