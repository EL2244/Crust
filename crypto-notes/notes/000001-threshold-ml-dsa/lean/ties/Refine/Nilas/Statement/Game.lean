import Refine.Nilas.Statement.Verifier
import RangeKeys.Statement.Sampler
import Refine.Nilas.Statement.Calls
import Nilas.Statement.Bound
import Fips204.Statement.Model
/-!
# Nilas's game, played with the translated calls

The honest parties of this game are the crate's own functions, from `Identity::from_seed` to `Signer::answer`. The adversary
sends them bytes, and the game keeps the Rust values that they return. The crate's verifier judges the forgery. A call
that does not return counts as a win. The claim says that such an adversary wins, up to `n / 2^256` for `n` identity keys, no more often than the adversary
`toModel A` wins the model's game, with the same counts of calls, so that the model's bounds hold for the code.

The idealizations are the model's. The hashes are random tables on the model's points, and the crate's calls read them
on the byte forms of `ans` (`Statement/Raw.lean` plays `G` as one function that gives bytes). The stream from which a party draws gives fresh uniform bytes on the
fresh seed of each call. The adversary cannot call these two streams, and no term pays for a guessed or repeated seed
(`Statement/Seeded.lean` plays the streams and pays that term). The matrix is uniform, and there is one deployment. Identity keys are any
scheme on bytes that draws nothing beyond its seeds of 32 bytes, and their forgery stays a term of the bound. `Statement/Stock.lean` takes FIPS 204 for it.

The game also plays an honest application. It passes each step the group, the identity and the nonces of the same run, and
each value once. It has each statement of its own Finish signed once, and passes no other bytes to `Statement::load` (`Statement/Apart.lean` plays this call). The move `other` runs the inner call `sign_any`, which tests no context, and the
application keeps from it only the vouches of the game's threshold. So the move covers the public `Identity::sign`, which refuses both contexts of
vouches and is else this call (`Identities`), and a signer outside the crate that keeps all vouches back and computes this call on
fresh coins. `Public.AtRows` states this step for the public call, and no theorem states it for a signer outside the crate. A deterministic or pre-hash signer, or one that takes `μ` or a formatted message, is not played. One list parses for
both parameter sets of specs/nilas.md, so an outside signer must refuse strings under `nilas-87/vouch` too. The claims `ForeignGroups`, `ForeignNonces` and
`Vouches` cover other uses apart. The application makes its
groups by `Group::new`, which refuses a list in which a key stands twice. `Group::of` takes such a list, and no bound covers an
offer on it. A corruption shows all that
the party kept or drew, erased or not: the seed and the secret key of its identity, the coins of each signature that it gave,
its lasting secret, and the seed and the bytes of each draw of a share or a nonce. The relations `HoldsOffer` to `HoldsBound` fix
each value that a run holds or held from these, the requests and the hashes. The fresh bytes of a call that gave no signature or
no nonce are not shown.

The model shows shares and nonces, and not the bytes that gave them. So the reduction draws these bytes at the first corruption
of a party, given the values shown (`backFrom`, by `RangeKeys.Sampler.back`), and notes them. Each reduction of the bound pays
this draw, which calls no oracle. Its time and precision are not counted.
-/
noncomputable section
namespace Refine.Nilas.Code
open Aeneas Aeneas.Std Result Common Rust nilas Classical Function MeasureTheory

/-! ## The setting -/
/-- The 32 fresh bytes that a key generation or a signature takes. -/
abbrev Coins := Fin 32 → Fin 256
/-- A scheme of identity keys on bytes. Its programs call `H` and take their fresh bytes as an argument. -/
structure Keys where
  (keygen : Coins → Common.P (Option (Bytes × Bytes))) (sign : Bytes → Bytes → Coins → Common.P (Option Bytes))
  (verify : Bytes → Bytes → Bytes → Common.P Prop)
/-- What a party keeps for all its runs: the seed and the secret key of its identity, and its lasting secret. -/
structure Kept where (seed : Coins) (secret : Option Bytes) (lasting : Dig)
/-- Key generation on fresh bytes. If it gives no key, the public key is empty. -/
def Keys.enrol (K : Keys) : Common.P (Bytes × Kept) := do
  let seed ← sample (unif Coins); let lasting ← sample (unif Dig); let k ← K.keygen seed
  pure ((k.map (·.1)).getD [], ⟨seed, k.map (·.2), lasting⟩)
/-- Signing on fresh bytes, where `head` gives the bytes that stand before the signature. -/
def Keys.signer (K : Keys) (head : Coins → Bytes) (k : Kept) (m : Bytes) : Common.P (Option Bytes) := do
  let rnd ← sample (unif Coins); k.secret.elim (pure none) fun sk => Option.map (head rnd ++ ·) <$> K.sign sk m rnd
/-- The threshold, the row of specs/nilas.md that serves it, the identity keys and their parameter set. -/
structure Setting where (T : ℕ) (row : ShortLived.Row) (K : Keys) (ids : mldsa.params.Set)
variable (Y : Setting)
def Setting.Ok : Prop := ShortLived.rows.find? (Y.T ≤ ·.tMax) = some Y.row
abbrev Setting.set : ℕ := setNo Y.ids
abbrev Setting.P : Nilas.Params := ⟨Y.T, Y.row.cap, Y.row.B, Y.row.b, Y.row.R, Y.row.share, Y.row.nonce⟩
/-- The identity scheme of the model's game. Its signer puts its coins before each signature, so that the reduction can show them. -/
abbrev Setting.I : SigScheme Bytes fun _ => Out := ⟨Bytes, Kept, Bytes, Y.K.enrol, Y.K.signer List.ofFn, Y.K.verify⟩
/-- The same scheme with bare signatures. -/
abbrev Setting.bare : SigScheme Bytes fun _ => Out := ⟨Bytes, Kept, Bytes, Y.K.enrol, Y.K.signer fun _ => [], Y.K.verify⟩
abbrev Setting.Table := (x : Nilas.Point Bytes Y.row.b) → x.Ans
/-- The bits of a value of a response. -/
def Setting.zBits : ℕ := ((furtherTable.lookup Y.row.tMax).getD []).getD 0 0

/-- The inputs of `H` in signing and verifying under a key of the protocol: a key, `c~` and `μ ‖ w₁` have at most 1,952 bytes, and
`tr ‖ M'` has the byte 0 after `tr`. -/
def Hashed (x : Bytes) : Prop := x.length ≤ 1952 ∨ x[64]? = some 0
/-- The points whose fields fit their byte form, and the inputs of `H` that the protocol hashes. -/
def Encodable (set : ℕ) {b : ℕ} : Nilas.Point Bytes b → Prop
  | .list L => L.Ok ∧ ∀ k ∈ L.keys, k.length = if set = 65 then 1952 else 2592
  | .share _ i _ | .nonce _ i _ => i < 256
  | .key _ S ds _ τ => S.length < 256 ∧ ds.length = S.length ∧ (∀ j ∈ S, j < 256) ∧
      τ.notBefore < 2 ^ 64 ∧ τ.notAfter < 2 ^ 64 ∧ τ.free.length ≤ 255
  | .spin _ mu _ _ => mu.length = 64
  | .h x => Hashed x
  | .turn _ => True
/-- More bytes than any draw reads. -/
abbrev Fresh := Fin 270448 → Fin 256
/-- The same oracles, but the two streams of draws give the bytes `D` on inputs that begin with the seed. -/
def drawing (O : Oracles) (seed : Dig) (D : Fresh) : Oracles :=
  { O with g := fun l x => if (l = label "nilas/draw-share" ∨ l = label "nilas/draw-nonce") ∧ List.ofFn seed <+: x then
      fun i => (List.ofFn D).getD i 0 else O.g l x }
/-- The key and the signature of the games that bytes stand for. -/
def keyOf (mat : Rho → Mat) (pk : Bytes) : PK :=
  ⟨fix 32 pk, mat (fix 32 pk), fun i => .ofNat 1024 (Fips204.toVec (Fips204.pkDecode Fips204.ml65 pk).2 i).toNat⟩
def sigOf (σ : Bytes) : Sig := let d := Fips204.sigDecode Fips204.ml65 σ; Fips204.toSig d.1 d.2.1 (d.2.2.getD default)

/-- The crate's outside calls, whose hashes answer from the tables `g` and the matrix `a`. -/
structure Outside where
  (O : Y.Table → Rho × Mat → Oracles) (X : Oracles → nilas.Ext)
  runs : ∀ g a, Runs (X (O g a)) (O g a) ∧ ∀ seed D, Runs (X (drawing (O g a) seed D)) (drawing (O g a) seed D)
  tables : ∀ g a z, Encodable Y.set z → ans (O g a) Y.set Y.row.b z = g z
  matrix : ∀ g a, aOf (O g a) = a
/-- The laws on the calls of `ext.rs`. KeyGen and Sign answer as the model's identity scheme does, and Verify takes only what
the game's two verifiers take, where `mat` expands the seed of a key. The model's identity scheme does not see the matrix `a`,
whose streams both parameter sets read, so its laws leave out keys whose seed `ρ'` is the shared `ρ`.
Stock Verify (the number 0) takes all that Verify under listed keys of ML-DSA-65 takes. -/
structure Calls extends Outside Y where
  mat : Rho × Mat → Rho → Mat
  own : ∀ a, mat a a.1 = a.2
  keys : ∀ g seed, ∃ (ρ' : Rho) (k : Option (Bytes × Bytes)),
    Common.fixed g (Nilas.onH Y.P Y.I (Y.K.keygen seed)) = PMF.pure k ∧ ∀ a, ρ' ≠ a.1 → (O g a).keygen Y.set seed = k ∧
      ∀ x ∈ k, fix 32 x.1 = ρ' ∧ ∀ m rnd,
        Common.fixed g (Nilas.onH Y.P Y.I (Y.K.sign x.2 m rnd)) = PMF.pure ((O g a).sign Y.set x.2 m rnd)
  vouch : ∀ g a pk m σ, fix 32 pk ≠ a.1 → (O g a).verify Y.set pk m σ = true →
    Common.fixed g (Nilas.onH Y.P Y.I (Y.K.verify pk m σ)) = PMF.pure True
  stock : ∀ g a pk ctx M σ, pk.length = 1952 → (O g a).verify 0 pk (Nilas.formatted ctx M) σ = true → σ.length = 3309 ∧
    (Fips204.sigDecode Fips204.ml65 σ).2.2.isSome ∧
    Common.fixed g (accepts Nilas.hashH 55 (keyOf (mat a) pk) (Nilas.formatted ctx M) (sigOf σ)) = PMF.pure True
  wider : ∀ g a pk m σ, (O g a).verify 65 pk m σ = true → (O g a).verify 0 pk m σ = true

/-! ## Runs of the crate -/
/-- The value that a party holds for its share. A refused Open or Finish leaves none. -/
inductive Stage | offer (x : party.Offer) | opened (x : party.Opened) | signer (x : party.Signer) | gone
inductive Held | nonce (x : party.Nonce) | bound (x : party.Bound)
/-- A draw: its seed, and the bytes that the stream gives on it. -/
abbrev Drawn := Dig × Fresh
/-- A run: the party, its identity, its group, its share, its nonces by number, and the string that its Finish gave to vouch for. The last
two fields are no values of the crate: they record the draw of the share and of each nonce, for a corruption to show. -/
structure Run where
  (p : ℕ) (id : certificate.Identity) (grp : list.Group) (stage : Stage) (held : ℕ → Option Held) (vouch : Bytes)
  (share : Drawn) (nonces : ℕ → Option Drawn)
/-- A party: the seed of its identity, its lasting secret, and the identity if key generation gave one. -/
structure Party where (seed : Coins) (lasting : Dig) (id : Option certificate.Identity)
def Party.key (x : Party) : Bytes := (x.id.map fun i => bytes i.public.val).getD []
def Party.kept (x : Party) : Kept := ⟨x.seed, x.id.map fun i => bytes i.secret.val, x.lasting⟩
/-- A reply or a refusal of the crate, or `none` if the move fits no value that the party holds. -/
abbrev Said := Option (core.result.Result Bytes Abort)

/-- The value of a call, if it returns. -/
def value {α : Type} (r : Result α) : Option α := if h : ∃ a, r = ok a then some h.choose else none

section Steps
variable [X : nilas.Ext]
def enrol (set : mldsa.params.Set) (c : Coins × Dig) : Option Party :=
  (value (certificate.Identity.from_seed set (arr 32#usize c.1))).map (⟨c.1, c.2, ·⟩)
def offer (domain : Fin 32 → Fin 256) (d : Drawn) (lasting : Dig) (p : ℕ) (id : certificate.Identity) (x : Slice U8)
    (i : U8) : Option (Said × Option Run) :=
  (value (list.Group.new x (arr 32#usize domain))).bind fun
  | .Err e => some (some (.Err e), none)
  | .Ok grp => (value (party.Offer.new grp i (arr 64#usize d.1) (arr 64#usize lasting))).map fun
    | .Ok (y, reply) => (some (.Ok (bytes reply.val)), some ⟨p, id, grp, .offer y, fun _ => none, [], d, fun _ => none⟩)
    | .Err e => (some (.Err e), none)
def «open» (request : Slice U8) (τ : certificate.Terms) (r : Run) : Option (Said × Run) := match r.stage with
  | .offer x => (value (party.Offer.open x r.grp request τ)).map fun
    | .Ok (y, reply) => (some (.Ok (bytes reply.val)), { r with stage := .opened y })
    | .Err e => (some (.Err e), { r with stage := .gone })
  | _ => some (none, r)
/-- A new nonce takes the number of nonces that the share has made so far. -/
def keep (r : Run) (n : ℕ) (d : Drawn) : core.result.Result (party.Nonce × alloc.vec.Vec U8) Abort → Said × Run
  | .Ok (x, reply) => (some (.Ok (bytes reply.val)),
      { r with held := update r.held n (some (.nonce x)), nonces := update r.nonces n (some d) })
  | .Err e => (some (.Err e), r)
def commit (d : Drawn) (r : Run) : Option (Said × Run) := match r.stage with
  | .opened x => (value (party.Opened.commit x r.grp (arr 64#usize d.1))).map fun y =>
    keep { r with stage := .opened y.2 } x.share.made.val d y.1
  | .signer x => (value (party.Signer.commit x r.grp (arr 64#usize d.1))).map fun y =>
    keep { r with stage := .signer y.2 } x.share.made.val d y.1
  | _ => some (none, r)
/-- Finish, and then the vouch on the statement that it returns. -/
def finish (request : Slice U8) (rnd : Coins) (r : Run) : Option (Said × Run) := match r.stage with
  | .opened x => (value (party.Opened.finish x r.grp request)).bind fun
    | .Ok (y, st) => (value (party.Statement.vouch st r.grp r.id (arr 32#usize rnd))).map fun v =>
      (some (match v with | .Ok σ => .Ok (bytes σ.val) | .Err e => .Err e),
        { r with stage := .signer y, vouch := bytes st.bytes.val })
    | .Err e => some (some (.Err e), { r with stage := .gone })
  | _ => some (none, r)
def reveal (n : ℕ) (request ctx M : Slice U8) (r : Run) : Option (Said × Run) := match r.stage, r.held n with
  | .signer x, some (.nonce c) => (value (party.Signer.reveal x r.grp c request ctx M)).map fun
    | (.Ok (b, reply), y) =>
      (some (.Ok (bytes reply.val)), { r with stage := .signer y, held := update r.held n (some (.bound b)) })
    | (.Err e, y) => (some (.Err e), { r with stage := .signer y, held := update r.held n none })
  | _, _ => some (none, r)
def answer (n : ℕ) (request : Slice U8) (r : Run) : Option (Said × Run) := match r.stage, r.held n with
  | .signer x, some (.bound b) => (value (party.Signer.answer x r.grp b request)).map fun y =>
    (some (match y.1 with | .Ok reply => .Ok (bytes reply.val) | .Err e => .Err e),
      { r with stage := .signer y.2, held := update r.held n none })
  | _, _ => some (none, r)
end Steps

/-! ## The game -/
inductive Move
  | point (x : Nilas.Point Bytes Y.row.b) | offer (p : ℕ) (list : Slice U8) (i : U8)
  | «open» (ℓ : ℕ) (request : Slice U8) (τ : certificate.Terms) | commit (ℓ : ℕ) | finish (ℓ : ℕ) (request : Slice U8)
  | reveal (ℓ n : ℕ) (request ctx M : Slice U8) | answer (ℓ n : ℕ) (request : Slice U8)
  | other (p : ℕ) (ctx M : Slice U8) | corrupt (p : ℕ)
variable {Y}
abbrev Move.Reply : Move Y → Type
  | .point x => x.Ans | .other .. => Option Bytes
  | .corrupt _ => Option (Kept × List Coins × List (Drawn × (ℕ → Option Drawn)))
  | _ => Said
/-- As in the model, with the Rust values in place of the model's keys and runs, a mark that a call did not return, and the
coins of each signature with its party. -/
structure State where
  (parties : List Party) (corrupt : List ℕ) (runs : ℕ → Option Run) (next : ℕ) (log : List (ℕ × Bytes × Bytes))
  (broke : Bool) (coins : List (ℕ × Coins))
/-- The coins of party `p`. -/
def coinsOf (p : ℕ) (l : List (ℕ × Coins)) : List Coins := (l.filter (·.1 = p)).map (·.2)
def onRun (ℓ : ℕ) (s : State) (f : Run → Option (Said × Run)) : Said × State := match s.runs ℓ with
  | some r => if r.p ∈ s.corrupt then (none, s) else match f r with
    | some y => (y.1, { s with runs := update s.runs ℓ (some y.2) })
    | none => (none, { s with broke := true })
  | none => (none, s)
/-- A slice of Rust has at most half as many bytes as a word can count. -/
def Short (x : Slice U8) : Prop := 2 * x.val.length ≤ Usize.max
/-- A party offers on a well-formed list with no key twice, of this threshold and parameter set that holds its key at the place `i`. -/
def Listed (Y : Setting) (x : Bytes) (i : ℕ) (key : Bytes) : Prop :=
  ListGood x ∧ (listOf x).2 = Y.set ∧ (listOf x).1.t = Y.T ∧ (listOf x).1.key i = some key
variable (X : Oracles → nilas.Ext) (O : Oracles)
def host : (x : Move Y) → State → Nilas.Code Bytes Y.row.b (x.Reply × State)
  | .point x, s => (·, s) <$> call x
  | .offer p x i, s => match s.parties[p]? with
    | some ⟨_, lasting, some id⟩ => if p ∉ s.corrupt ∧ Listed Y (bytes x.val) i.val (bytes id.public.val) then do
        let seed ← sample (unif Dig); let D ← sample (unif Fresh)
        pure (match @offer (X (drawing O seed D)) O.domain (seed, D) lasting p id x i with
          | some (y, some r) => (y, { s with runs := update s.runs s.next (some r), next := s.next + 1 })
          | some (y, none) => (y, s)
          | none => (none, { s with broke := true }))
      else pure (none, { s with broke := s.broke || (value (@list.Group.new (X O) x (arr 32#usize O.domain))).isNone })
    | _ => pure (none, s)
  | .open ℓ request τ, s => pure (if Short request then onRun ℓ s (@«open» (X O) request τ) else (none, s))
  | .commit ℓ, s => do
    let seed ← sample (unif Dig); let D ← sample (unif Fresh)
    pure (onRun ℓ s (@commit (X (drawing O seed D)) (seed, D)))
  | .finish ℓ request, s => do
    let rnd ← sample (unif Coins)
    pure (match onRun ℓ s (@finish (X O) request rnd), s.runs ℓ with
      | (some (.Ok σ), s'), some r => (some (.Ok σ), { s' with coins := (r.p, rnd) :: s'.coins })
      | y, _ => y)
  | .reveal ℓ n request ctx M, s => pure (match onRun ℓ s (@reveal (X O) n request ctx M), s.runs ℓ with
    | (some (.Ok v), s'), some r =>
      (some (.Ok v), { s' with log := (r.p, r.vouch, Nilas.formatted (bytes ctx.val) (bytes M.val)) :: s'.log })
    | y, _ => y)
  | .answer ℓ n request, s => pure (onRun ℓ s (@answer (X O) n request))
  | .other p ctx M, s => match s.parties[p]? with
    | some ⟨_, _, some id⟩ => if p ∉ s.corrupt ∧ ¬ Nilas.Reserved Y.T (bytes ctx.val) (bytes M.val) then do
        let rnd ← sample (unif Coins)
        pure (match value (@certificate.Identity.sign_any (X O) id ctx M (arr 32#usize rnd)) with
          | some (.Ok σ) => (some (bytes σ.val), { s with coins := (p, rnd) :: s.coins })
          | some (.Err _) => (none, s)
          | none => (none, { s with broke := true }))
      else pure (none, s)
    | _ => pure (none, s)
  | .corrupt p, s => pure (match s.parties[p]? with
    | some x => (some (x.kept, coinsOf p s.coins, (List.range s.next).filterMap fun ℓ =>
        ((s.runs ℓ).filter (·.p = p)).map fun r => (r.share, r.nonces)), { s with corrupt := p :: s.corrupt })
    | none => (none, s))

/-- The forgery: a list, a certificate, the verifier's time, a message with its context, and signatures. -/
structure Output where (list cert : Slice U8) (now : U64) (ctx M : Slice U8) (sigs : List (Slice U8))
/-- The crate's verifier on the forgery: `none` if a call does not return, `some none` if it refuses, and else the signer
set that it gives and the string that these signers must have vouched for. -/
def verdict [nilas.Ext] (o : Output) : Option (Option (List ℕ × Bytes)) := (value (list.List.decode o.list)).bind fun
  | .Err _ => some none
  | .Ok v => (value (certificate.check v o.cert)).bind fun
    | .Err _ => some none
    | .Ok k => (o.sigs.mapM fun σ => value (certificate.Certified.verify k o.now o.ctx o.M σ)).bind fun passed =>
      (value (certificate.statement v k.signers.deref k.pk.deref k.terms)).map fun st =>
        if passed.all id then some (nats k.signers.val, bytes st.val) else none
/-- A call did not return, or the verifier passes `m` distinct signatures under a list of this threshold and parameter set in one of three
cases. It names no `T` rising places of the list. Or `m` is not zero and the time lies outside the dates in the
certificate's bytes. Or it names a party that was never corrupted and passed fewer than `m` Reveals on the message in runs
that finished on this string, with or without a vouch. -/
def wins (Y : Setting) [nilas.Ext] (o : Output) (s : State) : Prop := s.broke = true ∨ Short o.cert ∧ match verdict o with
  | none => True
  | some none => False
  | some (some (S, st)) => let L := listOf (bytes o.list.val)
    L.2 = Y.set ∧ L.1.t = Y.T ∧ (o.sigs.map (·.val)).Nodup ∧ (¬ (S.length = Y.T ∧ Rising L.1.n S) ∨
      (o.sigs ≠ [] ∧ ¬ ∃ τ ∈ termsOf ((bytes o.cert.val).drop (1 + Y.T + 1952)),
        τ.1.notBefore ≤ o.now.val ∧ o.now.val ≤ τ.1.notAfter) ∨
      ∃ j ∈ S, ∃ p x, s.parties[p]? = some x ∧ p ∉ s.corrupt ∧ L.1.key j = some x.key ∧
        s.log.count (p, st, Nilas.formatted (bytes o.ctx.val) (bytes o.M.val)) < o.sigs.length)
abbrev Adversary (Y : Setting) := (Rho × Mat) × List Bytes → Prog (Move Y) Move.Reply Output
def game (C : Outside Y) (g : Y.Table) (n : ℕ) (A : Adversary Y) : Nilas.Code Bytes Y.row.b Prop := do
  let a ← sample (unif (Rho × Mat))
  let coins ← each n fun _ => do let seed ← sample (unif Coins); let lasting ← sample (unif Dig); pure (seed, lasting)
  match (List.ofFn coins).mapM (@enrol (C.X (C.O g a)) Y.ids) with
  | none => pure True
  | some ps => do
    let r ← (A (a, ps.map Party.key)).serve (host C.X (C.O g a)) ⟨ps, [], fun _ => none, 0, [], false, []⟩
    pure (@wins Y (C.X (C.O g a)) r.1 r.2)
/-- The chance of a win, over tables drawn whole from the laws of the model's random oracles. -/
def chance (C : Outside Y) (n : ℕ) (A : Adversary Y) : ENNReal :=
  letI : ∀ z : Nilas.Point Bytes Y.row.b, MeasurableSpace z.Ans := fun _ => ⊤
  ∫⁻ g, Common.fixed g (game C g n A) True ∂Measure.infinitePi fun z => (Nilas.Point.law z).toMeasure

/-! ## The reduction to the model's game -/
/-- The pair and the opening that fresh bytes give under the weights `w₁` and `w₂`, where the pair begins at place `a`. -/
def drawnFrom (a : ℕ) (w₁ w₂ : List ℕ) (D : Fresh) : Common.Pair × Seed :=
  let x := List.ofFn D; let w (l : List ℕ) : Fin 6 → ℤ := fun m => l.getD m 0
  ((drawnVec 5 (w w₁) x a, drawnVec 6 (w w₂) x (a + 4096 * w₁.length * 5)), fix 48 x)
abbrev Setting.shareFrom (Y : Setting) := drawnFrom 112 Y.row.s1 Y.row.s2
abbrev Setting.nonceFrom (Y : Setting) := drawnFrom 48 Y.row.y1 Y.row.y2
/-! ### Draws at a corruption -/
/-- Byte `j` of a stream that holds, from place `a` on, the first `u` blocks of each coefficient in the order of the draws. -/
def byteAt {n k : ℕ} [NeZero n] [NeZero k] (a u : ℕ) (x : Fin n → Fin k → RangeKeys.Sampler.Block) (j : ℕ) : Fin 256 :=
  let o := j - a
  x (.ofNat _ (256 * (o / (4096 * u)) + o % 4096 / 16)) (.ofNat _ (o % (4096 * u) / 4096)) (.ofNat _ o)
/-- Fresh bytes with the opening `op` first, the blocks `b` of both parts from place `a` on, and `rest` elsewhere. -/
def fill (a u₁ u₂ : ℕ) (b : RangeKeys.Sampler.Blocks) (op : Seed) (rest : Fresh) : Fresh := fun j =>
  let a' := a + 4096 * u₁ * 5
  if h : j.val < 48 then op ⟨j.val, h⟩ else if a ≤ j.val ∧ j.val < a' then byteAt a u₁ b.1 j
  else if a' ≤ j.val ∧ j.val < a' + 4096 * u₂ * 6 then byteAt a' u₂ b.2 j else rest j
/-- **The draw at a corruption.** Fresh bytes that give the pair and the opening `d`. For each coefficient `RangeKeys.Sampler.back`
draws the base values one weight after the other, from tables of partial sums with under 400,000 entries, and then a block of
16 bytes for each, from the interval that `RangeKeys.Sampler.Back` names. All other bytes are uniform. The weights have up to 640
bits, so an exact draw has an expected time alone. -/
def backFrom (a : ℕ) (w₁ w₂ : List ℕ) (d : Common.Pair × Seed) : PMF Fresh := do
  let b ← RangeKeys.Sampler.back w₁ w₂ d.1
  let rest ← unif Fresh
  pure (fill a w₁.length w₂.length b d.2 rest)
abbrev Setting.shareBack (Y : Setting) := backFrom 112 Y.row.s1 Y.row.s2
abbrev Setting.nonceBack (Y : Setting) := backFrom 48 Y.row.y1 Y.row.y2
/-- What the reduction notes of a run: the party, the stage (offer, opened, signer, gone as 0 to 3), the count of nonces,
which of them are held, unbound or bound, the seeds of the draws, the numbers of the nonces that the model has used up, and
the draws once a corruption has shown them. -/
structure Note where
  (p stage made : ℕ) (held : ℕ → Option Bool) (share : Dig) (nonces : ℕ → Option Dig) (spent : List ℕ)
  (shown : Option (Drawn × (ℕ → Option Drawn)))
structure Notes where (corrupt : List ℕ) (runs : ℕ → Option Note) (next : ℕ) (coins : List (ℕ × Coins))
/-- A signature of party `p` in the model: the reduction notes the coins and passes the rest on. -/
def Notes.signed (t : Notes) (p : ℕ) (v : Bytes) : Bytes × Notes := (v.drop 32, { t with coins := (p, fix 32 v) :: t.coins })
def refusal : Nilas.Abort → Abort
  | .signerSet => .SignerSet | .ownCommitment => .OwnCommitment | .terms => .Terms | .opening => .Opening
  | .budget => .Budget | .identity => .Identity | .vouch => .Vouch | .response => .Response | _ => .Malformed
abbrev Below (Y : Setting) := Prog (Nilas.Move Y.P Y.I) Nilas.Move.Reply
/-- One move of the model's game. A reply is encoded, and the note of the run becomes `yes` or `no`. -/
def pass (ℓ : ℕ) (t : Notes) {α : Type} (move : Below Y (Except Nilas.Abort α)) (enc : α → Bytes) (yes : Note)
    (no : Nilas.Abort → Note) : Below Y (Said × Notes) := do
  match ← move with
  | .ok v => pure (some (.Ok (enc v)), { t with runs := update t.runs ℓ (some yes) })
  | .error e => pure (some (.Err (refusal e)), { t with runs := update t.runs ℓ (some (no e)) })
/-- A refusal with the new note of the run. It makes no move of the model's game. -/
def refuse (ℓ : ℕ) (t : Notes) (e : Abort) (no : Note) : Below Y (Said × Notes) :=
  pure (some (.Err e), { t with runs := update t.runs ℓ (some no) })
def onNote (ℓ : ℕ) (t : Notes) (fits : Note → Prop) (f : Note → Below Y (Said × Notes)) : Below Y (Said × Notes) :=
  match t.runs ℓ with
  | some r => if r.p ∉ t.corrupt ∧ fits r then f r else pure (none, t)
  | none => pure (none, t)
/-- The draws of a run, from the values that the model shows. -/
def Note.draws (r : Note) (m : Nilas.Run Bytes Y.row.b) : PMF (Drawn × (ℕ → Option Drawn)) := do
  let D ← Y.shareBack (m.s, m.op)
  let ns ← each r.made fun n => match r.nonces n.val, (m.nonces n.val).or ((r.spent.zip m.spent).lookup n.val) with
    | some seed, some e => (fun D => some (seed, D)) <$> Y.nonceBack (e.y, e.op)
    | _, _ => PMF.pure none
  pure ((r.share, D), fun n => if h : n < r.made then ns ⟨n, h⟩ else none)
/-- The runs of party `p` with their numbers. -/
def Notes.runsOf (t : Notes) (p : ℕ) : List (ℕ × Note) :=
  (List.range t.next).filterMap fun ℓ => ((t.runs ℓ).filter (·.p = p)).map (ℓ, ·)
/-- The notes after a corruption of `p` that showed the draws `l`. -/
def Notes.showing (t : Notes) (p : ℕ) (l : List (ℕ × Drawn × (ℕ → Option Drawn))) : Notes := { t with
  corrupt := p :: t.corrupt, runs := fun ℓ => (t.runs ℓ).map fun r => { r with shown := (l.lookup ℓ).or r.shown } }
def ask (x : Nilas.Move Y.P Y.I) : Below Y x.Reply := call x
def relay : (x : Move Y) → Notes → Below Y (x.Reply × Notes)
  | .point x, t => (·, t) <$> ask (.point x)
  | .offer p list i, t => if ListGood (bytes list.val) ∧ (listOf (bytes list.val)).2 = Y.set then do
      let seed ← sample (unif Dig)
      match ← ask (.offer p (listOf (bytes list.val)).1 i.val) with
      | .ok v => pure (some (.Ok (List.ofFn v.1 ++ bodyBytes v.2)),
          { t with runs := update t.runs t.next (some ⟨p, 0, 0, fun _ => none, seed, fun _ => none, [], none⟩),
                   next := t.next + 1 })
      | .error _ => pure (none, t)
    else pure (none, t)
  | .open ℓ request τ, t => onNote ℓ t (fun r => Short request ∧ r.stage = 0) fun r =>
    let gone := { r with stage := 3 }
    match termsOf (bytes request.val) with
    | none => refuse ℓ t .Malformed gone
    | some (τ', e) => if τ' ≠ terms τ then refuse ℓ t .Disagreement gone else
      match openOf Y.T ((bytes request.val).drop e) with
      | none => refuse ℓ t .Malformed gone
      | some (S, ds, salt, sum) =>
        pass ℓ t (ask (.open ℓ S ds salt sum (terms τ))) List.ofFn { r with stage := 1 } fun _ => gone
  | .commit ℓ, t => onNote ℓ t (fun r => r.stage = 1 ∨ r.stage = 2) fun r => do
    let seed ← sample (unif Dig)
    pass ℓ t (ask (.commit ℓ)) (fun v => List.ofFn v.1 ++ padBytes v.2) { r with
      made := r.made + 1, held := update r.held r.made (some false), nonces := update r.nonces r.made (some seed) }
      fun _ => r
  | .finish ℓ request, t => onNote ℓ t (·.stage = 1) fun r => match openingsOf Y.T (bytes request.val) with
    | none => refuse ℓ t .Malformed { r with stage := 3 }
    | some ops => do
      match ← ask (.finish ℓ ops) with
      | .ok v => pure (some (.Ok (t.signed r.p v).1),
          { (t.signed r.p v).2 with runs := update t.runs ℓ (some { r with stage := 2 }) })
      | .error e => refuse ℓ t (refusal e) { r with stage := if e = .identity then 2 else 3 }
  | .reveal ℓ n request ctx M, t => onNote ℓ t (fun r => r.stage = 2 ∧ r.held n = some false) fun r =>
    let used := { r with held := update r.held n none }
    match revealOf Y.T Y.row.b (bytes request.val) with
    | none => refuse ℓ t .Malformed used
    | some (salt, ds, sum, ctx', M') => if (ctx', M') ≠ (bytes ctx.val, bytes M.val) then refuse ℓ t .Disagreement used else
      pass ℓ t (ask (.reveal ℓ n salt ds sum ctx' M')) List.ofFn { r with held := update r.held n (some true) } fun _ => used
  | .answer ℓ n request, t => onNote ℓ t (fun r => r.stage = 2 ∧ r.held n = some true) fun r =>
    let used := { r with held := update r.held n none }
    match openingsOf Y.T (bytes request.val) with
    | none => refuse ℓ t .Malformed used
    | some ops => let spent := { used with spent := n :: r.spent }
      pass ℓ t (ask (.answer ℓ n ops)) (responseBytes Y.zBits) spent fun e => if e = .opening ∨ e = .budget then spent else used
  | .other p ctx M, t => do
    match ← ask (.other p (bytes ctx.val) (bytes M.val)) with
    | some v => pure (some (t.signed p v).1, (t.signed p v).2)
    | none => pure (none, t)
  | .corrupt p, t => do
    match ← ask (.corrupt p) with
    | some v => do
      let mine := (t.runsOf p).zip v.2
      let ds ← sample (mine.mapM fun x => x.1.2.shown.elim (x.1.2.draws x.2) PMF.pure : PMF _)
      pure (some (v.1, coinsOf p t.coins, ds), t.showing p ((mine.map (·.1.1)).zip ds))
    | none => pure (none, t)
/-- The forgery in the model's values: the certificate is read as the crate's test reads it. -/
def Output.read (mat : Rho → Mat) (o : Output) : Nilas.Output Y.I :=
  let c := bytes o.cert.val
  let k := keyOf mat ((c.drop (1 + Y.T)).take 1952)
  let τ := (termsOf (c.drop (1 + Y.T + 1952))).getD (⟨0, 0, []⟩, 0)
  ⟨(listOf (bytes o.list.val)).1, ⟨((c.drop 1).take Y.T).map Fin.val, k.rho, k.A, k.t1, τ.1, (List.range Y.T).map fun j =>
    (c.drop (1 + Y.T + 1952 + τ.2 + sigLen Y.set * j)).take (sigLen Y.set)⟩,
    o.now.val, bytes o.ctx.val, bytes o.M.val, o.sigs.map fun σ => sigOf (bytes σ.val)⟩
/-- The reduction runs the adversary once, decodes its requests and encodes the replies. -/
def toModel (mat : Rho × Mat → Rho → Mat) (A : Adversary Y) : Nilas.Adversary Y.P Y.I := fun i =>
  (fun r => r.1.read (mat i.1)) <$> (A i).serve relay ⟨[], fun _ => none, 0, []⟩

/-! ## The claim -/
def Move.isOracle : Move Y → Bool | .point _ => true | _ => false
def Move.isOffer : Move Y → Bool | .offer .. => true | _ => false
def Counted (A : Adversary Y) (q qS U w : ℕ) : Prop := ∀ i, (A i).Calls Move.isOracle q ∧
  (A i).Calls (fun x => !x.isOracle) qS ∧ (A i).Calls Move.isOffer U ∧ Leaves (fun o => o.sigs.length ≤ w) (A i)
/-- **A win on the code is a win in the model**, for each table and in the mean, at the same counts of calls. The term
`n / 2^256` pays for an identity key whose seed is `ρ`. -/
def Carried : Prop := ∀ (Y : Setting) (C : Calls Y) (n : ℕ) (A : Adversary Y), Y.Ok →
  (∀ g, Common.fixed g (game C.toOutside g n A) True ≤ Common.fixed g (Nilas.game Y.P Y.I n (toModel C.mat A)) True +
    n / 2 ^ 256) ∧
  chance C.toOutside n A ≤ ENNReal.ofReal (Nilas.chance Y.P Y.I n (toModel C.mat A)) + n / 2 ^ 256 ∧
  ∀ q qS U w, Counted A q qS U w → Nilas.Counted Y.P Y.I (toModel C.mat A) q qS U w
/-- **The code is unforgeable.** At each row of specs/nilas.md, the chance of a win against the code is at most the
model's classical bound at the reduction, which ends in the identity keys' forgery and ML-DSA-65's own problems, plus `n / 2^256`. -/
def Secure : Prop := ∀ (Y : Setting) (C : Calls Y) (n q qS U w qI : ℕ) (A : Adversary Y), Y.Ok → Nilas.Bounded Y.I qI →
  Counted A q qS U w → chance C.toOutside n A ≤ ENNReal.ofReal
    (Nilas.classicalSide Y.P Y.I Y.row.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) n q qS U w qI (toModel C.mat A)) +
    n / 2 ^ 256
/-- The counts of `Counted` but that of the oracle calls, which the rules bound. -/
def Moves (A : Adversary Y) (qS U w : ℕ) : Prop := ∀ i,
  (A i).Calls (fun x => !x.isOracle) qS ∧ (A i).Calls Move.isOffer U ∧ Leaves (fun o => o.sigs.length ≤ w) (A i)
/-- **The same under the rules on oracles.** If the adversary's oracle calls gain at most `v`, the model's bound holds with
the same `v`, since the reduction passes each oracle call on and makes none of its own. -/
def SecureRules : Prop := ∀ (Y : Setting) (C : Calls Y) (n qS U w qI : ℕ) (A : Adversary Y) (v : Rules), Y.Ok →
  Nilas.Bounded Y.I qI → Moves A qS U w → v.Bounds Move.isOracle A → chance C.toOutside n A ≤ ENNReal.ofReal
    (Nilas.rulesSide Y.P Y.I Y.row.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) n qS U w qI (toModel C.mat A) v) +
    n / 2 ^ 256
/-- **The draw at a corruption is exact.** At each value that fresh bytes can give, it has the law of uniform bytes given that value.
These values are those of the crate's own draws, on the streams of the game. -/
def DrawsBack : Prop := ∀ Y : Setting, Y.Ok →
  (∀ v ∈ Set.range Y.shareFrom, Y.shareBack v = given (unif Fresh) (Y.shareFrom · = v)) ∧
  (∀ v ∈ Set.range Y.nonceFrom, Y.nonceBack v = given (unif Fresh) (Y.nonceFrom · = v)) ∧
  ∀ O seed D r, RowFor r Y.T → (∀ lasting h i, let d := shareDraw (drawing O seed D) r (List.ofFn seed) lasting h i
    (d.1, d.2.1) = Y.shareFrom D) ∧ ∀ hedge kid made, nonceDraw (drawing O seed D) r (List.ofFn seed) hedge kid made = Y.nonceFrom D
/-- The forger with 32 zeros before each signature that it asks for. -/
def blind {α : Type} (F : Y.I.Forger α) : Y.bare.Forger α := fun pk => (F pk).via fun
  | .inl y => call (R := Two (fun _ => Out) fun _ => Option Bytes) (.inl y)
  | .inr m => Option.map (.replicate 32 0 ++ ·) <$> call (R := Two (fun _ => Out) fun _ => Option Bytes) (.inr m)
/-- **The shown coins cost nothing.** The forger for party `p` refuses to corrupt it, so it never shows the coins of its key. Its
chance in the bounds above is the chance of a forger against bare signatures. -/
def CoinsUnseen : Prop := ∀ (Y : Setting) (mat : Rho × Mat → Rho → Mat) (n p : ℕ) (A : Adversary Y) (E : Env Bytes fun _ => Out),
  Y.I.euf E (Nilas.toEuf Y.P Y.I n p (toModel mat A)) = Y.bare.euf E (blind (Nilas.toEuf Y.P Y.I n p (toModel mat A)))
end Refine.Nilas.Code
