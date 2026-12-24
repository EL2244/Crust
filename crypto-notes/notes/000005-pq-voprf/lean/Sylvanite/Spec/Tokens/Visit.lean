import Sylvanite.Spec.Final.Correct
import Sylvanite.Spec.Tokens.Served
/-!
Correctness: an honest client, issuer and origin, all on the Rust of code/tokens. The client refills one cell with
one request. In the next period, for each token, the origin sends its challenge, a new client object shows a token from the stored
wallet, and the origin accepts it. The issuer answers one request only, one store records all nonces, and
no failure is left on the count. All parties read one clock, which stands still but for that step.
-/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Visit
open Final hiding Bytes
open machine Impl Impl.Tok Engine

/-- The client's settings, MAC key, list of keys and cell, the origin with its name, the extensions that the issuer allows, and the times of the
refill and of the visits. -/
structure Scene where
  cfg : accept.Config
  secret : Array U8 32#usize
  list : V
  cell : U8
  site : origin.Origin
  host : Str
  allowed : Slice V
  (now later : U64)

def Scene.after (z : Scene) : Scene := { z with now := z.later }

-- The client calls the OPRF through `I`, the servers through `J`.
variable {T K St Sk' E' T' K' St' Sk E : Type} (I : sylvanite_core.scheme.Scheme T K St Sk' E')
  (J : sylvanite_core.scheme.Scheme T' K' St' Sk E) [sylvanite_core.Hasher] (z : Scene)
  (sk : Sk) (ek : E) (pk : V)

def one {α} (x : α) : Slice α := .from [x] (by scalar_tac)

/-- The issuer holds the origin's list of keys. It reads the form from the media type, and both sides bound the
bodies that they read. -/
noncomputable def issue (form : U8) (body : V) (limit : Usize) : PMF Event :=
  match (val (kind.request_media form)).bind fun m => val (issuer.limit m.deref) with
  | some (.Ok (form, most)) =>
    match val (issuer.plan z.site.keys.deref z.allowed form body.deref z.now), val (kind.response_media form) with
    | some (.Ok p), some media => PMF.pure <|
        (val (serve.answer J (one sk) p)).elim (.Failed .Network) fun r =>
          if body.length ≤ most.val ∧ r.2.length ≤ limit.val then .Reply r.1 media r.2 else .Failed .Network
    | _, _ => PMF.pure (.Failed .Network)
  | _ => PMF.pure (.Failed .Network)

/-- Where the public key is served. -/
def Scene.Serves (url : Bytes) : Prop := ∃ e ∈ z.site.keys.val, url =
  bytesV (if z.cfg.key_base.val ≠ [] then z.cfg.key_base else z.cfg.base).val ++
    (ascii "/.well-known/sylvanite/" ++ hex (bytesV e.key.val))

open Classical in
/-- The store and the network. The issuer answers at any address; `UrlOk` (Client.lean) says where requests go. -/
noncomputable def host (recs : U8 → V) : Action → PMF (Event × (U8 → V))
  | .Read r => PMF.pure (.Bytes (recs r), recs)
  | .Swap r old new => PMF.pure (if recs r = old then (.Flag true, Function.update recs r new) else (.Flag false, recs))
  | .List => PMF.pure (.Bytes z.list, recs)
  | .Get url limit =>
    PMF.pure (if z.Serves (bytesV url.val) ∧ pk.length ≤ limit.val then .Bytes pk else .Failed .Network, recs)
  | .Post _ form body limit => (issue J z sk form body limit).map (·, recs)
  | _ => PMF.pure (.Failed .Network, recs)

/-- The origin admits the value and the store records its nonce. The result is the store after that. -/
noncomputable def accepts (st : Store) (h : V) : Option Store :=
  match val (serve.admit J z.site (one ek) h.deref z.now) with
  | some (.Ok c) => match st.insert c.nonce c.expires z.now [] with
    | some (.Ok _, st') => some st'
    | _ => none
  | _ => none

def isPost : Action → Bool
  | .Post .. => true
  | _ => false

/-- The loop of the untranslated code, for at most `n` steps. `next` follows the value shown, or `none` after a refill. The flag is up until the first request;
a second request is a failure. -/
noncomputable def run (next : Option V → Bool → (U8 → V) → PMF Bool) :
    Bool → ℕ → Result (Action × engine.Client K St) → (U8 → V) → PMF Bool
  | _, 0, _, _ => PMF.pure false
  | first, n + 1, r, recs => match val r with
    | none => PMF.pure false
    | some (a, c) => match a, val (engine.coins I c a) with
      | .Header h, _ => next (some h) first recs
      | .Count _, _ => next none first recs
      | _, some (some m) => (draw m).bind fun x => run next first n (engine.inner I c a (some x) z.now) recs
      | _, some none => if isPost a && !first then PMF.pure false else
        (host J z sk pk recs a).bind fun o => run next (first && !isPost a) n (engine.resume c o.1 z.now) o.2
      | _, none => PMF.pure false

/-- One visit by a new client object. -/
noncomputable def visit (next : Option V → Bool → (U8 → V) → PMF Bool) (first : Bool) (recs : U8 → V) : PMF Bool :=
  match val (origin.offer z.site z.now), val (engine.new I z.cfg z.secret) with
  | some (.Ok x), some (.Ok c) => (val (auth.write_offer x)).elim (PMF.pure false) fun field =>
      run I J z sk pk next first 20 (engine.begin c SHOW field.deref z.host z.now) recs
  | _, _ => PMF.pure false

/-- `true` if `n` visits in a row each end with a token that is accepted, and the count of failures is then empty. -/
noncomputable def shows : ℕ → Store → Bool → (U8 → V) → PMF Bool
  | 0, _, _, recs => PMF.pure ((val (record.read_times (recs 3#u8).deref)).join.map (·.length) = some 0)
  | n + 1, st, first, recs => visit I J z sk pk
      (fun h first recs => (h.bind (accepts J z ek st)).elim (PMF.pure false) fun st => shows n st first recs) first recs

/-- A refill by a new client object, and then `n` visits. -/
noncomputable def visits (n : ℕ) (st : Store) (first : Bool) (recs : U8 → V) : PMF Bool :=
  match val (engine.new I z.cfg z.secret) with
  | some (.Ok c) => run I J z sk pk (fun h first recs => h.elim (shows I J z.after sk ek pk n st first recs) fun _ => PMF.pure false)
      first 20 (engine.begin c REFILL (one z.cell) z.host z.now) recs
  | _ => PMF.pure false

/-- The extensions that the origin asks for. -/
def Scene.ext : Bytes := if z.site.kind.tagged then (z.site.extensions.val.map (bytesV ·.val)).headD [] else []

/-- The settings agree: one type, one key `ref` that is current in the list at the start `b` of the period and lasts through the next, a cell for the origin's
origin_info and extensions, no redemption context, extensions that the issuer allows, and one request. -/
structure Agree (k : Kind) (ref : Bytes) : Prop where
  client : accept.config_ok z.cfg = .ok true ∧ kindV z.cfg.kind = k
  site : origin.origin_ok z.site = .ok true ∧ kindV z.site.kind = k ∧ z.site.period = 0#u64
  key : ∃ d e url, ∃ b : U64, b.val = z.now.val - z.now.val % z.cfg.period.val ∧ b.val + z.cfg.period.val ≤ z.later.val ∧
    z.later.val < b.val + 2 * z.cfg.period.val ∧ b.val + 2 * z.cfg.period.val ≤ e.not_after.val ∧
    b.val + 3 * z.cfg.period.val < 2 ^ 64 ∧
    z.list.length ≤ 65536 ∧ machine.list z.cfg z.list.deref z.now = .ok (.Ok d) ∧ directory.current d z.cfg.kind.value b = .ok (some e) ∧
    z.site.keys.val = [e] ∧ bytesV e.key.val = ref ∧ accept.request_url z.cfg d.listed.uri.deref = .ok (.Ok url)
  names : z.site.issuer = z.cfg.issuer ∧ message.allows_origin z.site.origin_info.deref z.host = .ok true ∧
    (∃ h, message.bare z.host = .ok h ∧ h.val ≠ []) ∧ ∀ l ∈ z.cfg.origins, bv z.host ∈ l.val.map (bytesV ·.val)
  cell : ∃ y, z.cfg.cells.val[z.cell.val]? = some y ∧ y.info = z.site.origin_info ∧ bytesV y.extensions.val = z.ext
  ext : k.tagged → z.ext ∈ z.allowed.val.map (bytesV ·.val) ∧ z.site.extensions.val ≠ []
  asks : 0 < z.cfg.failures.val ∧ (1 < k.outputs ∨ z.cfg.batch.val = 1)

/-- The OPRF inputs for fresh nonces. -/
noncomputable def Scene.inputs (k : Kind) (ref : Bytes) : PMF (List Bytes) :=
  (PMF.uniformOfFintype (Fin (32 * k.outputs) → Byte)).map fun x => (List.range k.outputs).map fun i =>
    Token.input ⟨k.value, ((List.ofFn x).drop (32 * i)).take 32,
      sha256 (Challenge.enc ⟨k.value, bytesV z.site.issuer.val, [], bytesV z.site.origin_info.val⟩), sha256 ref, []⟩

/-- The lengths that the calls keep. -/
structure Sized (code : U8) (k : Kind) : Prop where
  key : ∀ ref c, I.validate code pk.deref ref = .ok (.Ok c) →
    pk.length ≤ k.maxPublicKey ∧ ∃ s, I.shorten code pk.deref = .ok (.Ok s) ∧ s.length ≤ k.maxPublicKey
  request : ∀ r info y, J.blind_evaluate sk r info = .ok (.Ok y) →
    k.minRequest ≤ r.length ∧ r.length ≤ k.maxRequest ∧ y.length = k.response

end Sylvanite.Tok.Visit
