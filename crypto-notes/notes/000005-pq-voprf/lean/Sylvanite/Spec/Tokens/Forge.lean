import Sylvanite.Spec.Final.Server
import Sylvanite.Spec.Tokens.Disk
import Sylvanite.Spec.Tokens.Sha256
import Sylvanite.Gen.Tokens.Auth
import Sylvanite.Gen.Tokens.Issuer
import Sylvanite.Gen.Tokens.Origin
/-!
One-more unforgeability of tokens with double-spend prevention and metadata binding (RFC 9576, section 3.5), played
by the Rust issuer, origin and store. The adversary is all clients and the network. For each call it also chooses
the clock, the server's configuration and the disk's failures, and it restarts stores and corrupts keys.
Assumed: each store has one writer at a time, and a kid occurs in one directory entry only, ever (SPEC 11). The
quota is any rule that grants or refuses the charge.
-/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok
open Final hiding Bytes
open Final.Model Impl Impl.Tok

inductive FQ
  /-- Any call of the OPRF servers but `eval`: new keys, corruption, honest clients' sessions, and the authenticator
  for an input, as when an honest client shows its token. -/
  | srv (q : Srv)
  /-- A POST to the issuer. `other` holds the answers for requests under keys that are not the game's, `broken` names
  the evaluations that this machine then loses, and `grant` is the quota's verdict. -/
  | issue (keys : Slice directory.Entry) (allowed : Slice (alloc.vec.Vec U8)) (form : U8) (body : Str) (now : U64)
      (other : ℕ → Option Bytes) (broken : ℕ → Bool) (grant : Bool)
  /-- An Authorization value sent to an origin. `other` is the verdict if the key is not the game's. -/
  | redeem (o : origin.Origin) (field : Str) (now : U64) (faults : List Fault) (other : Bool)
  | restart (store : ℕ) (how : Restart)

abbrev FQ.Ans (Leak : Type) : FQ → Type
  | .srv q => Option (q.Ans Leak)
  | .issue .. => List Leak × ℕ × Bytes
  | .redeem .. => List Leak × Option error.TokenError
  | .restart .. => Unit

/-- An accepted token: the store, the game's key, the extensions, the OPRF input, the authenticator,
the key's not-after time at the origin, and the time until which the nonce is kept. -/
structure Redeemed where
  (home key : ℕ)
  (ext input auth : Bytes)
  (na expires : ℕ)

structure Ledger where
  book : Book := {}
  /-- The references of the game's keys. -/
  refs : List (Option Bytes) := []
  stores : ℕ → Store := fun _ => Store.empty
  /-- Newest first. -/
  redeemed : List Redeemed := []
  /-- The tokens charged to quotas, and the extensions that the issuer has allowed. -/
  charged : ℕ := 0
  allowed : List Bytes := []
  /-- The challenges in force when tokens were accepted. -/
  challenges : List Bytes := []
  panicked : Bool := false

variable [sylvanite_core.Hasher]

/-- The challenges that an origin accepts now. -/
def inForce (o : origin.Origin) (now : U64) : List Bytes :=
  [0#u64, 1#u64].filterMap fun back => (val (origin.challenge_at o now back)).map fun c => (challengeV c.1).enc

/-- The game's key that an entry names. -/
def Ledger.owner (s : Ledger) (k : Kind) (e : directory.Entry) : Option ℕ :=
  if e.kind.val = k.value then s.refs.idxOf? (some (bytesV e.key.val)) else none

variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}

/-- A call of the OPRF servers, entered in the book that counts answered requests. -/
def ask (q : Srv) (s : Ledger) : M.Adv Srv (Srv.Ans Leak) (q.Ans Leak × Ledger) :=
  (fun r => (r.1, { s with book := r.2 })) <$> S.noted q s.book

def toAnswer (broken : Bool) (r : Option Bytes) : issuer.Answer :=
  if broken then .Broken else r.elim .Refused fun b => (toVec b).elim .Broken .Done

/-- The issuer's loop: one answer for each request, by BlindEvaluate under the key that the plan names. -/
def answers (k : Kind) (keys : Slice directory.Entry) (other : ℕ → Option Bytes) (broken : ℕ → Bool) :
    List (message.Request × Option Usize) → Ledger → M.Adv Srv (Srv.Ans Leak) (List Leak × List issuer.Answer × Ledger)
  | [], s => pure ([], [], s)
  | (r, i) :: rest, s => do
    let (a, s) ← match (i.bind (keys.val[·.val]?)).bind (s.owner k) with
      | some i => ask S (.eval i (bytesV r.extensions.val) (bytesV r.blinded.val)) s
      | none => pure (([], other rest.length), s)
    let (l, an, s) ← answers k keys other broken rest s
    pure (a.1 ++ l, toAnswer (broken rest.length) a.2 :: an, s)

/-- The origin's comparison of the authenticator, under the game's key `i` if there is one. -/
def verdict (i : Option ℕ) (c : origin.Claim) (other : Bool) (s : Ledger) :
    M.Adv Srv (Srv.Ans Leak) ((List Leak × Bool) × Ledger) :=
  match i with
  | some i => ask S (.check i (bytesV c.info.val) (bytesV c.input.val) (bytesV c.auth.val)) s
  | none => pure (([], other), s)

/-- The origin's checks on an Authorization value; `none` is a panic. -/
def claim (o : origin.Origin) (field : Str) (now : U64) : Option (core.result.Result origin.Claim error.TokenError) :=
  (val (auth.read_credential field)).bind fun
    | .Ok c => val (origin.check o c now)
    | .Err e => some (.Err e)

/-- The servers for tokens of type `k`. Origins with the same type, issuer name and origin_info share the store
that `home` names. -/
noncomputable def tokenServers (k : Kind) (home : ℕ × Bytes × Bytes → ℕ) :
    ∀ q : FQ, Ledger → M.Adv Srv (Srv.Ans Leak) (q.Ans Leak × Ledger)
  | .srv (.eval ..), s => pure (none, s)
  | .srv (.key src), s =>
      (fun (r, s) => (some r, { s with refs := s.refs ++ [r.2.map Prod.snd] })) <$> ask S (.key src) s
  | .srv q, s => Prod.map some id <$> ask S q s
  | .issue keys allowed form body now other broken grant, s =>
    if val (issuer.keys_ok keys) ≠ some true then
      pure (([], 500, []), { s with panicked := s.panicked || (val (issuer.keys_ok keys)).isNone }) else
    match val (issuer.plan keys allowed form body now) with
    | none => pure (([], 0, []), { s with panicked := true })
    | some (.Err status) => pure (([], status.val, []), s)
    | some (.Ok p) => if !grant then pure (([], 429, []), s) else do
      let s := { s with charged := s.charged + p.charge.val, allowed := allowed.val.map (bytesV ·.val) ++ s.allowed }
      let (l, an, s) ← answers S k keys other broken (p.requests.val.zip p.keys.val) s
      match (toSlice an).bind fun an => val (issuer.reply p an) with
      | some (status, body) => pure ((l, status.val, bytesV body.val), s)
      | none => pure ((l, 0, []), { s with panicked := true })
  | .redeem o field now faults other, s =>
    if val (origin.origin_ok o) ≠ some true ∨ kindV o.kind ∉ kinds then
      pure (([], some .Malformed), { s with panicked := s.panicked || (val (origin.origin_ok o)).isNone }) else
    match claim o field now with
    | none => pure (([], none), { s with panicked := true })
    | some (.Err e) => pure (([], some e), s)
    | some (.Ok c) => do
      let e := o.keys.val[c.key.val]?
      let ((l, good), s) ← verdict S (e.bind (s.owner k)) c other s
      if !good then pure ((l, some .Forged), s) else
      let h := home (o.kind.value.val, bytesV o.issuer.val, bytesV o.origin_info.val)
      match (s.stores h).insert c.nonce c.expires now faults with
      | none => pure ((l, none), { s with panicked := true })
      | some (.Err x, st) => pure ((l, some x), { s with stores := Function.update s.stores h st })
      | some (.Ok _, st) => pure ((l, none), { s with
          stores := Function.update s.stores h st
          redeemed := (e.bind fun e => (s.owner k e).map (⟨h, ·, bytesV c.info.val, bytesV c.input.val,
            bytesV c.auth.val, e.not_after.val, c.expires.val⟩)).toList ++ s.redeemed
          challenges := inForce o now ++ s.challenges })
  | .restart h how, s => pure ((), match (s.stores h).restart how with
      | some st => { s with stores := Function.update s.stores h st }
      | none => { s with panicked := true })

/-- One token is accepted twice, unless at one store, the second time for a period that ends after the not-after
time which its key had the first time. -/
def Ledger.Twice (s : Ledger) : Prop := ¬ s.redeemed.Pairwise fun later earlier =>
  (later.key, later.input) = (earlier.key, earlier.input) → later.home = earlier.home ∧ earlier.na < later.expires

/-- The accepted tokens whose key is not corrupt and whose authenticator was not given away, without repeats. -/
def Ledger.honest (s : Ledger) : List Redeemed :=
  (s.redeemed.filter fun r => r.key ∉ s.book.corrupt ∧ (r.key, r.ext, r.input) ∉ s.book.given).pwFilter
    fun r r' => (r.key, r.ext, r.input) ≠ (r'.key, r'.ext, r'.input)

/-- More tokens accepted under a key and extensions than the distinct requests answered under them allow, or more
in all than were charged, or, if the type has tags, one with extensions that the issuer never allowed. -/
def Ledger.Over (s : Ledger) (k : Kind) : Prop :=
  (∃ i ext, s.book.cnt i ext * k.outputs < s.honest.countP fun r => r.key = i ∧ r.ext = ext) ∨
    s.charged < s.honest.length ∨ ∃ r ∈ s.honest, k.tagged ∧ r.ext ∉ s.allowed

/-- The ledger at the end of the game. -/
noncomputable def ledger (k : Kind) (home : ℕ × Bytes × Bytes → ℕ) (A : M.Adv FQ (FQ.Ans Leak) Unit) : PMF Ledger :=
  S.real (Prod.snd <$> wrap (tokenServers S k home) A {})

noncomputable def forgeAdv (k : Kind) (home : ℕ × Bytes × Bytes → ℕ) (A : M.Adv FQ (FQ.Ans Leak) Unit) : ℝ≥0∞ :=
  Pr (ledger S k home A) fun s => s.panicked ∨ s.Over k

/-- Collision resistance of SHA-256: the probability that the two strings differ and have one digest. -/
noncomputable def collAdv (p : PMF (Bytes × Bytes)) : ℝ≥0∞ := Pr p fun x => x.1 ≠ x.2 ∧ sha256 x.1 = sha256 x.2

/-!
### What the reductions read from the ledger: the honest tokens under a key, a forgery and a collision, and what each call costs them
-/

/-- Input and authenticator of the honest tokens under a key and extensions. -/
def Ledger.under (s : Ledger) (i : ℕ) (ext : Bytes) : List (Bytes × Bytes) :=
  (s.honest.filter fun r => r.key = i ∧ r.ext = ext).map fun r => (r.input, r.auth)

def Ledger.forgery (s : Ledger) (n : ℕ) : Scheme.Forgery :=
  match s.honest.find? fun r => s.book.cnt r.key r.ext * n < (s.under r.key r.ext).length with
  | some r => (r.key, r.ext, (s.under r.key r.ext).take (s.book.cnt r.key r.ext * n + 1))
  | none => (0, [], [])

def Ledger.collision (s : Ledger) : Bytes × Bytes :=
  ((s.challenges.product s.challenges).find? fun x => x.1 ≠ x.2 ∧ sha256 x.1 = sha256 x.2).getD ([], [])

/-- What a call costs the reductions, if a blind evaluation weighs at most `a` and a check at most `b`. -/
def FQ.weight (w : Srv → ℕ) (a b : ℕ) : FQ → ℕ
  | .srv q => w q
  | .issue .. => 16 * a
  | .redeem .. => b
  | .restart .. => 0

end Sylvanite.Tok
