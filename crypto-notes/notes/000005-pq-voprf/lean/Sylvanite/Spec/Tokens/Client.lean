import Sylvanite.Spec.Tokens.Code
import Sylvanite.Spec.Tokens.Text
import Sylvanite.Spec.Tokens.Sha256
import Sylvanite.Spec.Math.Tokens.Message
import Sylvanite.Gen.Tokens.Machine
/-!
Runs of one client object of code/tokens/src/machine.rs under any events: whatever the store, the network, the
clock and the OPRF answer.
-/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Tok.Runs
open machine Impl Impl.Tok

/-- An operation may start at any time; the one under way is then abandoned. -/
inductive Move
  | begin (op : U8) (field origin : Str) (now : U64)
  | got (ev : Event)

/-- A client object with what has happened to it. Lists are newest first. -/
structure Run where
  mem : Memory
  pos : At := .Idle
  /-- The last action. -/
  act : Action := .Count 0#usize
  /-- The arguments of the operation. -/
  op : U8 := 3#u8
  now : U64 := 0#u64
  (field origin : Str := Slice.new _)
  /-- The earlier actions of this operation with their events. -/
  cur : List (Action × Event) := []
  /-- All earlier actions, with their events if they got one. -/
  hist : List (Action × Option Event) := []

/-- `none` is a panic. -/
noncomputable def Run.move (c : accept.Config) (o : Run) : Move → Option Run
  | .begin op field origin now => (val (start c o.mem op field origin now)).map fun x =>
      ⟨x.2, x.1.1, x.1.2, op, now, field, origin, [], (o.act, none) :: o.hist⟩
  | .got ev => (val (step c o.mem o.pos ev)).map fun x =>
      { o with mem := x.2, pos := x.1.1, act := x.1.2, cur := (o.act, ev) :: o.cur, hist := (o.act, some ev) :: o.hist }

/-- The runs of an object whose configuration was accepted. -/
inductive Reach (c : accept.Config) : Run → Prop
  | init {m} : accept.config_ok c = .ok true → memory = .ok m → Reach c { mem := m }
  | move {o o'} (mv) : Reach c o → o.move c mv = some o' → Reach c o'

def NoPanic : Prop := ∀ c o mv, Reach c o → (o.move c mv).isSome

/-! ### Vocabulary -/

abbrev str (v : alloc.vec.Vec U8) : Bytes := bytesV v.val

/-- The list that this operation was given and that `machine::list` accepted; `Listed` says what that test is. -/
def Uses (c : accept.Config) (o : Run) (d : directory.Consistent) : Prop :=
  ∃ text, (.List, .Bytes text) ∈ o.cur ∧ machine.list c text.deref o.now = .ok (.Ok d)

/-- The start of the period, and the end of the next one. -/
def begun (c : accept.Config) (o : Run) : ℕ := o.now.val - o.now.val % c.period.val
def till (c : accept.Config) (o : Run) : ℕ := min (begun c o + 2 * c.period.val) (2 ^ 64 - 1)

/-- `e` is the key that the list of this operation selects for the start of the period (`Keys.Selection`). It is well formed,
has the configured type and lasts to the end of the next period. -/
def Current (c : accept.Config) (o : Run) (d : directory.Consistent) (e : directory.Entry) : Prop :=
  Uses c o d ∧ (∃ t : U64, t.val = begun c o ∧ directory.current d c.kind.value t = .ok (some e)) ∧ till c o ≤ e.not_after.val ∧ (entryV e).WF ∧ e.kind = c.kind.value

/-- The conditions of SPEC 11.4 on a challenge from `origin` that the cell `y` answers. -/
structure Acceptable (c : accept.Config) (origin : Str) (x : auth.Offer) (y : accept.Cell) : Prop where
  origins : ∀ l ∈ c.origins, bytesV origin.val ∈ l.val.map str
  kind : x.challenge.kind = c.kind.value
  issuer : x.challenge.issuer = c.issuer
  cell : y ∈ c.cells.val ∧ x.challenge.origin_info = y.info
  info : message.allows_origin y.info.deref origin = .ok true
  context : x.challenge.context.val = []
  ext : c.kind.tagged → x.extensions.val = [] ∨ x.extensions = y.extensions
  named : ∃ host, message.bare origin = .ok host ∧ host.val ≠ []

/-- The operation is for cell `i`: the first cell that answers the first acceptable challenge, or the one to refill. -/
def For (c : accept.Config) (o : Run) (i : ℕ) (y : accept.Cell) : Prop :=
  c.cells.val[i]? = some y ∧ (o.op = 1#u8 ∧ o.field.val.map (·.val) = [i] ∨ o.op = 0#u8 ∧
    ∃ offers pre x post, auth.read_offers o.field = .ok offers ∧ offers.val = pre ++ x :: post ∧
      Acceptable c o.origin x y ∧ (∀ z ∈ c.cells.val.take i, ¬ Acceptable c o.origin x z) ∧
      ∀ x' ∈ pre, ∀ z, ¬ Acceptable c o.origin x' z)

/-- The digest and the extensions are those of that cell. -/
def Chose (c : accept.Config) (o : Run) (digest ext : Bytes) : Prop :=
  ∃ i y, For c o i y ∧ ext = str y.extensions ∧
    digest = sha256 (Challenge.enc ⟨c.kind.value.val, str c.issuer, [], str y.info⟩)

/-- The token key of the last Validate or Load, if it succeeded. -/
def held : List (Action × Option Event) → Option Bytes
  | [] => none
  | (.Validate k _, some (.Bytes _)) :: _ | (.Validate k _, some (.Flag true)) :: _ => some (str k)
  | (.Load k _, some (.Bytes _)) :: _ | (.Load k _, some (.Flag true)) :: _ => some (str k)
  | (.Validate .., _) :: _ | (.Load .., _) :: _ => none
  | _ :: r => held r

/-- The times of the last day; those more than an hour ahead count as now. -/
def lastDay (l : List ℕ) (now : ℕ) : List ℕ :=
  (l.map fun t => if t - now ≤ 3600 then t else now).filter fun t => now - t < 86400

/-- The operation found fewer than `failures` sessions of the last day in the record, and added its own. -/
def Counted (c : accept.Config) (o : Run) : Prop :=
  ∃ old new t t', (.Swap 3#u8 old new, .Flag true) ∈ o.cur ∧ record.read_times old.deref = .ok (some t) ∧
    record.read_times new.deref = .ok (some t') ∧ (lastDay (t.val.map (·.val)) o.now.val).length < c.failures.val ∧
    t'.val.map (·.val) = lastDay (t.val.map (·.val)) o.now.val ++ [o.now.val]

def isBlind : Action → Bool | .Blind .. => true | _ => false
def isPost : Action → Bool | .Post .. => true | _ => false
def isFinalize : Action → Bool | .Finalize _ => true | _ => false
def isRandom : Action → Bool | .Random _ => true | _ => false

def Run.count (o : Run) (p : Action → Bool) : ℕ := o.cur.countP fun x => p x.1

/-- A Blind or Finalize that did not give what was asked. -/
def Failure (c : accept.Config) : Action × Event → Prop
  | (.Blind .., ev) => ¬ ∃ b, ev = .Bytes b ∧ b.length ≤ c.kind.max_request.val
  | (.Finalize _, ev) => ¬ ∃ l, ev = .Outputs l ∧ l.length = c.kind.outputs.val
  | _ => False

/-- The inputs and results of Blind and the outputs of Finalize in this operation, oldest first. -/
def inputs : List (Action × Event) → List Bytes
  | [] => []
  | (.Blind xs _, _) :: l => inputs l ++ xs.val.map str
  | _ :: l => inputs l
def results : List (Action × Event) → List Bytes
  | [] => []
  | (.Blind .., .Bytes b) :: l => results l ++ [str b]
  | _ :: l => results l
def outputs : List (Action × Event) → List Bytes
  | [] => []
  | (.Finalize _, .Outputs ys) :: l => outputs l ++ ys.val.map (bytesV ·.val)
  | _ :: l => outputs l

/-- The input of a token of the configured type for this challenge and key. -/
def Input (c : accept.Config) (digest : Bytes) (e : directory.Entry) (x : Bytes) : Prop :=
  ∃ nonce, nonce.length = 32 ∧ x = Token.input ⟨c.kind.value.val, nonce, digest, sha256 (str e.key), []⟩

/-! ### Statements -/

/-- Blind runs under the current key, which the last Validate or Load accepted, for the challenge and extensions of the
operation's cell (`Chose`) and after the failure count went up. All requests of an operation have one type, key, challenge and tag. -/
def BlindOk : Prop := ∀ c o xs tag, Reach c o → o.act = .Blind xs tag →
  ∃ d e digest, Current c o d e ∧ held o.hist = some (str e.key) ∧ Chose c o digest (str tag) ∧ Counted c o ∧
    ∀ xs' tag', .Blind xs' tag' ∈ o.act :: o.cur.map Prod.fst → tag' = tag ∧ ∀ x ∈ xs'.val, Input c digest e (str x)

/-- No Post or Blind follows a Post or a Finalize. A Finalize follows a Post, and there are no more Finalize calls than Blind
calls. A failed Blind or Finalize ends the operation with an error. -/
def OneTry : Prop := ∀ c o, Reach c o →
  (isPost o.act ∨ isBlind o.act → o.count isPost = 0 ∧ o.count isFinalize = 0) ∧
  (isFinalize o.act → o.count isPost ≠ 0 ∧ o.count isFinalize < o.count isBlind) ∧
  ((∃ x ∈ o.cur, Failure c x) → ∃ e, o.act = .Fail e)

/-- A Post follows a Blind. Its body holds the results of the Blinds of this operation and nothing else, as requests under the
current key with the extensions of the cell: one request, or a generic batch. -/
def PostOk : Prop := ∀ c o u f b l, Reach c o → o.act = .Post u f b l →
  o.count isBlind ≠ 0 ∧ ∃ d e digest ext, Current c o d e ∧ Chose c o digest ext ∧
    let rs := (results o.cur).map fun x => Request.enc ⟨kindV c.kind, (sha256 (str e.key)).getD 31 0, x, ext⟩
    str b = if 1 < o.count isBlind then encRequests rs else rs.headD []

/-- Requests go to the configured URL or under the issuer's base; keys come from the configured base. -/
def UrlOk : Prop := ∀ c o, Reach c o →
  (∀ u f b l, o.act = .Post u f b l →
    if c.request_url.val ≠ [] then u = c.request_url else str c.base ++ ascii "/" <+: str u) ∧
  ∀ u l, o.act = .Get u l → ∃ d e, Current c o d e ∧ str u = (if c.key_base.val ≠ [] then str c.key_base else str c.base) ++
    (ascii "/.well-known/sylvanite/" ++ hex (str e.key))

/-- A stored token of the configured type that, by the time stored with it, has not ended. -/
def Live (c : accept.Config) (now : U64) (y : record.Held) : Prop := y.token.kind = c.kind.value ∧ now < y.ends

open Classical in
/-- The token is the oldest live one of an earlier period in the wallet for its challenge and extensions, and the other live ones have
replaced the wallet. -/
def Taken (c : accept.Config) (o : Run) (t : Token) (ext : Bytes) : Prop :=
  ∃ old new w w' a x b, (.Read 2#u8, .Bytes old) ∈ o.cur ∧ (.Swap 2#u8 old new, .Flag true) ∈ o.cur ∧
    record.read_wallet old.deref = .ok (some w) ∧ record.read_wallet new.deref = .ok (some w') ∧
    w.held.val = a ++ x :: b ∧ w'.held.val = (a ++ b).filter (Live c o.now ·) ∧ Live c o.now x ∧ x.ends.val < till c o ∧ tokenV x.token = t ∧
    str x.extensions = ext ∧ ∀ y ∈ a, ¬ (Live c o.now y ∧ y.ends.val < till c o ∧ bytesV y.token.digest.val = t.digest ∧ str y.extensions = ext)

def OnWallet (a : Action) : Prop := a = .Read 2#u8 ∨ ∃ old new, a = .Swap 2#u8 old new

/-- A token shown has the configured type, answers an acceptable challenge and was taken from the wallet, with no
other action. -/
def ShowOk : Prop := ∀ c o h, Reach c o → o.act = .Header h →
  o.op = 0#u8 ∧ ∃ t ext, str h = headerOf t ext ∧ t.WF ∧ t.kind = c.kind.value.val ∧ Chose c o t.digest ext ∧
    (∀ x ∈ o.cur, OnWallet x.1) ∧ Taken c o t ext

/-- The test of the site in `Acceptable`: origin_info is empty or lists it. -/
def SiteRule : Prop := ∀ info site : Str, info.length < 2 ^ 16 →
  ∃ b, message.allows_origin info site = .ok b ∧ (b = true ↔ AllowsOrigin (bytesV info.val) (bytesV site.val))

/-- Only a refill touches anything but the wallet, and it leaves the wallet alone until the Post. -/
def Silent : Prop := ∀ c o, Reach c o →
  (o.op ≠ 1#u8 → OnWallet o.act ∨ (∃ h, o.act = .Header h) ∨ (∃ n, o.act = .Count n) ∨ ∃ e, o.act = .Fail e) ∧
  (o.op = 1#u8 → OnWallet o.act → o.count isPost ≠ 0)

/-- An object reads the wallet for one challenge only. -/
def OncePerVisit : Prop := (∀ c o mv o', Reach c o → o.move c mv = some o' → o.mem.shown → o'.mem.shown) ∧
  ∀ c o field origin now o', Reach c o → o.move c (.begin 0#u8 field origin now) = some o' →
    if o.mem.shown then ∃ e, o'.act = .Fail e else o'.act = .Read 2#u8 → o'.mem.shown

/-- Keys are touched and requests made only after the record 0 has noted this period for the cell, which it had not. -/
def OncePerPeriod : Prop := ∀ c o, Reach c o → o.op = 1#u8 → isBlind o.act ∨ isPost o.act ∨ (∃ u l, o.act = .Get u l) →
  ∃ i y old new t t', For c o i y ∧ (.Swap 0#u8 old new, .Flag true) ∈ o.cur ∧ record.read_times old.deref = .ok (some t) ∧
    record.read_times new.deref = .ok (some t') ∧
    let n := min (begun c o + 1) (2 ^ 64 - 1)
    (t.val.map (·.val))[i]? ≠ some n ∧
      t'.val.map (·.val) = (List.range c.cells.length).map fun j => if j = i then n else (t.val.map (·.val)).getD j 0

/-- The URL of a Post is a function of the configuration and the directory. -/
def PostUrl : Prop := ∀ c o u f b l, Reach c o → o.act = .Post u f b l →
  ∃ d, Uses c o d ∧ accept.request_url c d.listed.uri.deref = .ok (.Ok u)

def parts (x : record.Held) : Bytes × Bytes × Bytes × ℕ :=
  ((tokenV x.token).input, bytesV x.token.auth.val, str x.extensions, x.ends.val)

open Classical in
/-- After a session its tokens, which end with the next period, replace those of the cell for that period; ended tokens go, and
beyond 1024 the oldest. -/
def WalletOk : Prop := ∀ c o old new, Reach c o → o.act = .Swap 2#u8 old new → o.op = 1#u8 →
  ∃ w w' d e digest tag, Current c o d e ∧ (∀ x ∈ inputs o.cur, Input c digest e x) ∧ (.Read 2#u8, .Bytes old) ∈ o.cur ∧
    record.read_wallet old.deref = .ok (some w) ∧ record.read_wallet new.deref = .ok (some w') ∧
    Chose c o digest tag ∧ w'.version.val = w.version.val + 1 ∧
    let all := (w.held.val.filter fun y => Live c o.now y ∧ ¬ (till c o ≤ y.ends.val ∧ bytesV y.token.digest.val = digest ∧ str y.extensions = tag)).map
      parts ++ List.zipWith (·, ·, tag, till c o) (inputs o.cur) (outputs o.cur)
    w'.held.val.map parts = all.drop (all.length - 1024)

end Sylvanite.Tok.Runs
