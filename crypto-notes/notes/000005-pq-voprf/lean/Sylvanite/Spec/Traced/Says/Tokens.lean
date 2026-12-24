import Sylvanite.Spec.Traced.Says.Scheme
import Sylvanite.Spec.Traced.TokensDesk
/-!
What the calls of code/tokens declassify. A term `pubs (g.tr ..)` is what a function `g` declassifies of public arguments.
-/
open Aeneas.Std sylvanite_tokens sylvanite_core.Shipped
namespace Sylvanite.Leak.Says.Tokens
open Of.sylvanite_tokens Leak.Tokens Plain
noncomputable section

/-- One comparison of the tag with the whole MAC. -/
def check (k : Array U8 32#usize) (m tag : Slice U8) := given (mac.mac k m) fun t => differ t.val tag.val

/-- Whether the last two characters are padding, and whether the string is refused. -/
def decode (s : Slice U8) : Pubs :=
  let pad (i : ℕ) : Bool := s.val[s.length - i]! = 61#u8
  (if s.length < 4 then [] else [[(pad 2).toNat]] ++ if pad 2 then [] else [[(pad 1).toNat]]) ++
    given (b64.decode s) fun r => if s.length % 4 = 0 then [[r.isNone.toNat]] else []

/-- Whether the token's digest is that of the current challenge, and if not, that of the one before. -/
def openEnd (o : origin.Origin) (digest : Array U8 32#usize) (now : U64) :=
  let challenge (back : U64) (w : Array U8 32#usize → Pubs) :=
    given (origin.challenge_at o now back) fun x => given (message.challenge_digest x.1) w
  challenge 0#u64 fun d => differ d.val digest.val ++
    if d.val = digest.val then [] else challenge 1#u64 fun d => differ d.val digest.val

def originCheck (o : origin.Origin) (c : auth.Credential) (now : U64) :=
  if c.token.kind != o.kind.value then [] else
  given (origin.first_named o c.token.key_id now) fun key => if key ≥ o.keys.len then [] else
  given (issuer.extensions_allowed o.kind.tagged o.extensions.deref c.extensions.deref) fun allowed =>
    if allowed then openEnd o c.token.digest now else []

/-- Of a stored token: type, key id, length of the extensions, end, extensions. -/
def held (x : record.Held) : Pubs :=
  [[x.token.kind.val]] ++ whole x.token.key_id.val ++ [[x.extensions.length]] ++ [[x.ends.val]] ++ whole x.extensions.val

/-- The number in the first `n` bytes. -/
def number (b : Slice U8) (n : Usize) := givenSome (message.get_be b n) fun x => [[x.1.val]]
/-- The fields of `held` of up to `n` tokens, until one cannot be read. -/
def partly : ℕ → Slice U8 → Pubs
  | 0, _ => []
  | n + 1, b => number b 2#usize ++ givenSome (message.get_token b) (fun (t, b) => whole t.key_id.val ++ (number b 2#usize ++
      givenSome (message.get_vec b 2#usize) fun (x, b) => number b 8#usize ++ givenSome (message.get_be b 8#usize) fun _ =>
        if x.len ≤ message.MAX_EXTENSIONS then whole x.val else [])) ++
    givenSome (record.get_held b) fun (_, b) => partly n b

/-- Version, count and `held` of each token. If the wallet is damaged, the bytes where these fields are expected,
which can be parts of nonces and authenticators. -/
def readWallet (b : Slice U8) : Pubs :=
  match (Option.ofResult (record.read_wallet b)).join with
  | some w => if b.length = 0 then [] else [[w.version.val], [w.held.length]] ++ w.held.val.flatMap held
  | none => number b 8#usize ++ givenSome (message.get_be b 8#usize) fun (_, b) =>
      number b 2#usize ++ givenSome (record.get_count b record.MAX_HELD) fun (n, b) => partly n.val b

section
open machine
variable (c : accept.Config) (p : Plan) (l : Slice record.Held)

/-- Whether token number `i` matches the cell, if it has the type, has not ended, is `tried` and has the extensions of the cell. -/
def fit (i : Usize) (tried : record.Held → Bool) :=
  if i < l.len then given (l.index_usize i) fun x => given (live c p x) fun b =>
    if b ∧ tried x ∧ x.extensions.val = p.extensions.val then differ x.token.digest.val p.digest.val else []
  else []
def pick := each (fun (found, rest, i) => pick_loop.body c p l found rest i)
  (fun (found, _, i) => fit c p l i fun x => found.isNone ∧ x.ends < p.till) (none, .new _, 0#usize)
def others := each (fun (out, i) => others_loop.body c p l out i)
  (fun (_, i) => fit c p l i fun x => ¬ x.ends < p.till) (.new _, 0#usize)

/-- Reading the wallet, and `w` of its tokens. -/
def wallet (w : Slice record.Held → Pubs) : Event → Pubs
  | .Bytes b => if b.length ≤ 2 ^ 24 then readWallet b.deref ++ givenSome (record.read_wallet b.deref) fun x =>
      if x.version < core.num.U64.MAX then w x.held.deref else [] else []
  | _ => []

def step (a : At) (ev : Event) : Pubs :=
  match a with
  | .DueRead .. | .BeginRead .. | .RefundRead .. => pubs (machine.times.tr ev)
  | .List p .. => givenOk (bytes ev json.MAX_LEN) fun text => pubs (machine.list.tr c text.deref p.now)
  | .Post .. => pubs (machine.responses.tr c ev)
  | .TakeRead p => wallet (pick c p) ev
  | .AddRead p _ => wallet (others c p) ev
  | .ForgetRead => wallet (fun _ => []) ev
  | _ => []

def perform (e : engine.Engine Key State) (a : Action) (coins : Bytes) : Pubs :=
  match a with
  | .Check m tag => check e.secret m.deref tag.deref
  | .Validate r pk => Scheme.validate e.code pk.deref r.deref ++
      givenOk (inst.validate e.code pk.deref r.deref) fun _ => Scheme.shorten e.code pk.deref
  | .Load r short => Scheme.fromShort e.code short.deref r.deref
  | .Blind xs tag => e.key.elim [] fun k => Scheme.blind k tag.deref xs coins.deref
  | .Finalize r => e.key.elim [] fun k => e.states.val[e.next.val]?.elim [] fun s => Scheme.finalize k s r.deref
  | _ => []
end

def new (c : accept.Config) := givenSome (kind.kind c.kind.value) fun k => pubs (accept.config_ok.tr { c with kind := k })
def begin (c : engine.Client Key State) (op : U8) (field site : Slice U8) (now : U64) :=
  pubs (machine.start.tr c.config c.memory op field site now)
def resume (c : engine.Client Key State) (ev : machine.Event) := step c.config c.at ev

def deskOpen (c : accept.Config) (op : U8) := given (desk.roomy c) fun b =>
  if b ∧ (op = machine.SHOW ∨ op = machine.REFILL ∨ op = machine.FORGET) then new c else []
def deskStart (d : desk.Desk Key State) (field : Slice U8) (now : U64) :=
  given (desk.admit d.client.config d.clerk field now) fun x => if x.1 then begin d.client x.2.op field d.site.deref now else []
def deskResume (d : desk.Desk Key State) (ev : machine.Event) (now : U64) :=
  given (desk.heard d.client.config d.clerk ev now) fun x => match x.1 with
    | .Give ev => resume d.client ev
    | _ => []

/-- BlindEvaluate for request number `i`, if it names a key. -/
def one (keys : Slice Secret) (p : issuer.Plan) (i : ℕ) : Pubs :=
  match p.keys.val[i]?.join.bind (keys.val[·.val]?), p.requests.val[i]? with
  | some k, some r => Scheme.blindEvaluate k r.blinded.deref r.extensions.deref
  | _, _ => []
def answer (keys : Slice Secret) (p : issuer.Plan) : Pubs :=
  if p.keys.length = p.requests.length then (List.range p.requests.length).flatMap (one keys p) else []

/-- Parsing the field, the origin's check, and Verify of the authenticator. -/
def admits (o : origin.Origin) (keys : Slice Eval) (field : Slice U8) (now : U64) :=
  pubs (auth.read_credential.tr field) ++ givenOk (auth.read_credential field) fun c =>
    originCheck o c now ++ givenOk (origin.check o c now) fun x =>
      keys.val[x.key.val]?.elim [] fun k => Scheme.verify k x.input.deref x.info.deref x.auth.to_slice

end
end Sylvanite.Leak.Says.Tokens
