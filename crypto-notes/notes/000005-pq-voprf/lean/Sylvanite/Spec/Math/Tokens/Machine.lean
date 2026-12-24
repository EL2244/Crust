import Meta.Num
import Sylvanite.Spec.Tokens.Wire
/-!
A model of code/tokens/src/{accept,machine}.rs. Nonces have the type `N`, authenticators `A` and stored wallets
`W`; the model does nothing with them but pass them on. `Lib` holds the functions of the other files.
-/
namespace Sylvanite.Tok.Client

inductive Err
  | malformed | unsupported | directory | noKey | extensions | challenge | forged | spent | store | budget
  | empty | refused | network | oprf (n : ℕ)
  deriving DecidableEq

structure Offer where
  challenge : Challenge
  tokenKey : Option Bytes
  ext : Bytes

structure Lib where
  Cons : Type
  consUri : Cons → Bytes
  current : Cons → ℕ → ℕ → Option Entry
  /-- A list of keys, from its text, the window and the clock. -/
  list : Bytes → ℕ → ℕ → Except Err Cons
  readOffers : Bytes → List Offer
  readTimes : Bytes → Option (List ℕ)
  writeTimes : List ℕ → Bytes
  sha : Bytes → Bytes
  bare : Bytes → Bytes
  allows : Bytes → Bytes → Bool
  entryOk : Entry → Bool
  keyPath : Entry → Bytes
  /-- The bytes of the parameter digest of a type. -/
  params : ℕ → Bytes
  split : Bytes → Kind → ℕ → Except Err (List (Option Bytes))
  respMedia : ℕ → Bytes

structure Cell where
  (info ext : Bytes)

structure Config (L : Lib) where
  kind : Kind
  (issuer base requestUrl keyBase : Bytes)
  origins : Option (List Bytes)
  cells : List Cell
  batch : ℕ
  (window period failures : ℕ)
  sealed : Bool

/-- The input of the OPRF. -/
structure Inp (N : Type) where
  kind : ℕ
  nonce : N
  (digest keyId : Bytes)

structure Cred (N A : Type) where
  inp : Inp N
  auth : A
  ext : Bytes
  ends : ℕ

structure Wallet (N A : Type) where
  version : ℕ
  held : List (Cred N A)

/-- Records 0 (periods), 1 (key) and 3 (failures) are strings; the wallet has its own actions. -/
inductive Action (N A W : Type)
  | read (r : ℕ)
  | swap (r : ℕ) (old new : Bytes)
  | readW
  | swapW (old : W) (new : Wallet N A)
  | list
  | get (url : Bytes) (limit : ℕ)
  | post (url : Bytes) (form : ℕ) (body : Bytes) (limit : ℕ)
  | random (n : ℕ)
  | seal (text : Bytes)
  | check (text tag : Bytes)
  | validate (key pk : Bytes)
  | load (key short : Bytes)
  | blind (xs : List (Inp N)) (tag : Bytes)
  | finalize (resp : Bytes)
  | header (x : Cred N A)
  | count (n : ℕ)
  | fail (e : Err)

inductive Event (N A W : Type)
  | bytes (b : Bytes)
  /-- A stored wallet and what it decodes to. -/
  | wallet (old : W) (w : Option (Wallet N A))
  | nonces (l : List N)
  | flag (b : Bool)
  | reply (status : ℕ) (media body : Bytes)
  | outputs (l : List A)
  | failed (e : Err)

structure Memory where
  shown : Bool := false
  loaded : Bytes := []

structure Plan where
  (op now cell till : ℕ)
  key : Option Entry
  (url digest ext : Bytes)

inductive End (N A : Type)
  | show (x : Cred N A)
  | count (n : ℕ)
  | fail (e : Err)

inductive At (L : Lib) (N A : Type)
  | idle
  | dueRead (p : Plan)
  | list (p : Plan) (old new : Bytes)
  | dueSwap (p : Plan)
  | takeRead (p : Plan)
  | takeSwap (x : Cred N A)
  | keyRead (p : Plan) (e : Entry)
  | keyCheck (p : Plan) (e : Entry) (old : Bytes)
  | keyOld (p : Plan) (e : Entry) (old : Bytes)
  | keyGet (p : Plan) (e : Entry) (old : Bytes)
  | keyNew (p : Plan) (e : Entry) (old pk : Bytes)
  | keySeal (p : Plan) (e : Entry) (old short : Bytes)
  | keySwap (p : Plan) (e : Entry)
  | beginRead (p : Plan) (e : Entry) (n : ℕ)
  | beginSwap (p : Plan) (e : Entry) (n : ℕ)
  | nonces (p : Plan) (e : Entry)
  | blind (p : Plan) (e : Entry) (ns : List N) (reqs : List Bytes)
  | post (p : Plan) (e : Entry) (ns : List N)
  | finalize (p : Plan) (e : Entry) (ns : List N) (as : List A) (parts : List Bytes) (i : ℕ)
  | addRead (p : Plan) (got : List (Cred N A))
  | addSwap (p : Plan) (got : List (Cred N A))
  | refundRead (t : ℕ) (e : End N A) (n : ℕ)
  | refundSwap (t : ℕ) (e : End N A) (n : ℕ)
  | forgetRead
  | forgetSwap

variable {L : Lib} {N A W : Type}

/-! ### accept.rs -/

def serves (c : Config L) (o : Offer) (x : Cell) : Bool :=
  x.info = o.challenge.info ∧ (c.kind.tagged = false ∨ o.ext = [] ∨ x.ext = o.ext)

def fits (c : Config L) (o : Offer) (origin : Bytes) : Except Err ℕ :=
  let x := o.challenge
  if x.kind ≠ c.kind.value then .error .unsupported else
  if x.issuer ≠ c.issuer ∨ x.context ≠ [] ∨ L.allows x.info origin = false then .error .challenge else
  if c.cells.findIdx (serves c o) < c.cells.length then .ok (c.cells.findIdx (serves c o)) else .error .challenge

def digest (c : Config L) (x : Cell) : Bytes := L.sha (Challenge.enc ⟨c.kind.value, c.issuer, [], x.info⟩)

/-- The first offer that fits; else the last error other than `unsupported`. -/
def first (c : Config L) (origin : Bytes) :
    List Offer → Err → Except Err ℕ
  | [], e => .error e
  | o :: os, e =>
    match fits c o origin with
    | .ok i => .ok i
    | .error e' => first c origin os (if e' = .unsupported then e else e')

def choose (c : Config L) (offers : List Offer) (origin : Bytes) :
    Except Err ℕ :=
  if (∃ l ∈ c.origins, origin ∉ l) ∨ L.bare origin = [] then .error .challenge else first c origin offers .unsupported

def requestUrl (c : Config L) (uri : Bytes) : Except Err Bytes :=
  if c.requestUrl ≠ [] then .ok c.requestUrl else
  if 65535 < uri.length then .error .directory else
  if c.base ++ [47] <+: uri then .ok uri else
  if [47, 47] <+: uri then .error .directory else
  if [47] <+: uri then .ok (c.base ++ uri) else
  if 58 ∉ uri then .ok (c.base ++ ascii "/.well-known/" ++ uri) else .error .directory

def keyUrl (c : Config L) (e : Entry) : Bytes := (if c.keyBase ≠ [] then c.keyBase else c.base) ++ L.keyPath e

/-! ### machine.rs -/

abbrev Next (L : Lib) (N A W : Type) := Memory × At L N A × Action N A W

def maxRecord : ℕ := 2 ^ 24
def maxList : ℕ := 65536
def maxHeld : ℕ := 1024
def top : ℕ := 2 ^ 64 - 1

def stop (m : Memory) (e : Err) : Next L N A W := (m, .idle, .fail e)

def finish (m : Memory) : End N A → Next L N A W
  | .show x => (m, .idle, .header x)
  | .count n => (m, .idle, .count n)
  | .fail e => stop m e

def Event.err : Event N A W → Err
  | .failed e => e
  | _ => .malformed

def Event.toBytes (limit : ℕ) : Event N A W → Except Err Bytes
  | .bytes b => if b.length ≤ limit then .ok b else .error .malformed
  | ev => .error ev.err

def Event.toFlag : Event N A W → Except Err Bool
  | .flag b => .ok b
  | ev => .error ev.err

def Event.toWallet : Event N A W → Except Err (W × Wallet N A)
  | .wallet old (some w) => if w.version < top then .ok (old, w) else .error .store
  | .wallet _ none => .error .store
  | ev => .error ev.err

def Event.toTimes (L : Lib) (ev : Event N A W) : Except Err (Bytes × List ℕ) :=
  match ev.toBytes maxRecord with
  | .error e => .error e
  | .ok old => (L.readTimes old).elim (.error .store) fun t => .ok (old, t)

def haveKey (m : Memory) (p : Plan) (e : Entry) : Next L N A W :=
  (m, .beginRead p e 0, .read 3)

def needKey (c : Config L) (m : Memory) (p : Plan) : Next L N A W :=
  match p.key with
  | none => stop m .noKey
  | some e => if ¬ (L.entryOk e = true ∧ e.kind = c.kind.value) then stop m .directory else
    if e.key ≠ [] ∧ m.loaded = e.key then haveKey m p e else ({ m with loaded := [] }, .keyRead p e, .read 1)

def begun (c : Config L) (now : ℕ) : ℕ := now - now % c.period
def till (c : Config L) (now : ℕ) : ℕ := min (begun c now + 2 * c.period) top

def plan (c : Config L) (op i now : ℕ) : Plan :=
  let x := c.cells.getD i ⟨[], []⟩
  ⟨op, now, i, till c now, none, [], digest c x, x.ext⟩

def start (c : Config L) (m : Memory) (op : ℕ) (field origin : Bytes) (now : ℕ) : Next L N A W :=
  if op = 3 then (m, .forgetRead, .readW) else
  if op = 0 then
    match choose c (L.readOffers field) origin with
    | .error e => stop m e
    | .ok i => if m.shown then stop m .empty else
        ({ m with shown := true }, .takeRead (plan c 0 i now), .readW)
  else if op = 1 ∧ field.length = 1 ∧ (field.headD 0).toNat < c.cells.length then
    (m, .dueRead (plan c 1 (field.headD 0).toNat now), .read 0)
  else stop m .malformed

def marked (done : List ℕ) (cells cell n : ℕ) : List ℕ :=
  (List.range cells).map fun i => if i = cell then n else done.getD i 0

def tick (c : Config L) (now : ℕ) : ℕ := min (begun c now + 1) top

def lasting (c : Config L) (p : Plan) (d : L.Cons) : Option Entry :=
  (L.current d c.kind.value (begun c p.now)).filter (p.till ≤ ·.na)

def listed (c : Config L) (m : Memory) (p : Plan) (old new text : Bytes) : Next L N A W :=
  match L.list text c.window p.now with
  | .error e => stop m e
  | .ok d =>
    match requestUrl c (L.consUri d) with
    | .error e => stop m e
    | .ok url => (m, .dueSwap { p with key := lasting c p d, url }, .swap 0 old new)

/-- A record is a text and a tag of `digestBytes` bytes. -/
def body (b : Bytes) : Bytes := b.take (b.length - num(digestBytes))
def tagOf (b : Bytes) : Bytes := b.drop (b.length - num(digestBytes))

def Plan.Live (p : Plan) (k : ℕ) (x : Cred N A) : Prop := x.inp.kind = k ∧ p.now < x.ends
def Plan.Fit (p : Plan) (x : Cred N A) : Prop := x.inp.digest = p.digest ∧ x.ext = p.ext
def Plan.Takes (p : Plan) (x : Cred N A) : Prop := x.ends < p.till ∧ p.Fit x
instance (p : Plan) (k) (x : Cred N A) : Decidable (p.Live k x) := inferInstanceAs (Decidable (_ ∧ _))
instance (p : Plan) (x : Cred N A) : Decidable (p.Fit x) := inferInstanceAs (Decidable (_ ∧ _))

instance (p : Plan) (x : Cred N A) : Decidable (p.Takes x) := inferInstanceAs (Decidable (_ ∧ _))

/-- The oldest fitting token, and the other tokens whose key has not ended. -/
def pick (k : ℕ) (p : Plan) : List (Cred N A) → Option (Cred N A) × List (Cred N A)
  | [] => (none, [])
  | x :: xs =>
    if ¬ p.Live k x then pick k p xs else
    if p.Takes x then (some x, xs.filter fun y => p.Live k y) else ((pick k p xs).1, x :: (pick k p xs).2)

def keyText (L : Lib) (e : Entry) : Bytes := 1 :: 1 :: L.params e.kind ++ be 2 e.kind ++ e.key

def keyGet (c : Config L) (m : Memory) (p : Plan) (e : Entry) (old : Bytes) : Next L N A W :=
  (m, .keyGet p e old, .get (keyUrl c e) c.kind.maxPublicKey)

def recent (l : List ℕ) (now : ℕ) : List ℕ := 
  (l.map fun t => if t - now ≤ 3600 then t else now).filter fun t => now - t < 86400

def Config.count (c : Config L) : ℕ := if 1 < c.kind.outputs then 1 else c.batch
def Config.form (c : Config L) : ℕ := if 1 < c.count then 2 else if 1 < c.kind.outputs then 1 else 0

def refund (m : Memory) (t : ℕ) (e : End N A) : Next L N A W := (m, .refundRead t e 0, .read 3)

def inp (c : Config L) (p : Plan) (e : Entry) (n : N) : Inp N := ⟨c.kind.value, n, p.digest, L.sha e.key⟩

def inputs (c : Config L) (p : Plan) (e : Entry) (ns : List N) (i : ℕ) : List (Inp N) :=
  ((ns.drop (i * c.kind.outputs)).take c.kind.outputs).map (inp c p e)

def request (c : Config L) (p : Plan) (e : Entry) (b : Bytes) : Bytes :=
  Request.enc ⟨c.kind, (L.sha e.key).getD 31 0, b, p.ext⟩

def blinded (c : Config L) (m : Memory) (p : Plan) (e : Entry) (ns : List N) (reqs : List Bytes) : Next L N A W :=
  if reqs.length < c.count then (m, .blind p e ns reqs, .blind (inputs c p e ns reqs.length) p.ext) else
  (m, .post p e ns, .post p.url c.form (if 1 < c.count then encRequests reqs else reqs.headD [])
    (c.count * (c.kind.response + 3) + 8))

def allParts : List (Option Bytes) → Except Err (List Bytes)
  | [] => .ok []
  | none :: _ => .error .refused
  | some x :: xs => (allParts xs).map (x :: ·)

def responses (c : Config L) : Event N A W → Except Err (List Bytes)
  | .reply status media b =>
    if status ≠ 200 then .error .refused else
    if media ≠ L.respMedia c.form then .error .malformed else
    if 1 < c.count then (L.split b c.kind c.count).bind allParts else .ok [b]
  | ev => .error ev.err

def signed (c : Config L) (p : Plan) (e : Entry) (ns : List N) (as : List A) : List (Cred N A) :=
  List.zipWith (fun n a => ⟨inp c p e n, a, p.ext, p.till⟩) ns as

def others (k : ℕ) (p : Plan) (held : List (Cred N A)) : List (Cred N A) := held.filter fun x => p.Live k x ∧ (x.ends < p.till ∨ ¬ p.Fit x)

def add (held got : List (Cred N A)) : List (Cred N A) := (held ++ got).drop ((held ++ got).length - maxHeld)

/-- Another try, or `last` after eight. -/
def retry (n : ℕ) (again last : Next L N A W) : Next L N A W := if n < 8 then again else last

/-- Continues with the value, or stops with the error. -/
def orStop {α} (m : Memory) (x : Except Err α) (k : α → Next L N A W) : Next L N A W :=
  match x with
  | .error e => stop m e
  | .ok a => k a

def orRefund {α} (m : Memory) (t : ℕ) (x : Except Err α) (k : α → Next L N A W) : Next L N A W :=
  match x with
  | .error e => refund m t (.fail e)
  | .ok a => k a

def step (c : Config L) (m : Memory) : At L N A → Event N A W → Next L N A W
  | .idle, _ => stop m .malformed
  | .dueRead p, ev => orStop m (ev.toTimes L) fun (old, done) =>
      if done[p.cell]? = some (tick c p.now) then (m, .idle, .count 0)
      else (m, .list p old (L.writeTimes (marked done c.cells.length p.cell (tick c p.now))), .list)
  | .list p old new, ev => orStop m (ev.toBytes maxList) (listed c m p old new)
  | .dueSwap p, ev => orStop m ev.toFlag fun ok => if ok then needKey c m p else stop m .store
  | .takeRead p, ev => orStop m ev.toWallet fun (old, w) =>
      (pick c.kind.value p w.held).1.elim (stop m .empty) fun x =>
        (m, .takeSwap x, .swapW old ⟨w.version + 1, (pick c.kind.value p w.held).2⟩)
  | .takeSwap x, ev => orStop m ev.toFlag fun ok => if ok then finish m (.show x) else stop m .store
  | .keyRead p e, ev => orStop m (ev.toBytes maxRecord) fun old =>
      if old.length < num(digestBytes) then keyGet c m p e old else
      if c.sealed then (m, .keyCheck p e old, .check (keyText L e) (tagOf old))
      else (m, .keyOld p e old, .validate e.key old)
  | .keyCheck p e old, ev => orStop m ev.toFlag fun ok =>
      if ok ∧ num(digestBytes) ≤ old.length then (m, .keyOld p e old, .load e.key (body old)) else keyGet c m p e old
  | .keyOld p e old, ev =>
      match ev with
      | .bytes _ | .flag true => haveKey { m with loaded := e.key } p e
      | _ => keyGet c m p e old
  | .keyGet p e old, ev => orStop m (ev.toBytes c.kind.maxPublicKey) fun pk =>
      (m, .keyNew p e old pk, .validate e.key pk)
  | .keyNew p e old pk, ev => orStop m (ev.toBytes c.kind.maxPublicKey) fun short =>
      if c.sealed then ({ m with loaded := e.key }, .keySeal p e old short, .seal (keyText L e))
      else ({ m with loaded := e.key }, .keySwap p e, .swap 1 old pk)
  | .keySeal p e old short, ev => orStop m (ev.toBytes num(digestBytes)) fun tag => (m, .keySwap p e, .swap 1 old (short ++ tag))
  | .keySwap p e, ev => orStop m ev.toFlag fun _ => haveKey m p e
  | .beginRead p e n, ev => orStop m (ev.toTimes L) fun (old, t) =>
      if c.failures ≤ (recent t p.now).length then stop m .budget
      else (m, .beginSwap p e n, .swap 3 old (L.writeTimes (recent t p.now ++ [p.now])))
  | .beginSwap p e n, ev => orStop m ev.toFlag fun ok =>
      if ok then (m, .nonces p e, .random (c.kind.outputs * c.count))
      else retry n (m, .beginRead p e (n + 1), .read 3) (stop m .store)
  | .nonces p e, ev =>
      match ev with
      | .nonces ns => if ns.length = c.kind.outputs * c.count then
          (m, .blind p e ns [], .blind (inputs c p e ns 0) p.ext) else refund m p.now (.fail .malformed)
      | ev => refund m p.now (.fail ev.err)
  | .blind p e ns reqs, ev => orStop m (ev.toBytes c.kind.maxRequest) fun b =>
      blinded c m p e ns (reqs ++ [request c p e b])
  | .post p e ns, ev => orRefund m p.now (responses c ev) fun parts =>
      (m, .finalize p e ns [] parts 0, .finalize (parts.headD []))
  | .finalize p e ns as parts i, ev =>
      match ev with
      | .outputs out =>
        if out.length ≠ c.kind.outputs then stop m .malformed else
        if i + 1 < parts.length then
          (m, .finalize p e ns (as ++ out) parts (i + 1), .finalize (parts.getD (i + 1) []))
        else (m, .addRead p (signed c p e ns (as ++ out)), .readW)
      | ev => stop m ev.err
  | .addRead p got, ev => orRefund m p.now ev.toWallet fun (old, w) =>
      (m, .addSwap p got, .swapW old ⟨w.version + 1, add (others c.kind.value p w.held) got⟩)
  | .addSwap p got, ev => orRefund m p.now ev.toFlag fun ok =>
      refund m p.now (if ok then .count got.length else .fail .store)
  | .refundRead t e n, ev =>
      match ev.toTimes L with
      | .error _ => finish m e
      | .ok (old, l) => (m, .refundSwap t e n, .swap 3 old (L.writeTimes (l.erase t)))
  | .refundSwap t e n, ev =>
      match ev with
      | .flag false => retry n (m, .refundRead t e (n + 1), .read 3) (finish m e)
      | _ => finish m e
  | .forgetRead, ev =>
      match ev with
      | .wallet old w => (m, .forgetSwap, .swapW old ⟨w.elim 0 fun w => min (w.version + 1) top, []⟩)
      | ev => stop m ev.err
  | .forgetSwap, ev => orStop m ev.toFlag fun ok => if ok then (m, .idle, .count 0) else stop m .store

/-! ### Renaming the secrets -/

variable {N' A' W' : Type} (f : N → N') (g : A → A') (h : W → W')

def Inp.map (x : Inp N) : Inp N' := { x with nonce := f x.nonce }
def Cred.map (x : Cred N A) : Cred N' A' := ⟨x.inp.map f, g x.auth, x.ext, x.ends⟩
def Wallet.map (w : Wallet N A) : Wallet N' A' := ⟨w.version, w.held.map (Cred.map f g)⟩

def End.map : End N A → End N' A'
  | .show x => .show (x.map f g)
  | .count n => .count n
  | .fail e => .fail e

def Action.map : Action N A W → Action N' A' W'
  | .read r => .read r
  | .swap r o n => .swap r o n
  | .readW => .readW
  | .swapW o w => .swapW (h o) (w.map f g)
  | .list => .list
  | .get u l => .get u l
  | .post u k b l => .post u k b l
  | .random n => .random n
  | .seal t => .seal t
  | .check t u => .check t u
  | .validate k p => .validate k p
  | .load k s => .load k s
  | .blind xs t => .blind (xs.map (Inp.map f)) t
  | .finalize r => .finalize r
  | .header x => .header (x.map f g)
  | .count n => .count n
  | .fail e => .fail e

def Event.map : Event N A W → Event N' A' W'
  | .bytes b => .bytes b
  | .wallet o w => .wallet (h o) (w.map (Wallet.map f g))
  | .nonces l => .nonces (l.map f)
  | .flag b => .flag b
  | .reply s m b => .reply s m b
  | .outputs l => .outputs (l.map g)
  | .failed e => .failed e

def At.map : At L N A → At L N' A'
  | .idle => .idle
  | .dueRead a => .dueRead a
  | .list a b c => .list a b c
  | .dueSwap a => .dueSwap a
  | .takeRead a => .takeRead a
  | .takeSwap x => .takeSwap (x.map f g)
  | .keyRead a b => .keyRead a b
  | .keyCheck a b c => .keyCheck a b c
  | .keyOld a b c => .keyOld a b c
  | .keyGet a b c => .keyGet a b c
  | .keyNew a b c d => .keyNew a b c d
  | .keySeal a b c d => .keySeal a b c d
  | .keySwap a b => .keySwap a b
  | .beginRead a b c => .beginRead a b c
  | .beginSwap a b c => .beginSwap a b c
  | .nonces a b => .nonces a b
  | .blind a b ns r => .blind a b (ns.map f) r
  | .post a b ns => .post a b (ns.map f)
  | .finalize a b ns as r i => .finalize a b (ns.map f) (as.map g) r i
  | .addRead a got => .addRead a (got.map (Cred.map f g))
  | .addSwap a got => .addSwap a (got.map (Cred.map f g))
  | .refundRead t e n => .refundRead t (e.map f g) n
  | .refundSwap t e n => .refundSwap t (e.map f g) n
  | .forgetRead => .forgetRead
  | .forgetSwap => .forgetSwap

end Sylvanite.Tok.Client
