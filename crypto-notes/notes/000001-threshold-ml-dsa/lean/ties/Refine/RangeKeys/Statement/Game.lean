import Refine.RangeKeys.Statement.Claims
import Refine.RangeKeys.Statement.Bridge
import Refine.Nilas.Statement.Game
import RangeKeys.Statement.FullFew
/-!
# The game of range keys, played with the translated calls

The honest parties of this game are the crate's own functions. The adversary is the network, the coordinator and the
corrupt parties, whose identity keys it names. It sends any bytes and sees all that honest parties send, ciphertexts,
items, seals and tags included. A call that does not return counts as a win. The claim says that the adversary forges no
more often than toFull A forges in RangeKeys.Full, but for runs in which a link fails.

What is ideal. H, the commitments and the draws of lots are the random tables of the model. The last two have one table
for each of U names of sessions, those that the adversary only tries among them. The matrix and its seed are uniform.
Each call gets a fresh seed. On it a dealer reads fresh coins for ML-KEM, and its seeds and masks from the model's coins.
Under its secrets it reads the streams of its f stream parties from them too, which makes all these uniform
(Bridge.Uniform). Its other streams are fresh uniform values. A stream reaches its receiver, and the adversary if the
receiver is corrupt. The adversary's calls of G on a seed or a secret are the move guess. A hit shows these values, and a
hit before or after the dealing fails a link. The verifier tests the card with the crate's code, and signatures with the
model's form of FIPS 204's Verify on the table H.

What is not ideal. All other hashes, ML-KEM, the one-time keys and the identity keys are any fixed functions that do not
call H, though in the crate they share SHAKE256 with it. A link fails if a dealer encapsulates to a key that its honest
receiver did not make for it, if a dealing in the name of an honest dealer is authentic but differs from the one sent or
decrypts to another secret, if a tag counts on a digest that its honest sender never echoed, if two strings that honest
parties hash for their decisions have one digest, if two processes of a party join under one name, or if the adversary
names a fresh seed or a secret between honest parties. The chance of this stays a term, which no claim bounds. Lean does
not count time, so the term is small only for adversaries that cannot break these functions and whose text holds no collision or zero digest (Witness.TwoLists).

Limits. There is one list, one domain, one row and one shape, corruption is static, and corrupt parties name their keys
before the first call of a table. Honest identity keys join and vouch in no second domain, so only Refines speaks of a card
under another seed. The lasting secrets are known, so their use as a hedge against weak seeds is not covered. Guesses are
classical, so quantum calls of G on seeds and secrets have no term. Messages and cards have under 2^61 bytes. As in the
model, approvals count by key and message, whatever the terms, and the game does not read Signer::name. Progress is
claimed only for honest runs (Statement.Signs), blame only for senders of true vectors in decoding (Bridge.Blames), and the
replay of an index after forget not at all. The model's bound needs
a fast draw of bytes for a shown vector, which Serves gives for the bytes that the sampler reads. A draw of the crate's
whole stream also needs a draw back of the opening that follows them, which no claim gives, and Lean counts neither draw.
-/
noncomputable section
namespace Refine.RangeKeys.Code
open Aeneas Aeneas.Std Result Common Rust range_keys Spec Bridge Classical Function MeasureTheory
open Refine.Nilas (label first terms encodeList RowIs weights drawnVec used bodyBytes padBytes)
open Refine.Nilas.Code (value sigOf)
open _root_.RangeKeys (Party Op Cover Forgery Ending Full.Point Full.Move Full.Code)

/-! ## The setting -/

/-- The committee's size, its row in the specification and in the code, the shape, the sessions, the corrupt parties, the
list's parameter set and last date, the domain, the lasting secrets, the identity keys, the keys that corrupt parties name
once they have seen the others, and the fixed functions. -/
structure Setting where
  (n : ℕ) (row : ShortLived.Row) (w : nilas.params.Row) (sh : shape.Shape) (U : ℕ) (C : Finset (Fin n)) (set : mldsa.params.Set)
  (last : ℕ) (domain : A32) (lasting : Fin n → A32) (SK : Type) (keygen : PMF (Bytes × SK)) (sign : SK → Bytes → PMF (Option Bytes))
  (own : Rho × Mat → (Fin n → Bytes) → Fin n → Bytes) (O : Oracles) (X : Oracles → Ext)
variable (Y : Setting)
abbrev Setting.f : ℕ := (Y.n - 1) / 3
abbrev Setting.no : ℕ := Refine.Nilas.setNo Y.set
/-- The group that the matrix and the identity keys give. -/
def Setting.group (a : Rho × Mat) (pub : Fin Y.n → Bytes) : Group :=
  let L : Nilas.Committee Bytes := ⟨Y.f + 1, Y.n, Y.last, List.ofFn pub⟩
  ⟨Y.no, L, dig Y.O "range-keys/list" (encodeList Y.no L), Y.w, a⟩
/-- The listed keys, from the keys drawn. -/
def Setting.listed (a : Rho × Mat) (pub : Fin Y.n → Bytes) (i : Fin Y.n) : Bytes := if i ∈ Y.C then Y.own a pub i else pub i
abbrev Setting.G : _root_.RangeKeys.Setting :=
  let sh := shapeOf Y.sh; let g := Y.group (0, 0) fun _ => []
  ⟨Y.n, Y.U, sh.nonces, Y.row.B, sh.lots g, sh.keyLots, sh.kept g, Y.row.b, Y.row.R, Y.C, Y.row.share, Y.row.nonce,
    ⟨Bytes, Y.SK, Bytes, sample Y.keygen, fun k m => sample (Y.sign k m), fun pk m σ => pure (Y.O.verify Y.no pk m σ = true)⟩,
    vouchString⟩
/-- The weights of lot a, the bytes that its sampler reads, and the vector that the code draws from the bytes D. -/
def Setting.scales (a : ℕ) := if a < Y.G.ks then (weights Y.w.s1, weights Y.w.s2) else (weights Y.w.y1, weights Y.w.y2)
def Setting.reads (a : ℕ) : ℕ := 4096 * used (Y.scales a).1 * 5 + 4096 * used (Y.scales a).2 * 6
def Setting.sam : Sampler Y.G := fun a D => let w := Y.scales a.val; let x := first ((List.ofFn D)[·]!) (Y.reads a.val)
  (drawnVec 5 w.1 x 0, drawnVec 6 w.2 x (4096 * used w.1 * 5))
/-- The lengths that ML-KEM-1024 and ML-DSA give. -/
structure Lengths (O : Oracles) : Prop where
  (kemKey : ∀ s, (O.kemKey s).length = 1568) (encaps : ∀ k r, ∀ y ∈ O.encaps k r, y.1.length = 1568 ∧ y.2.length = 32)
  (decaps : ∀ s c, (O.decaps s c).length = 32) (keys : ∀ set s, ∀ k ∈ O.keygen set s, k.1.length ≤ 2592 ∧ k.2.length ≤ 4896)
  (once : ∀ s, ∀ k ∈ O.keygen 87 s, k.1.length = 2592 ∧ k.2.length ≠ 64) (made : ∀ set k m r, ∀ σ ∈ O.sign set k m r, σ.length ≤ 4627)
  (full : ∀ k m r, k.length ≠ 64 → ∀ σ ∈ O.sign 87 k m r, σ.length = 4627)
  (taken : ∀ set k m σ, O.verify set k m σ = true → σ.length ≤ 4627)
structure Setting.Ok : Prop where
  (wide : Wide) (size : 4 ≤ Y.n ∧ Y.n ≤ 128) (corrupt : Y.C.card ≤ Y.f) (set : Y.no = 65 ∨ Y.no = 87) (last : Y.last < 2 ^ 64)
  (row : ShortLived.rows.find? (Y.f + 1 ≤ ·.tMax) = some Y.row) (w : RowIs Y.w Y.row)
  (code : ∀ t : Usize, t.val = Y.f + 1 → nilas.params.row t = ok Y.w) (shape : (shapeOf Y.sh).Fits (Y.group (0, 0) fun _ => []))
  (keys : ∀ k ∈ Y.keygen.support, k.1.length = if Y.no = 65 then 1952 else 2592)
  (own : ∀ a pub i, (Y.own a pub i).length = if Y.no = 65 then 1952 else 2592)
  (lengths : Lengths Y.O) (runs : ∀ O, Lengths O → Runs (Y.X O) O)

/-! ## The oracles of a call -/

/-- The seed and the matrix are a. An identity key, whose secret part is the fresh seed of the call here, returns the string
to sign, and the game then has it signed. -/
def based (a : Rho × Mat) : Oracles := { Y.O with
  g := fun l x => if l = label "range-keys/rho" then ((List.ofFn a.1)[·]!) else Y.O.g l x
  mat := fun ρ => if ρ = a.1 then a.2 else Y.O.mat ρ
  sign := fun set k m r => if k.length = 64 then (if m.length ≤ 4627 then some m else none) else Y.O.sign set k m r }
variable {Y}
/-- The dealer, lot and 17 values that an input names after the name of the session. -/
def named (sid x : Bytes) : Option ((Party Y.G × Fin Y.G.Λ) × Op) :=
  if h : ∃ e : (Party Y.G × Fin Y.G.Λ) × Op, x = sid ++ le 1 (e.1.1.val + 1) ++ le 2 e.1.2.val ++ opBytes e.2 then some h.choose
  else none
/-- The bytes x, and then s again and again. -/
def thenOn (x s : Bytes) (i : ℕ) : Fin 256 := if i < x.length then x[i]! else s[(i - x.length) % s.length]!
/-- H, and commitments and draws under the name sid, come from the tables of session κ. -/
def tabled (O : Oracles) (T : Table Y.sam) (κ : Fin Y.U) (sid : Bytes) : Oracles :=
  let cm e : Dig × Cover Y.G := T (.g (κ, e.1) e.2); let dr e : Bits × Op := T (.draw (κ, e.1) e.2)
  { O with
    h := fun x => T (.h x)
    gq := fun l x => if l = label "range-keys/commit" then (named sid x).elim (O.gq l x) fun e => ((cm e).1, (cm e).2.1) else O.gq l x
    g := fun l x => if l = label "range-keys/commit" then
        (named sid x).elim (O.g l x) fun e => ((List.ofFn (cm e).1 ++ padBytes (cm e).2.2)[·]!)
      else if l = label "range-keys/draw" then (named sid x).elim (O.g l x) fun e =>
        thenOn (first ((List.ofFn (dr e).1)[·]!) (Y.reads e.1.2.val)) (opBytes (dr e).2)
      else O.g l x
    values := fun l x n => if l = label "range-keys/draw" then (named sid x).elim (O.values l x n) fun e =>
        if n = Y.reads e.1.2.val then ((List.ofFn (dr e).2)[·]!) else O.values l x n
      else O.values l x n }
/-- A marked input gives the named bytes and, after them, the named values. Each other view shows the named secret. -/
def guarded (O : Oracles) (mark : Bytes → Bytes → Option (Bytes × Bytes × Vals)) : Oracles := { O with
  g := fun l x => (mark l x).elim (O.g l x) fun e => thenOn e.1 e.2.1
  gq := fun l x => (mark l x).elim (O.gq l x) fun e => (fix 64 e.2.1, fun i => (thenOn [] e.2.1 i.val).val)
  values := fun l x n => (mark l x).elim (O.values l x n) fun e =>
    if n = e.1.length then (e.2.2[·]!) else fun i => (thenOn [] e.2.1 i).val }
/-- On its seed a dealer reads coins for ML-KEM and fresh values, and under each secret the stream of that party. -/
def dealerOf (O : Oracles) (seed sid coins : Bytes) (fresh : Vals) (secret : ℕ → Bytes) (streams : ℕ → Vals) : Oracles :=
  guarded O fun l x => if l = label "range-keys/dealer" ∧ seed <+: x then some (coins, seed, fresh)
    else if l = label "range-keys/stream" ∧ x.take 64 = sid ∧ x.drop 66 = secret x[65]!.val then
      some ([], secret x[65]!.val, streams x[65]!.val) else none
/-- What an honest dealer sent to one party: the name of the session, the bytes, the secret and the stream. -/
structure Link where (sid shown secret : Bytes) (stream : Vals)
/-- A receiver reads the stream of an honest dealer under that dealer's secret. -/
def receiverOf (O : Oracles) (links : ℕ → Option Link) : Oracles := guarded O fun l x => (links x[64]!.val).bind fun k =>
  if l = label "range-keys/stream" ∧ x.take 64 = k.sid ∧ x.drop 66 = k.secret then some ([], k.secret, k.stream) else none

/-! ## Processes -/

inductive Proc
  | idle | greeted (x : keygen.Greeted) | joined (x : keygen.Joined) | dealt (x : keygen.Dealt) | checked (x : keygen.Checked)
  | echoed (x : keygen.DealEchoed) | spared (x : keygen.DealEchoed) | planned (x : keygen.PlanEchoed)
  | opened (x : keygen.KeyOpened) | signer (x : signer.Signer) | gone
def Proc.read : Proc → Local
  | idle => .idle | greeted x => .greeted (greetedOf x) | joined x => .joined (joinedOf x) | dealt x => .dealt (dealtOf x)
  | checked x => .checked (checkedOf x) | echoed x => .echoed (echoedOf x) | spared x => .spared (echoedOf x)
  | planned x => .planned (plannedOf x) | opened x => .opened (openedOf x) | signer x => .signer (signerOf x) | gone => .gone
inductive Ask
  | hello | join (h : ℕ) (τ : nilas.certificate.Terms) (lives : Slice U8) | deal (req : Slice U8) | check (req : Slice U8)
  | echoDeal (req : Slice U8) | spares (req : Slice U8) | echoPlan (req : Slice U8) | openKey (req : Slice U8)
  | vouch (req : Slice U8) | request (req : Slice U8) (u : Usize) (ctx M : Slice U8) | «open» (req : Slice U8) | answer (req : Slice U8) | forget (v : Usize)
/-- A message has under 2^61 bytes. -/
def Ask.Fits : Ask → Prop | .request _ _ _ M => M.val.length < 2 ^ 61 | _ => True
def onward {α : Type} (f : α → Proc) (r : Result (core.result.Result (α × alloc.vec.Vec U8) range_keys.Abort)) :
    Option (Proc × Told) := (value r).map fun
  | .Ok y => (f y.1, some (.ok (bytes y.2.val)))
  | .Err e => (.gone, some (.error e))
def signing (r : Result (core.result.Result (alloc.vec.Vec U8) range_keys.Abort × signer.Signer)) : Option (Proc × Told) :=
  (value r).map fun y => (.signer y.2, some (match y.1 with | .Ok v => .ok (bytes v.val) | .Err e => .error e))
/-- One call of the crate: the next state and the reply, or none if it does not return. -/
def run [Ext] (grp : shape.Group) (id : nilas.certificate.Identity) (sh : shape.Shape) (me : Usize) (seed : A64)
    (lasting rnd : A32) : Proc → Ask → Option (Proc × Told)
  | .idle, .hello => onward .greeted (keygen.hello grp me seed lasting)
  | .greeted x, .join _ τ lives => onward .joined (keygen.Greeted.join x grp id sh τ lives seed lasting rnd)
  | .joined x, .deal req => onward .dealt (keygen.Joined.deal x grp req seed lasting rnd)
  | .dealt x, .check req => onward .checked (keygen.Dealt.check x grp req)
  | .checked x, .echoDeal req => onward .echoed (keygen.Checked.echo x grp req)
  | .echoed x, .spares req => onward .spared (keygen.DealEchoed.spares x grp req)
  | .spared x, .echoPlan req => onward .planned (keygen.Spared.echo x grp req)
  | .planned x, .openKey req => onward .opened (keygen.PlanEchoed.open x grp req)
  | .opened x, .vouch req => onward .signer (keygen.KeyOpened.vouch x grp id req rnd)
  | .signer x, .request req u ctx M => signing (signer.Signer.echo x grp req u ctx M)
  | .signer x, .open req => signing (signer.Signer.open x grp req)
  | .signer x, .answer req => signing (signer.Signer.answer x grp req)
  | .signer x, .forget v => (value (signer.Signer.forget x v)).map (.signer ·, none)
  | p, _ => some (p, none)

/-- The processes of the sessions, those that have greeted and wait, and the names of the sessions. -/
structure Hall (Y : Setting) (α : Type) where
  (proc : Fin Y.U → Fin Y.n → α) (pool : List (Fin Y.n × α)) (names : Fin Y.U → Option Bytes)
namespace Hall
variable {α : Type} (H : Hall Y α) (rd : α → Local) (idle gone : α) (κ : Fin Y.U) (l : Fin Y.n)
/-- The process that serves a call. Hello starts one, and Join takes the waiting process h into a free place. -/
def enter : Ask → α
  | .hello => idle
  | .join h .. => if rd (H.proc κ l) = .idle then ((H.pool[h]?.filter (·.1 = l)).map (·.2)).getD gone else gone
  | _ => H.proc κ l
/-- A process that joins brings the name of its session, which no other session bears. -/
def Admits : Ask → Local → Prop
  | .join .., .joined y => (∀ κ' ≠ κ, H.names κ' ≠ some y.sid) ∧ ∀ x ∈ H.names κ, x = y.sid
  | _, _ => True
def put (p : α) : Hall Y α := { H with proc := update H.proc κ (update (H.proc κ) l p) }
/-- The hall after the call left the process p. -/
def leave (p : α) : Ask → Hall Y α
  | .hello => { H with pool := H.pool ++ [(l, p)] }
  | .join h .. => if rd (H.proc κ l) = .idle ∧ ∃ e ∈ H.pool[h]?, e.1 = l then
      let H' := { H with pool := H.pool.set h (l, gone) }
      match rd p with | .joined y => { H'.put κ l p with names := update H.names κ (some y.sid) } | _ => H'
    else H
  | _ => H.put κ l p
end Hall

/-! ## What the game notes -/

/-- The keys that a process made, what it sent to each party, the digests that it echoed, the strings that it hashed for its decisions, and the
formatted message with its digest at each approved index, and the strings for which it vouched. -/
structure Notes where
  (eks : ℕ → Bytes) (links : ℕ → Option Link) (echoed : List Bytes) (hashed : List (String × Bytes))
  (asked : ℕ → Option (Bytes × Bytes)) (vouched : List Bytes)
def Notes.add (t : Notes) (d : List Bytes) (h : List (String × Bytes)) : Notes :=
  { t with echoed := d ++ t.echoed, hashed := h ++ t.hashed }
/-- The bytes that a request of round 4 shows of dealer i. -/
def shownIn (g : Group) (x : Dealt) (req : Bytes) (i : ℕ) : Bytes :=
  cut req (x.place g req i) (shownLen g x.session.shape i x.session.links.me)
/-- The notes after a step from x to y. -/
def Notes.after (t : Notes) (O : Oracles) (g : Group) (seed lasting : Bytes) (streams : ℕ → Vals) :
    Local → Ask → Local → Told → Notes
  | .greeted _, _, .joined y, _ => { t with eks := fun i => O.kemKey y.seeds[i - 1]! }
  | .joined x, .deal req, .dealt y, some (.ok r) =>
    { t with links := fun m => (dealingOf O g x (bytes req.val) seed lasting).map fun d =>
        ⟨x.sid, shownTo O g x d r m, d.keys[m - 1]!.2, streams m⟩ }.add []
      [("range-keys/header", x.sid ++ le 1 x.me ++ r.take g.headerLen), ("range-keys/digests", y.held.digests[x.me - 1]!)]
  | .dealt x, .check req, .checked _, _ => t.add [] (g.parties.flatMap fun i => match x.verdicts O g (bytes req.val) i with
      | .good _ _ c _ => [("range-keys/header", x.session.sid ++ le 1 i ++ (shownIn g x (bytes req.val) i).take g.headerLen),
          ("range-keys/digests", c)]
      | _ => [])
  | .checked x, .echoDeal req, .echoed y, _ => t.add [y.deal]
      [("range-keys/deal", x.session.sid ++ bytes req.val ++ y.counted.flatMap (x.held.headers[· - 1]!))]
  | .spared x, .echoPlan req, .planned y, _ => t.add [y.digest] [("range-keys/plan", x.deal ++ bytes req.val)]
  | .planned x, _, .opened y, _ => t.add [] ((List.range y.layout.nonces).map fun v =>
      ("range-keys/group", (x.earlier.held.gather (y.layout.lots g v)).2.2))
  | .opened _, .vouch _, .signer _, some (.ok r) => { t with vouched := r :: t.vouched }
  | .signer x, .request req u ctx M, .signer y, some (.ok _) => let v := number ((bytes req.val).take 4); let e := y.nonces[v]!
    if x.nonces[v]!.stage = .Fresh then
      { t with asked := update t.asked u.val (some (Nilas.formatted (bytes ctx.val) (bytes M.val), e.mu)) }.add [e.request]
        [("range-keys/request", x.plan ++ e.mu ++ bytes req.val)] else t
  | .signer x, .answer req, _, _ => t.add [] [("range-keys/group", (x.layout.opened O x.session.sid
      (number ((bytes req.val).take 4)) (cut (bytes req.val) 5 (51 * (g.f + 1))) (0 : Pad g.b)).1)]
  | _, _, _, _ => t
/-- No key, tag or dealing of an honest party is false in this call of party l. N gives the notes of the session. -/
def Genuine (O : Oracles) (g : Group) (N : Fin Y.n → Notes) (l : Fin Y.n) : Local → Ask → Prop :=
  let echoed (k : Links) (d tags : Bytes) := ∀ j ∉ Y.C, k.Counts O d tags j.val → d ∈ (N j).echoed
  let request (x : Signer) (req : Bytes) := x.nonces[number (req.take 4)]!.request
  fun
  | .joined x, .deal req => ∀ P ∈ (x.admit O g (bytes req.val)).toOption, ∀ j ∉ Y.C, j.val + 1 ∈ P →
      keyFor g P ((bytes req.val).drop g.n) (j.val + 1) = (N j).eks (l.val + 1)
  | .dealt x, .check req => ∀ i ∉ Y.C, x.verdicts O g (bytes req.val) (i.val + 1) ≠ .missing → ∃ k ∈ (N i).links (l.val + 1),
      let shown := shownIn g x (bytes req.val) (i.val + 1)
      x.session.sid = k.sid ∧ shown = k.shown ∧ O.decaps x.seeds[i.val]! (cut shown (bodyAt g x.session.shape 0) 1568) = k.secret
  | .echoed x, .spares req => echoed x.session.links x.deal (bytes req.val)
  | .planned x, .openKey req => echoed x.earlier.session.links x.digest (bytes req.val)
  | .signer x, .open req => echoed x.session.links (request x (bytes req.val)) ((bytes req.val).drop 4)
  | .signer x, .answer req => echoed x.session.links (request x (bytes req.val)) ((bytes req.val).drop (5 + 51 * (g.f + 1)))
  | _, _ => True
/-- No two strings that the parties of a session hashed for their decisions have one digest. -/
def Apart (N : Fin Y.n → Notes) : Prop :=
  ∀ j j', ∀ e ∈ (N j).hashed, ∀ e' ∈ (N j').hashed, dig Y.O e.1 e.2 = dig Y.O e'.1 e'.2 → e = e'

/-! ## The game -/

/-- The points of the tables that the adversary can call. -/
inductive Open (Y : Setting)
  | h (x : Bytes) | g (e : _root_.RangeKeys.Label Y.G) (op : Op) | draw (e : _root_.RangeKeys.Label Y.G) (σ : Op)
abbrev Open.point : Open Y → Full.Point Y.G (eight Y.sam) | h x => .h x | g e op => .g e op | draw e σ => .draw e σ
/-- The adversary calls a table, sends a request, has an identity key sign a string that is no vouch and no join, or calls
G on a seed or a secret that it names. -/
inductive Move (Y : Setting)
  | point (z : Open Y) | ask (κ : Fin Y.U) (l : Fin Y.n) (c : Ask) | sign (i : Fin Y.n) (m : Bytes) | guess (x : Bytes)
def nothing : Fin Y.n → Vals := fun _ => []
/-- A dealing also shows the streams of the corrupt receivers. -/
abbrev Move.Reply : Move Y → Type
  | .point z => z.point.Ans | .ask .. => Told × (Fin Y.n → Vals) | .sign .. => Option Bytes
  | .guess _ => Option (Bytes × Vals)
structure State (Y : Setting) where
  (hall : Hall Y Proc) (notes : Fin Y.U → Fin Y.n → Notes) (secrets : List (Bytes × Bytes × Vals)) (sound broke : Prop)
  (tried : List Bytes)
/-- The fresh values of one call: seed, coins of a signature, coins of ML-KEM, and one vector for each party. -/
abbrev Fresh (Y : Setting) := Dig × (Fin 32 → Fin 256) × (Fin (32 * Y.n) → Fin 256) × (Fin Y.n → Fin (1314 * Y.G.Λ + 8) → Fq)
def Fresh.coins (R : Fresh Y) : Bytes := List.ofFn R.2.2.1
/-- A reply of Join or Vouch ends in the string that the identity key signs. -/
def toSign : Ask → Bytes → Option (Bytes × Bytes)
  | .join .., r => some (r.take (r.length - 81), r.drop (r.length - 81))
  | .vouch _, r => some ([], r)
  | _, _ => none
/-- The reply goes out, with the signature of the identity key if it asks for one. The state is u, or u₀ if signing fails. -/
def signed {Q σ : Type} {V : Q → Type} (sign : Bytes → Prog Q V (Option Bytes)) (c : Ask) (r : Told × (Fin Y.n → Vals)) (u u₀ : σ) :
    Prog Q V ((Told × (Fin Y.n → Vals)) × σ) :=
  match r.1.bind (·.toOption.bind (toSign c)) with
  | some (head, m) => do
    match ← sign m with
    | some s => pure ((some (.ok (head ++ s)), nothing), u)
    | none => pure ((some (.error .Identity), nothing), u₀)
  | none => pure (r, u)
def Free (i : Fin Y.n) (m : Bytes) : Prop :=
  i ∉ Y.C ∧ (∀ pk t, m ≠ vouchString pk t) ∧ ∀ d, m ≠ Nilas.formatted (label "range-keys/join") d
variable (T : Table Y.sam) (a : Rho × Mat) (k : Fin Y.n → Bytes × Y.SK) (grp : shape.Group)
/-- The streams of dealer l: its points at the stream parties, and fresh values elsewhere. -/
def streamsOf (κ : Fin Y.U) (l : Fin Y.n) (R : Fresh Y) (m : ℕ) : Vals :=
  if h : m - 1 < Y.n then (if (Y.group a fun _ => []).Streams (l.val + 1) m then holding T κ l ⟨m - 1, h⟩ else List.ofFn (R.2.2.2 ⟨m - 1, h⟩))
  else []
/-- The group of the listed keys. -/
abbrev groupOf : Group := Y.group a (Y.listed a fun i => (k i).1)
/-- The secrets that a dealer draws for the parties. -/
def secretsOf (x : Joined) (req : Bytes) (R : Fresh Y) (m : ℕ) : Bytes :=
  let g := groupOf a k
  ((x.admit (based Y a) g req >>= fun P => sealAll (based Y a) g P (req.drop g.n) R.coins).toOption.getD [])[m - 1]!.2
/-- The seeds and masks of dealer l. -/
def freshOf (κ : Fin Y.U) (l : Fin Y.n) : Vals :=
  (List.ofFn fun b => List.ofFn (seedOf T (κ, l, b)).1).flatten ++ List.ofFn (T (.mask κ l) : (Fin 8 → Fq) × _).1
def oraclesFor (s : State Y) (κ : Fin Y.U) (l : Fin Y.n) (R : Fresh Y) : Local → Ask → Oracles
  | .joined x, .deal req => dealerOf (tabled (based Y a) T κ x.sid) (.ofFn R.1) x.sid R.coins (freshOf T κ l)
      (secretsOf a k x (bytes req.val) R) (streamsOf T a κ l R)
  | x, .check _ => receiverOf (tabled (based Y a) T κ x.sid) fun i =>
      if h : i - 1 < Y.n then (s.notes κ ⟨i - 1, h⟩).links (l.val + 1) else none
  | x, _ => tabled (based Y a) T κ x.sid
/-- A reply of shares, with the values v added. -/
def plus (r : Bytes) (v : Vals) : Bytes := if r = [] then [] else pack (addVals v ((unpack r v.length).toOption.getD []))
def Honest (i : ℕ) : Prop := ∀ j ∈ Y.C, j.val + 1 ≠ i
def Ask.call (R : Fresh Y) (l : Fin Y.n) (pub : Bytes) : Ask → Call
  | .hello => .hello (l.val + 1) (.ofFn R.1) (bytes (Y.lasting l).val)
  | .join _ τ x => .join ⟨Y.no, pub, .ofFn R.1⟩ (shapeOf Y.sh) (terms τ) (bytes x.val) (.ofFn R.1) (bytes (Y.lasting l).val) (.ofFn R.2.1)
  | .deal x => .deal (bytes x.val) (.ofFn R.1) (bytes (Y.lasting l).val) (.ofFn R.2.1)
  | .check x => .check (bytes x.val) | .echoDeal x => .echoDeal (bytes x.val) | .spares x => .spares (bytes x.val)
  | .echoPlan x => .echoPlan (bytes x.val) | .openKey x => .openKey (bytes x.val)
  | .vouch x => .vouch ⟨Y.no, pub, .ofFn R.1⟩ (bytes x.val) (.ofFn R.2.1)
  | .request x u ctx M => .request (bytes x.val) u.val (bytes ctx.val) (bytes M.val)
  | .open x => .open (bytes x.val) | .answer x => .answer (bytes x.val) | .forget v => .forget v.val
/-- A waiting process that is sent to a taken place would not join under the name of that session. -/
def Alone (s : State Y) (κ : Fin Y.U) (l : Fin Y.n) (R : Fresh Y) : Ask → Prop
  | .join h τ x => (s.hall.proc κ l).read ≠ .idle → ∀ e ∈ s.hall.pool[h]?, e.1 = l → ∀ y,
      (step (based Y a) (groupOf a k) e.2.read ((Ask.join h τ x).call R l (k l).1)).1 = .joined y → s.hall.names κ ≠ some y.sid
  | _ => True
/-- What the game does once a call has taken the process p to p' with the reply r. -/
def closes (s : State Y) (κ : Fin Y.U) (l : Fin Y.n) (c : Ask) (R : Fresh Y) (p p' : Proc) (r : Told) :
    Prog Empty (fun _ => Unit) ((Told × (Fin Y.n → Vals)) × State Y) :=
  let O := oraclesFor T a k s κ l R p.read c; let g := groupOf a k
  let t := (s.notes κ l).after O g (List.ofFn R.1) (bytes (Y.lasting l).val) (streamsOf T a κ l R) p.read c p'.read r
  let N := update (s.notes κ) l t
  let new := (List.ofFn R.1, R.coins, freshOf T κ l) :: ((List.finRange Y.n).filter (· ∉ Y.C)).filterMap
    fun j => (t.links (j.val + 1)).map fun e => (e.secret, [], e.stream)
  let put (p' : Proc) : State Y := ⟨s.hall.leave Proc.read .gone κ l p' c, update s.notes κ N, new ++ s.secrets,
    s.sound ∧ Genuine O g (s.notes κ) l p.read c ∧ Apart N ∧ Alone a k s κ l R c ∧ ∀ e ∈ new, e.1 ∉ s.tried, s.broke, s.tried⟩
  if ¬ s.hall.Admits κ c p'.read then pure ((none, nothing), s) else
  signed (fun m => sample (Y.sign (k l).2 m)) c (r, fun j => match c, r with
    | .deal _, some (.ok _) => if j ∈ Y.C then streamsOf T a κ l R (j.val + 1) else [] | _, _ => []) (put p') (put .gone)
def host : (x : Move Y) → State Y → Prog Empty (fun _ => Unit) (x.Reply × State Y)
  | .point z, s => pure (T z.point, s)
  | .sign i m, s => if Free i m then (·, s) <$> sample (Y.sign (k i).2 m) else pure (none, s)
  | .guess x, s => pure (s.secrets.lookup x, { s with sound := s.sound ∧ s.secrets.lookup x = none, tried := x :: s.tried })
  | .ask κ l c, s => if l ∈ Y.C ∨ ¬ c.Fits then pure ((none, nothing), s) else do
    let R ← sample (unif (Fresh Y))
    let p := s.hall.enter Proc.read .idle .gone κ l c; let held x := (value (vec x)).getD (alloc.vec.Vec.new U8)
    let id : nilas.certificate.Identity := ⟨Y.set, held (k l).1, held (.ofFn R.1)⟩
    (@run (Y.X (oraclesFor T a k s κ l R p.read c)) grp id Y.sh ⟨BitVec.ofNat _ (l.val + 1)⟩ (arr 64#usize R.1) (Y.lasting l)
      (arr 32#usize R.2.1) p c).elim (pure ((none, nothing), { s with broke := True })) fun y => closes T a k s κ l c R p y.1 y.2

/-- The forgery: a card, a message with its context, and signatures. -/
structure Output where (card ctx M : Slice U8) (sigs : List (Slice U8))
/-- The sessions and indexes at which an honest signer with this key echoed the message, and the honest parties that
echoed its digest make a quorum with the corrupt ones. -/
def approved (s : State Y) (pk msg : Bytes) : Finset (Fin Y.U × ℕ) := {e ∈ Finset.univ ×ˢ Finset.range Y.G.L | ∃ l ∉ Y.C, ∃ x,
  s.hall.proc e.1 l = .signer x ∧ bytes x.pk.val = pk ∧ ∃ r ∈ (s.notes e.1 l).asked e.2, r.1 = msg ∧
    _root_.RangeKeys.Quorum (G := Y.G) fun j => ∃ r' ∈ (s.notes e.1 j).asked e.2, r'.2 = r.2}
/-- An honest party that the card names did not vouch for its key and terms. -/
def Unvouched (s : State Y) (card pk : Bytes) (τ : Terms) : Prop := ∃ i ∉ Y.C,
  i.val + 1 ∈ numbers (cut card (1952 + τ.bytes.length) (Y.f + 1)) ∧
    ∀ κ, Nilas.formatted (label "range-keys/vouch") (statement (groupOf a k) pk τ) ∉ (s.notes κ i).vouched
/-- A call did not return. Or the card passes, the signatures are distinct and valid, and they are more than the approvals
or the card is forged. -/
def Forged (o : Output) (s : State Y) : Prop := s.broke ∨ o.card.val.length < 2 ^ 61 ∧
  match value (@card.check (Y.X (based Y a)) grp o.card) with
  | none => True
  | some (.Err _) => False
  | some (.Ok c) => let pk := bytes c.pk.val; let msg := Nilas.formatted (bytes o.ctx.val) (bytes o.M.val)
    (o.sigs.map (·.val)).Nodup ∧ ((approved s pk msg).card < o.sigs.length ∨ Unvouched a k s (bytes o.card.val) pk (terms c.terms)) ∧
      ∀ σ ∈ o.sigs, σ.val.length = 3309 ∧
      (Fips204.sigDecode Fips204.ml65 (bytes σ.val)).2.2.isSome ∧ Common.fixed (fun x => (T (.h x) : Out))
        (accepts call 55 (Refine.Nilas.Code.keyOf (based Y a).mat pk) msg (sigOf (bytes σ.val))) = PMF.pure True
abbrev Adversary (Y : Setting) := (Rho × Mat) × (Fin Y.n → Bytes) → Prog (Move Y) Move.Reply Output
/-- The end of a run: whether it is a forgery, and whether all links held. Without a group nothing runs. -/
def game (A : Adversary Y) : Prog Empty (fun _ => Unit) (Prop × Prop) := do
  let a ← sample (unif (Rho × Mat)); let k ← each Y.n fun _ => sample Y.keygen
  let list := (value (vec (encodeList Y.no (groupOf a k).L))).getD (alloc.vec.Vec.new U8)
  match value (@shape.Group.new (Y.X (based Y a)) Y.domain list.deref) with
  | none => pure (True, True)
  | some (.Err _) => pure (False, True)
  | some (.Ok grp) => do
    let r ← (A (a, fun i => (k i).1)).serve (host T a k grp) ⟨⟨fun _ _ => .idle, [], fun _ => none⟩,
      fun _ _ => ⟨fun _ => [], fun _ => none, [], [], fun _ => none, []⟩, [], True, False, []⟩
    pure (Forged T a k grp r.1 r.2, r.2.sound)
/-- The chance of an event, over tables drawn whole from the laws of the model. -/
def chance (A : Adversary Y) (E : Prop × Prop → Prop) : ENNReal :=
  letI : ∀ z : Full.Point Y.G (eight Y.sam), MeasurableSpace z.Ans := fun _ => ⊤
  ∫⁻ T, Common.fixed (fun _ => ()) (E <$> game T A) True ∂Measure.infinitePi fun z => (Full.Point.law z).toMeasure

/-! ## The reduction to the model's game

It keeps for each honest process the state of the specification with zeros in place of the points of honest dealers, runs
the steps on it, and adds what the model's game replies. -/

abbrev Below (Y : Setting) := Prog (Full.Move Y.G (eight Y.sam)) Full.Move.Reply
def move (x : Full.Move Y.G (eight Y.sam)) : Below Y x.Reply := call x
def ask (κ : Fin Y.U) (l : Fin Y.n) (x : _root_.RangeKeys.Ask Y.G) : Below Y (Option x.Value) := move (.base (.ask κ l x))
def Open.get : (z : Open Y) → Below Y z.point.Ans
  | .h x => move (.base (.hash x)) | .g e op => move (.base (.commit e op)) | .draw e σ => move (.draw e σ)
instance (z : Full.Point Y.G (eight Y.sam)) : Nonempty z.Ans := by cases z <;> infer_instance
/-- A table that holds the game's answers at the listed points. -/
def fetch (T : Table Y.sam) (zs : List (Open Y)) : Below Y (Table Y.sam) :=
  zs.foldlM (fun T z => update T z.point <$> z.get) T
/-- The commitments that openings of the listed lots call. -/
def commits (κ : Fin Y.U) (lots : List (ℕ × ℕ)) (ops : Bytes) : List (Open Y) := (lots.take (Y.f + 1)).zipIdx.filterMap fun e =>
  (named [] (stem [] e.1.1 e.1.2 (cut ops (51 * e.2) 51))).map fun y => .g (κ, y.1) y.2
variable (g : Group) (κ : Fin Y.U) (l : Fin Y.n) (R : Fresh Y)
/-- A dealing from the game's replies. The fresh vector for a party is its item if it is honest, and else its stream. -/
def deals (x : Joined) (req : Bytes) : Below Y (Local × Told × (Fin Y.n → Vals)) :=
  let O := based Y g.a; let parts := req.drop g.n
  match (do let P ← x.admit O g req; pure (P, ← sealAll O g P parts R.coins, ← oneTime O x.once) :
    Except range_keys.Abort _) with
  | .error e => pure (.gone, some (.error e), nothing)
  | .ok (P, keys, once) => do
    let some o ← ask κ l .deal | pure (.gone, none, nothing)
    let some u ← move (.points κ l) | pure (.gone, none, nothing)
    let pts (j : Fin Y.n) := flat (u j).1 (o.2 · j) ++ List.ofFn (u j).2
    let sent (j : Fin Y.n) := let ct := keys[j.val]!.1; let v := List.ofFn (R.2.2.2 j)
      if ct = [] ∨ g.Streams x.me (j.val + 1) then ct else ct ++ pack (if j ∈ Y.C then subVals (pts j) v else v)
    let cms := joinDigs fun b => (o.1 b).1; let bodies := (List.ofFn fun b => bodyOfLot b.val (o.1 b).2).flatten
    let front := dig O "range-keys/digests" cms ++ dig O "range-keys/bodies" bodies ++ (List.ofFn fun j =>
      if keys[j.val]!.1 = [] then zeros 64 else leaf O (keyDig O (keyFor g P parts (j.val + 1))) (sent j)).flatten
    let some sc ← move (.scores κ l (weighing Y.sam (testWeights O g x.shape x.sid x.me front))) | pure (.gone, none, nothing)
    let _ ← ask κ l (.take l)
    let header := front ++ pack (atBase g x.me sc).flatten
    match once.sign O "range-keys/deal" (headerDig O x.sid x.me header) (.ofFn R.2.1) with
    | .error e => pure (.gone, some (.error e), nothing)
    | .ok σ => pure (.dealt (x.close O g P keys (.replicate (x.shape.values g) 0) cms header),
        some (.ok (header ++ once.pub ++ σ ++ cms ++ bodies ++ (List.ofFn sent).flatten)),
        fun j => if j ∉ Y.C then [] else if g.Streams x.me (j.val + 1) then pts j else List.ofFn (R.2.2.2 j))
/-- An authentic dealing of an honest dealer counts as good. -/
def blind (x : Dealt) (req : Bytes) (i : ℕ) : Verdict :=
  let O := based Y g.a; let s := x.session; let c := bodyAt g s.shape 0
  let shown := shownIn g x req i
  match x.verdicts O g req i with
  | .missing => .missing
  | v => if ¬ Honest (Y := Y) i then v else .good (.replicate (s.shape.values g) 0)
      (tagKey O s.sid i s.links.me (O.decaps x.seeds[i - 1]! (cut shown c 1568))) (cut shown (cmsAt g) (c - cmsAt g))
      (headerDig O s.sid i (shown.take g.headerLen))
/-- One step on a state with zeros. -/
def acts (x : Local) (c : Call) : Below Y (Local × Told) :=
  let F : Frame := ⟨Y.G, g, shapeOf Y.sh, based Y g.a, Y.sam⟩
  let under (T : Table Y.sam) := step (tabled (based Y g.a) T κ x.sid) g x c
  let T₀ : Table Y.sam := fun _ => Classical.ofNonempty; let y := under T₀
  match x, c, y with
  | .dealt x, .check req, (_, some (.ok _)) => do
    let V := blind (Y := Y) g x req
    (goods (G := Y.G) V).forM fun e => if e.1 ∈ Y.C then discard (ask κ l (.give e.1 e.2)) else discard (ask κ l (.take e.1))
    pure (.checked (x.settle g V).1, some (.ok (x.settle g V).2))
  | .checked _, _, (.echoed z, _) => if h : ∃ d, DealIs (F := F) z d then (fun _ => y) <$> ask κ l (.echoDeal h.choose) else pure y
  | .echoed x, _, (z, some (.ok _)) => do
    let some v ← ask κ l .spares | pure y
    let some σ ← move (.seeds κ l) | pure y
    pure (z, some (.ok (pack (x.counted.flatMap fun i => spotValues F.O g F.sh x.deal i
      (if h : i - 1 < Y.n ∧ Honest (Y := Y) i then flat (σ ⟨_, h.1⟩) fun b => (v ⟨_, h.1⟩ b).1 else x.held.points[i - 1]!)))))
  | .spared _, _, (.planned z, _) => if h : ∃ π : GamePlan F, DealIs (F := F) z.earlier π.deal ∧ PlanIs (F := F) z.plan π then
      (fun _ => y) <$> ask κ l (.echoPlan h.choose) else pure y
  | .planned _, _, (z, some (.ok r)) => do
    let some o ← ask κ l .openKey | pure y
    pure (z, some (.ok (plus r (opVals o))))
  | .opened x, .vouch _ ops _, _ => do
    let T ← fetch T₀ (commits κ (x.plan.makers.zip x.lots) ops)
    let .signer z := (under T).1 | pure (under T)
    let T ← fetch T [.h z.pk]
    (fun _ => under T) <$> ask κ l (.vouch (opsOf ops) (g.h ++ x.session.terms.bytes))
  | .signer x, .request req _ ctx M, _ => do
    let y := under (← fetch T₀ [.h (x.tr ++ Nilas.formatted ctx M)]); let v := number (req.take 4)
    match y.2 with
    | some (.ok _) => if x.nonces[v]!.stage = .Fresh then
        (fun _ => y) <$> ask κ l (.request v (Nilas.formatted ctx M) (padFrom Y.G.b (req.drop 4))) else pure y
    | _ => pure y
  | .signer _, .open req, (z, some (.ok r)) => do
    let some o ← ask κ l (.open (number (req.take 4))) | pure y
    pure (z, some (.ok (plus r (opVals o))))
  | .signer x, .answer req, _ => do
    let v := number (req.take 4); let ops := cut req 5 (51 * (g.f + 1)); let e := x.nonces[v]!
    let T ← fetch T₀ (commits κ (x.layout.lots g v) ops)
    let w := (x.layout.opened (tabled (based Y g.a) T κ x.session.sid) x.session.sid v ops (padFrom g.b e.sum)).2
    let T ← fetch T [.h (e.mu ++ w1Encode (ShortLived.steered g.row.radius.val g.a.2 (ShortLived.dec w)))]
    let T ← fetch T [.h (challenge (tabled (based Y g.a) T κ x.session.sid) g e.mu w).1]
    match (under T).2 with
    | some (.ok r) => do
      let z ← ask κ l (.answer v (opsOf (req.drop 5)))
      pure ((under T).1, some (.ok (plus r (List.ofFn (z.getD 0)))))
    | _ => (if Charges v (.signer x) (under T).1 then (fun _ => under T) <$> ask κ l (.answer v (opsOf (req.drop 5)))
        else pure (under T))
  | _, _, _ => pure y
def serves (pub : Bytes) : Local → Ask → Below Y (Local × Told × (Fin Y.n → Vals))
  | .joined x, .deal req => deals g κ l R x (bytes req.val)
  | x, c => (fun y => (y.1, y.2, nothing)) <$> acts g κ l x (c.call R l pub)
def relay (pub : Fin Y.n → Bytes) : (x : Move Y) → Hall Y Local → Below Y (x.Reply × Hall Y Local)
  | .point z, L => (·, L) <$> z.get
  | .sign i m, L => if Free i m then (·, L) <$> move (.base (.sign i m)) else pure (none, L)
  | .guess _, L => pure (none, L)
  | .ask κ l c, L => if l ∈ Y.C ∨ ¬ c.Fits then pure ((none, nothing), L) else do
    let R ← sample (unif (Fresh Y))
    let y ← serves (Y.group a (Y.listed a pub)) κ l R (pub l) (L.enter id .idle .gone κ l c) c
    if ¬ L.Admits κ c y.1 then pure ((none, nothing), L) else
    signed (fun m => move (.base (.sign l m))) c y.2 (L.leave id .gone κ l y.1 c) (L.leave id .gone κ l .gone c)
/-- The forgery in the model's values. E stands in for the parties of a card that does not pass. -/
def Output.read (o : Output) (E : Fin Y.G.D ↪ Party Y.G) : Forgery Y.G :=
  let x := bytes o.card.val; let t := (readTerms x 1952).toOption.getD (⟨0, 0, []⟩, 0); let d := g.f + 1
  ⟨Refine.Nilas.Code.keyOf (based Y g.a).mat (x.take 1952), g.h ++ t.1.bytes,
    if h : ∃ who : Fin Y.G.D ↪ Party Y.G, List.ofFn (fun j => (who j).val + 1) = numbers (cut x t.2 d) then h.choose else E,
    fun j => cut x (t.2 + d + g.sigLen * j.val) g.sigLen, Nilas.formatted (bytes o.ctx.val) (bytes o.M.val),
    o.sigs.map fun σ => sigOf (bytes σ.val)⟩
/-- The reduction runs the adversary once. -/
def toFull (E : Fin Y.G.D ↪ Party Y.G) (A : Adversary Y) : _root_.RangeKeys.Full.Adversary Y.G (eight Y.sam) := fun i =>
  (fun r => r.1.read (Y.group i.1 (Y.listed i.1 i.2)) E) <$> (A i).serve (relay i.1 i.2) ⟨fun _ _ => .idle, [], fun _ => none⟩

/-! ## The claim -/

def Move.isPoint : Move Y → Bool | .point _ => true | _ => false
def Move.isSent : Move Y → Bool | .ask .. | .sign .. => true | _ => false
/-- At most k calls of the tables, n requests to parties and identity keys, and m signatures. -/
def Bounded (A : Adversary Y) (k n m : ℕ) : Prop :=
  ∀ i, (A i).Calls Move.isPoint k ∧ (A i).Calls Move.isSent n ∧ Leaves (·.sigs.length ≤ m) (A i)
/-- **A forged signature or card against the code is one in the model**, unless a link fails. The reduction adds f + 3 calls of the
hashes for each move, and makes at most N + 5 other moves for it. -/
def Carried : Prop := ∀ (Y : Setting) E (A : Adversary Y), Y.Ok →
  chance A (·.1) ≤ ENNReal.ofReal (_root_.RangeKeys.Full.chance (toFull E A) Ending.Broken) + chance A (¬ ·.2) ∧
  ∀ k n m, Bounded A k n m → _root_.RangeKeys.Full.Asks (toFull E A) ((Y.n + 5) * n) m ∧
    ∀ i, Law.Calls Full.Move.isHash (toFull E A i) (k + (Y.f + 3) * n)
/-- **Draws.** On uniform bytes the sampler of the code has the model's law. -/
def Draws : Prop := ∀ Y : Setting, Y.Ok → (eight Y.sam).Fit
/-- The adversary sends requests under at most u names, at most n requests to parties and identity keys in all, and gives at most m signatures. -/
def Sends (A : Adversary Y) (u n m : ℕ) : Prop := ∀ i,
  _root_.RangeKeys.Lists.Names (G := Y.G) (fun | .ask κ .. => some κ | _ => none) (A i) u ∧ (A i).Calls Move.isSent n ∧
    Leaves (·.sigs.length ≤ m) (A i)
open _root_.RangeKeys _root_.RangeKeys.Lists in
/-- **The code is unforgeable** against classical adversaries, up to failed links, a forged identity key, MSIS, 1.004 times
the two instances of ML-DSA-65's own proof for each session, and 2^-249. E lists f parties, the corrupt ones among them. -/
def Secure : Prop := ∀ (Y : Setting) E' (A : Adversary Y) (E : Fin Y.G.f ↪ Party Y.G) k u n m, Y.Ok → (∀ j ∈ Y.C, j ∈ Set.range E) →
  Sends A u n m → (∀ i, (A i).Calls Move.isPoint k) → u ≤ 2 ^ 40 → 2 * (k + (Y.f + 3) * n) + Y.G.extra 0 ((Y.n + 5) * n) m ≤ 2 ^ 130 →
  let B := Full.toBase E (toFull E' A)
  chance A (·.1) ≤ chance A (¬ ·.2) + ENNReal.ofReal (outer B m + 1.004 * stockFew E B u Y.row.widths + 1 / 2 ^ 249)
open _root_.RangeKeys _root_.RangeKeys.Lists in
/-- **The same under the rules on oracles**, which quantum adversaries meet too. -/
def SecureRules : Prop := ∀ (Y : Setting) E' (A : Adversary Y) (E : Fin Y.G.f ↪ Party Y.G) W eS μ u n m (v : Rules), Y.Ok →
  (∀ j ∈ Y.C, j ∈ Set.range E) → Y.G.signer.Fit W eS μ → Sends A u n m → v.Bounds Move.isPoint A →
  let B := Full.toBase E (toFull E' A); let v' := v.under id ((Y.f + 3) * n); let c := Y.G.extra 0 ((Y.n + 5) * n) m
  chance A (·.1) ≤ chance A (¬ ·.2) + ENNReal.ofReal (liftFew v' 0 0 (outer B m + liftFew v' c
    (v'.collide 2 c (1 / 2 ^ 512) + v'.factor 1 c (2 ^ 512))
    (u * v'.set 2 (4 * Y.G.L + 8 * m + 4 + c) Y.G.L (Y.G.L * μ) + latticeFew E B u W eS)))
/-- The reduction passes a call of a table on. -/
def passOn (_ : Unit) : (x : Move Y) → Prog (Full.Move Y.G (eight Y.sam) ⊕ Empty) (Two Full.Move.Reply fun _ => Unit) x.Reply
  | .point z => z.get.via fun y => call (Sum.inl y) | .ask .. => pure (none, nothing) | .sign .. => pure none | .guess _ => pure none
/-- **The reduction keeps a quantum adversary quantum.** The game answers a call of a table from that table alone. Around a
quantum adversary, toFull is a quantum program with the same calls and layers, and f + 3 classical calls for each move. -/
def StaysQuantum : Prop := ∀ (Y : Setting) E, (∀ T a k grp, Law.Pointwise Move.isPoint (fun _ => true) 1 (host (Y := Y) T a k grp)) ∧
  ∃ (σ : Type) (ν : _) (first : _) (host : _) (last : _), Hop.Reduction ⟨σ, Empty, fun _ => Unit, ν, first, host, last⟩
    Move.isPoint Full.Move.isHash (toFull (Y := Y) E) (fun _ => ()) (fun _ => True) passOn [] 1 (Y.f + 3) 1

end Refine.RangeKeys.Code
