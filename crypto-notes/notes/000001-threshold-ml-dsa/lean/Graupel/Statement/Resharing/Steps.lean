import Graupel.Proof.WeightsSpec
import Graupel.Statement.Protocol
import Graupel.Statement.Reductions.Caller
import Graupel.Statement.Reductions.Commitments
import Shared.Circuit.Base1Graupel
/-! # Graupel across resharing: what an honest party does

The key moves along a line of committees that is fixed at the start. Committee r has the threshold t r, the parties 0 to
n r - 1 and the order number r, and committee 0 holds the dealt key. Each party of each committee is a machine of its
own. A set of T or more parties of an old committee moves the opening key to all parties of a later committee in seven
rounds, and the public key and the table stay. A new party that stores its share then signs by the steps of the signing
protocol. A party's code holds no key: it calls its key store, which keeps the ML-KEM key, the coin keys and the pair
keys. -/
noncomputable section
namespace Graupel.Reshare
open Classical Finset Function Common

/-! ## Committees, requests and values -/
/-- The committees 0 to last, with their thresholds and sizes. -/
structure Line where (last : ℕ) (t n : ℕ → ℕ)
/-- The place of a committee on the line. -/
abbrev Line.Place (L : Line) := Fin (L.last + 1)
/-- A machine is a party of one committee. -/
abbrev Seat (L : Line) := L.Place × Party
/-- ML-KEM-1024: the distribution of a key pair, the internal functions of FIPS 203, and the bytes of an encapsulation key.
encaps reads 32 bytes of coins. Its ciphertexts, in CT, are called capsules. -/
structure Kem where
  (EK DK CT : Type) (keygen : PMF (EK × DK)) (encaps : EK → Key → CT × Key) (decaps : DK → CT → Key) (encode : EK → Bytes)
/-- In a run, old party j has the number j, and new party i has the number 128 + i. -/
abbrev Number := Fin 256
/-- The number of old party `j`. -/
def oldNo (j : Party) : Number := j.castAdd 128
/-- The number of new party `i`. -/
def newNo (i : Party) : Number := i.natAdd 128
/-- The party that a number names in its committee. -/
def Number.party (k : Number) : Party := .ofNat 128 k
variable {L : Line} {E : Evaluator} {CT : Type} {α : Type}
/-- The old committee with the name of its group key, which is that key's hash, the old signers, and the new committee. -/
structure Request (L : Line) where (old : L.Place) (handle : Digest) (signers : Finset Party) (new : L.Place)
/-- R1 and R2: T or more old signers, and a later committee. -/
def Request.Admits (q : Request L) : Prop := (∀ j ∈ q.signers, j.val < L.n q.old) ∧ L.t q.old ≤ #q.signers ∧ q.old < q.new
/-- The number `k` names an old signer. -/
def Request.Old (q : Request L) (k : Number) : Prop := k.val < 128 ∧ k.party ∈ q.signers
/-- The number `k` names a party of the new committee. -/
def Request.New (q : Request L) (k : Number) : Prop := 128 ≤ k.val ∧ k.party.val < L.n q.new
/-- The machine that the number `k` names. -/
def Request.seat (q : Request L) (k : Number) : Seat L := (if k.val < 128 then q.old else q.new, k.party)
/-- Old signers make a key with each new party, and new parties with all others. Old pairs keep their keys. -/
def Request.Keyed (q : Request L) (me k : Number) : Prop := k ≠ me ∧ (q.New k ∨ q.Old k ∧ 128 ≤ me.val)
/-- Forty values modulo Q: the blinds of a dealt point, or the values of a list. -/
abbrev Values := Fin 40 → ZQ
/-- A dealt point: a share of the opening key with its 40 blinds. -/
abbrev Point := RQ × Values
/-- Forty vectors of 46,080 weights, one for each coefficient of the three phases of the encryptions of zero. -/
abbrev Weights := Fin 40 → Vec 180 ℤ
/-- Party `i` has the point `i + 1`. -/
def point (i : Party) : ZQ := (i.val + 1 : ℕ)
/-- The Lagrange weight at a of node j among the nodes S, which lie at the points x. -/
def basis {ι : Type} [DecidableEq ι] (x : ι → ZQ) (S : Finset ι) (a : ZQ) (j : ι) : ZQ :=
  ∏ k ∈ S.erase j, (a - x k) * Ring.inverse (x j - x k)
/-- The T - 1 lowest parties. -/
def low (T : ℕ) : Finset Party := {i | i.val + 1 < T}
/-- The value at party i of the polynomial of degree below T with the value c at 0 and s j at each low party j. -/
def through (T : ℕ) (c : Point) (s : Party → Point) (i : Party) : Point :=
  ∑ o ∈ insertNone (low T), basis (·.elim 0 point) (insertNone (low T)) (point i) o • o.elim c s
/-- A blind is a weighted sum of 27 draws from the table, of deviation about 2 ^ 74. -/
abbrev BlindBytes := Fin 27 → Fin 16 → Fin 256
/-- The value of a blind, from its bytes. -/
def blind (u : BlindBytes) : ℤ := ∑ j : Fin 27, (chainWeights 26 (542 * 2 ^ 61)).getD j 0 * tableScan (u j)
/-- The table's three encryptions of zero under the opening key. -/
def zeroRow (T : Table) (z : Fin 3) : Ciphertext := (zeroRows T.bodiesOk z, zeroRows T.halvesOk z)
/-- A new party's list: the weighted sums of its three phases c0 + c1 x, each under its blind. -/
def listOf (T : Table) (w : Weights) (p : Point) : Values := fun l => p.2 l + ∑ z : Fin 3, ∑ k : Fin (60 * 256),
  w l ⟨15360 * z + k, by omega⟩ * coefficients ((zeroRow T z).1 + (zeroRow T z).2 * p.1) k
/-- R4 and R5: all lists lie on the polynomial through the first T, and its values at 0 are below 2 ^ 85 in size. -/
def Passes (T N : ℕ) (l : Party → Values) : Prop :=
  let at' (a : ZQ) := ∑ j with j.val < T, basis point {j | j.val < T} a j • l j
  (∀ k : Party, k.val < N → l k = at' (point k)) ∧ ∀ v, |(at' 0 v).valMinAbs| < 2 ^ 85

/-! ## The hash, the PRF and the oracles -/
/-- The four uses of tags: on the run before a dealing and with it, on the view that fixes the weights, and on the handle
of the new sharing. -/
inductive TagName | joined | dealt | weights | stored
/-- A tag names the run, the pair with its lower number first, its use, its sender and a view. -/
structure TagIn where (rid : Digest) (lo hi : Number) (name : TagName) (sender : Number) (view : Digest)
/-- What a participant draws, under its coin key as an old signer and under the secret hk as a new party: its 64-byte
nonce for the run, its 40 blinds as a dealer, or its bytes for the weights as a new party. -/
inductive Draw | nonce | blinds | bytes
/-- The values of a draw. -/
abbrev Draw.Ans : Draw → Type | nonce | bytes => Digest | blinds => Fin 40 → BlindBytes
/-- The inputs of the PRF, those of signing among them. low and high are the capsules of the lower and the higher number. -/
inductive PrfIn (CT : Type)
  | base (x : PrfInput) | pair (a b : Number) (tid : Digest) (low high : CT) | tag (x : TagIn)
  | point (rid : Digest) (lo hi : Number) (pad : Bool)
  | draw (me : Number) (fresh : Seed) (d : Draw) (view : Digest)
  | capsule (me : Number) (fresh : Seed) (k : Number) (tid : Digest)
  | coinKey (handle record : Digest) | stored (rid : Digest) (i j : Party)
/-- The outputs of the PRF. -/
abbrev PrfIn.Ans : PrfIn CT → Type
  | base x => x.Ans | pair .. | tag _ | capsule .. | coinKey .. | stored .. => Key | point .. => Point | draw _ _ d _ => d.Ans
/-- The inputs of the hash that resharing adds. A committee is hashed with its order number and the keys of its parties,
and a request with the hashes of both committees. The name of the dealt key, the input sharing of signing, is the input
group with the table's hash as its handle, so these two meet only if a new handle equals that hash. -/
inductive RunInput (L : Line)
  | committee (T N order : ℕ) (keys : List Bytes) | task (name old new : Digest) (signers : Finset Party)
  | run (tid : Digest) (nonces : Number → Option Digest)
  | view (rid : Digest) (bytes : ByParty Digest) | handle (view : Digest) (lists : ByParty Values)
  | group (pub : Published) (T N : ℕ) (handle : Digest) | record (share : RQ) (keys : ByParty Key)
/-- The input that names a request, from the hashes of the committees. -/
def Request.task (q : Request L) (names : L.Place → Digest) : RunInput L := .task q.handle (names q.old) (names q.new) q.signers
/-- The hash function and the PRF, as fixed functions on the inputs of signing and of resharing. -/
structure Prims (E : Evaluator) (L : Line) (CT : Type) where
  (hash : HashInput E ⊕ RunInput L → Digest) (prf : Key → (x : PrfIn CT) → x.Ans)
/-- The same functions on the inputs of signing. -/
def Prims.base (F : Prims E L CT) : Primitives E := ⟨fun x => F.hash (.inl x), fun k x => F.prf k (.base x)⟩
/-- The random oracles of signing, and the oracle that gives the weights as bytes, for a run and the new parties' bytes. -/
abbrev Oracles := Oracle ⊕ Digest × ByParty Digest
/-- The answers. The weights come as 40 vectors of 46,080 bytes. -/
abbrev Oracles.Ans : Oracles → Type := Two Oracle.Ans fun _ => Fin 40 → Vec 180 (Fin 256)
/-- Each answer is uniform. -/
def Oracles.dist : (z : Oracles) → PMF z.Ans | .inl z => z.dist | .inr _ => unif _

/-! ## The key store -/
/-- A pair key: that of the stored share with party j, or that of run r with the participant k. -/
inductive Ref | held (j : Party) | made (r : ℕ) (k : Number)
/-- The calls to a key store: the PRF for signing under a stored key, a draw, a capsule (an ML-KEM ciphertext) to send,
the pair key from both capsules, the stream for a point, a tag, the test of a tag, and the keys to keep with a new
share. -/
inductive KeyCall (L : Line) (CT : Type)
  | sign (j : Party) (x : PrfInput) | draw (me : Number) (fresh : Seed) (d : Draw) (view : Digest)
  | send (r : ℕ) (me : Number) (fresh : Seed) (k : Number) (tid : Digest) (dest : Seat L)
  | link (r : ℕ) (me k : Number) (tid : Digest) (got : CT)
  | point (r : ℕ) (me k : Number) (rid : Digest) (pad : Bool)
  | tag (key : Ref) (x : TagIn) | test (key : Ref) (x : TagIn) (t : Key)
  | keep (r : ℕ) (rid handle : Digest) (share : RQ) (N : ℕ)
/-- The answers of the store. -/
abbrev KeyCall.Ans : KeyCall L CT → Type
  | sign _ x => x.Ans | draw _ _ d _ => d.Ans | send .. => CT | link .. | keep .. => Unit | point .. => Point
  | tag .. => Key | test .. => Bool
/-- The decapsulation key, the secret hk for a new party's coins, the keys of the stored share, where the party's own
place holds its coin key, the capsules that wait for an answer, and the keys of runs. -/
structure Ring (kem : Kem) where
  (dk : kem.DK) (hk : Key) (held : Party → Key) (sent : ℕ → Number → Option (kem.CT × Key)) (made : ℕ → Number → Key)
/-- Sets the entry for run `r` and participant `k`. -/
def put {β : Type} (f : ℕ → Number → β) (r : ℕ) (k : Number) (v : β) : ℕ → Number → β := update f r (update (f r) k v)
/-- The store of party i. An old signer draws under the coin key of its share, and a new party under hk. A pair key is
the XOR of one value under each ML-KEM secret. The coin key of a new share reads the handle and the hash of the record:
the share, and the stored pair keys with zero at the party's own place. -/
def Ring.answer {kem : Kem} (F : Prims E L kem.CT) (ek : Seat L → kem.EK) (i : Party) (x : KeyCall L kem.CT) (g : Ring kem) :
    x.Ans × Ring kem :=
  let coin (me : Number) := if me.val < 128 then g.held i else g.hk
  let key : Ref → Key | .held j => g.held j | .made r k => g.made r k
  match x with
  | .sign j x => (F.prf (g.held j) (.base x), g)
  | .draw me fresh d view => (F.prf (coin me) (.draw me fresh d view), g)
  | .send r me fresh k tid dest => let y := kem.encaps (ek dest) (F.prf (coin me) (.capsule me fresh k tid))
      (y.1, { g with sent := put g.sent r k (some y) })
  | .link r me k tid got => ((), (g.sent r k).elim g fun (c, mine) =>
      let half (s : Key) (a b : Number) := F.prf s (.pair a b tid (if me < k then c else got) (if me < k then got else c))
      { g with
        sent := put g.sent r k none, made := put g.made r k (xor (half mine me k) (half (kem.decaps g.dk got) k me)) })
  | .point r me k rid pad => (F.prf (g.made r k) (.point rid (min me k) (max me k) pad), g)
  | .tag ref x => (F.prf (key ref) (.tag x), g)
  | .test ref x t => (decide (F.prf (key ref) (.tag x) = t), g)
  | .keep r rid handle share N => let pair (j : Party) := F.prf (g.made r (newNo j)) (.stored rid (min i j) (max i j))
      let record := F.hash (.inr (.record share fun j => if j.val < N then some (if j = i then 0 else pair j) else none))
      ((), { g with held := fun j => if j = i then F.prf g.hk (.coinKey handle record) else pair j })

/-! ## The seven rounds -/
/-- A party's code calls a random oracle, the hash, or its key store. -/
inductive Ask (E : Evaluator) (L : Line) (CT : Type)
  | oracle (z : Oracles) | hash (x : HashInput E ⊕ RunInput L) | key (x : KeyCall L CT)
/-- The answers to these calls. -/
abbrev Ask.Ans : Ask E L CT → Type | oracle z => z.Ans | hash _ => Digest | key x => x.Ans
/-- The code of a party. -/
abbrev Steps (E : Evaluator) (L : Line) (CT : Type) := Prog (Ask E L CT) Ask.Ans
/-- The hash of an input of resharing. -/
def digestOf (x : RunInput L) : Steps E L CT Digest := call (Ask.hash (.inr x))
/-- A call to the key store. -/
def keys (x : KeyCall L CT) : Steps E L CT x.Ans := call (Ask.key x)
/-- What a participant keeps through a run: the request, its number, and the run's one fresh string. -/
structure Role (L : Line) where (q : Request L) (me : Number) (fresh : Seed)
/-- The state of a run of resharing: not started or ended, after round 1, after round 2, and for a new party after rounds
4, 5 and 6. -/
inductive Stage (L : Line)
  | idle | greeted (o : Role L) (tid nonce : Digest) | joined (o : Role L) (rid : Digest)
  | added (o : Role L) (rid : Digest) (p : Point) (bytes : Digest)
  | weighed (o : Role L) (rid view : Digest) (p : Point) (w : Weights)
  | listed (o : Role L) (rid view : Digest) (share : RQ) (list : Values)
/-- A machine apart from its keys. It knows the hash of each committee. It stores one share at most, with the state of signing. -/
structure Core (E : Evaluator) (L : Line) where
  (seat : Seat L) (table : Table) (names : L.Place → Digest) (held : Option (State E)) (runs : ℕ → Stage L)
/-- The coordinator's messages. -/
inductive Msg (CT : Type)
  | greetings (nonces : Number → Option Digest) (capsules : Number → Option CT)
  | tags (t : Number → Option Key) | points (x : ByParty Point) (t : Number → Option Key) | bytes (b : ByParty Digest)
  | lists (l : ByParty Values)
/-- What a participant sends. -/
inductive Reply (CT : Type)
  | refused | dropped
  | greeting (nonce : Digest) (capsules : Number → Option CT)
  | tags (t : Number → Option Key) | points (x : ByParty Point) (t : Number → Option Key) | bytes (b : Digest)
  | list (v : Values) | stored (t : Number → Option Key)
/-- Runs f at each place where p holds. -/
def whenever {n : ℕ} (p : Fin n → Prop) (f : Fin n → Steps E L CT α) : Steps E L CT (Fin n → Option α) :=
  each n fun k => if p k then some <$> f k else pure none
variable (c : Core E L) (r : ℕ) (o : Role L)
/-- Sets the state of run `r`. -/
def Core.put (x : Stage L) : Core E L := { c with runs := update c.runs r x }
/-- The key with participant `k`: that of this run if the pair makes one, and else the stored one. -/
def Role.ref (k : Number) : Ref := if o.q.Keyed o.me k then .made r k else .held k.party
/-- The input of a tag between the participant and `k`. -/
def Role.tagIn (rid : Digest) (name : TagName) (view : Digest) (k sender : Number) : TagIn :=
  ⟨rid, min o.me k, max o.me k, name, sender, view⟩
/-- The tags on a view to each other participant that P marks. -/
def Role.tags (P : Number → Prop) (rid : Digest) (name : TagName) (view : Digest) : Steps E L CT (Number → Option Key) :=
  whenever (fun k => P k ∧ k ≠ o.me) fun k => keys (.tag (o.ref r k) (o.tagIn rid name view k o.me))
/-- Whether t lists the tags that these participants owe. -/
def Role.heard (P : Number → Prop) (rid : Digest) (name : TagName) (view : Digest) (t : Number → Option Key) :
    Steps E L CT Prop := (fun y => On (fun k => P k ∧ k ≠ o.me) t ∧ ∀ k, y k ≠ some false) <$>
  whenever (fun k => P k ∧ k ≠ o.me) fun k => keys (.test (o.ref r k) (o.tagIn rid name view k k) ((t k).getD 0))
/-- Round 1: a nonce, and a capsule to each participant with which a key is made. -/
def greet (q : Request L) (me : Number) : Steps E L CT (Reply CT × Core E L) := do
  let fresh ← sample (unif Seed); let tid ← digestOf (q.task c.names); let nonce ← keys (.draw me fresh .nonce tid)
  let sent ← whenever (q.Keyed me) fun k => keys (.send r me fresh k tid (q.seat k))
  pure (.greeting nonce sent, c.put r (.greeted ⟨q, me, fresh⟩ tid nonce))
/-- Rounds 2 to 7, counted by the messages that a party sends. A failed test ends the run. -/
def advance (x : Msg CT) : Steps E L CT (Reply CT × Core E L) :=
  let stop := pure (.dropped, c.put r .idle)
  match c.runs r, x with
  -- 2: name the run by all nonces, form the pair keys, and tag the run to the old signers.
  | .greeted o tid nonce, .greetings u caps =>
    if On (fun k => o.q.Old k ∨ o.q.New k) u ∧ u o.me = some nonce ∧ On (o.q.Keyed o.me) caps then do
      let rid ← digestOf (.run tid u)
      let _ ← each 256 fun k => (caps k).elim (pure ()) fun got => keys (.link r o.me k tid got)
      (fun t => (.tags t, c.put r (.joined o rid))) <$> o.tags r o.q.Old rid .joined rid
    else stop
  -- 3: once all others have tagged the run, an old signer deals its weighted share with 40 blinds. The points of the low
  -- new parties are streams, and the other points travel under pads. Each new party gets a tag on the dealing.
  | .joined o rid, .tags t => if 128 ≤ o.me.val then stop else do
      if ← o.heard r (fun k => o.q.Old k ∨ o.q.New k) rid .joined rid t then do
        let T := L.t o.q.new; let b ← keys (.draw o.me o.fresh .blinds rid)
        let s ← whenever (·.val < L.n o.q.new) fun i => keys (.point r o.me (newNo i) rid (i ∉ low T))
        let v : Point := (lagrange o.q.signers o.me.party • c.held.elim 0 (·.secrets.share), fun l => blind (b l))
        (fun d => (.points (fun i => if i ∈ low T then none else (s i).map (through T v (fun j => (s j).getD 0) i + ·)) d,
          c.put r .idle)) <$> o.tags r o.q.New rid .dealt rid
      else stop
  -- 4: once all old signers have tagged their dealing, a new party adds its points, and sends fresh bytes.
  | .joined o rid, .points x t => let near := o.me.party ∈ low (L.t o.q.new)
    if 128 ≤ o.me.val ∧ On (fun j => j ∈ o.q.signers ∧ ¬ near) x then do
      if ← o.heard r o.q.Old rid .dealt rid t then do
        let s ← whenever (· ∈ o.q.signers) fun j => keys (.point r o.me (oldNo j) rid (¬ near))
        let b ← keys (.draw o.me o.fresh .bytes rid)
        pure (.bytes b, c.put r (.added o rid
          (∑ j ∈ o.q.signers, if near then (s j).getD 0 else (x j).getD 0 - (s j).getD 0) b))
      else stop
    else stop
  -- 5: the bytes of all new parties name the view and the weights, and the new parties tag the view.
  | .added o rid p b, .bytes x => if On (·.val < L.n o.q.new) x ∧ x o.me.party = some b then do
      let view ← digestOf (.view rid x); let w ← call (Ask.oracle (.inr (rid, x)))
      (fun t => (.tags t, c.put r (.weighed o rid view p fun l k => (w l k).val - 128))) <$> o.tags r o.q.New rid .weights view
    else stop
  -- 6: once all other new parties have tagged the view, send the list.
  | .weighed o rid view p w, .tags t => do
      if ← o.heard r o.q.New rid .weights view t then
        pure (.list (listOf c.table w p), c.put r (.listed o rid view p.1 (listOf c.table w p)))
      else stop
  -- 7: test the lists (R3 to R5), store the share under the name of the new group key, and tag the handle.
  | .listed o rid view share v, .lists l => let T := L.t o.q.new; let N := L.n o.q.new
    if On (·.val < N) l ∧ l o.me.party = some v ∧ Passes T N (fun k => (l k).getD 0) ∧ c.held.isNone then do
      let handle ← digestOf (.handle view l); let _ ← keys (.keep r rid handle share N)
      let name ← digestOf (.group c.table.toPublished T N handle)
      (fun t => (.stored t, { c.put r .idle with
        held := some ⟨⟨o.me.party, T, N, c.table, name, share, 0⟩, fun _ => .idle, fun _ => none⟩ })) <$>
        o.tags r o.q.New rid .stored handle
    else stop
  | _, _ => pure (.refused, c)
end Graupel.Reshare
