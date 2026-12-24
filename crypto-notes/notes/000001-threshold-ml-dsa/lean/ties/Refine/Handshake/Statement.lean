import Rust.Handshake.Funs
import Refine.Mldsa.Abs
import Refine.Mldsa.Statement.Listed
import Channels.Statement.Steps
/-! # The crate chain-handshake computes the steps of the game

Each claim says that the call returns on all incoming bytes, so it neither panics nor overflows, and gives its result.
One case is left out: the two steps that sign panic if the signer gives up on the string at hand.
The translation goes down to Keccak and ML-DSA. The seven calls of the module ext (ML-KEM, P-521 and a comparison) are
taken as functions that return, ECDH as one that gives a value on each point that passes the test, and the comparison as exact. Nothing here says that the others are ML-KEM-1024 and P-521. Two points are
outside the claims: each state serves one message, which rests on Rust's moves, and each draw has fresh entropy, which is the caller's duty. -/
noncomputable section
namespace Refine.Handshake
open Aeneas Aeneas.Std Result Rust Common Consensus Channels chain_handshake Fips204.Keccak

def key (a : Array U8 32#usize) : Key := ⟨bytes a.val, by simp⟩
def coordinate (a : Array U8 66#usize) : Channels.Coordinate := ⟨bytes a.val, by simp⟩
def encoded (a : Array U8 133#usize) : Channels.Point := ⟨bytes a.val, by simp⟩
def refusal : steps.Refusal → Refusal
  | .Length => .length | .EncapsulationKey => .key | .Signature => .signature | .Ciphertext => .ciphertext
  | .Confirmation => .confirmation
/-- Hedge and time, as they enter the expansion. -/
def aux (d : steps.Draw) : Bytes := bytes d.hedge.val ++ be 8 d.time.val

/-! ## The hashes, by FIPS 202 and SP 800-185 -/

/-- The first 96 bytes of a stream. -/
def three (f : ℕ → Fin 256) : Keys :=
  (.ofFn fun i => f i, .ofFn fun i => f (32 + i), .ofFn fun i => f (64 + i))
def derive (k : Key) (x : Bytes) : Keys := three (kmacXof256 k.1 x (ascii "pq-links/keys"))
/-- Blocks of a stream: 32 bytes from its start, 32 bytes from place a and 98 bytes from place b. -/
def parted (a b : ℕ) (f : ℕ → Fin 256) : Blocks :=
  (.ofFn fun i => f i, .ofFn fun i => f (a + i), .ofFn fun i => f (b + i))
/-- The first byte of the input picks the label. The theorems call this function once under each key. It reads the first
162 bytes of the stream, so that coins are the first 130. -/
def mac (e : Key) (x : Bytes) : Blocks :=
  parted 130 32 (kmacXof256 e.1 x.tail (ascii (if x.head? = some 0 then "pq-links/dialer-seed" else "pq-links/listener-coins")))
def stretch (s : Key) : Blocks := parted 32 64 (shake256 s.1)
/-- The blocks that a session draws for a call. The number of the party in the call is not read. -/
def blocks (c : Channels.Call) (d : steps.Draw) : Blocks := twoParts mac stretch (key d.entropy) (input c (aux d))

/-- The calls of ext return and compute the parts P, whose combiner is SHA3-256. ECDH gives a value on each point that passes the test, and is free on others. The comparison is exact. -/
structure Outside (X : Ext) (P : Channels.Parts) : Prop where
  (ekLen : P.inner.ekLen = 1568) (ctLen : P.inner.ctLen = 1568)
  pub : ∀ a, X.ext_mlkem_public a ⦃ r => bytes r.val = P.inner.pub (bytes a.val) ⦄
  enc : ∀ ek m, X.ext_mlkem_encaps ek m ⦃ r => match r with
    | some x => P.inner.valid (bytes ek.val) ∧ (bytes x.1.val, key x.2) = P.inner.enc (bytes ek.val) (bytes m.val)
    | none => ¬ P.inner.valid (bytes ek.val) ⦄
  dec : ∀ a c, X.ext_mlkem_decaps a c ⦃ r => key r = P.inner.dec (bytes a.val) (bytes c.val) ⦄
  point : ∀ y, X.ext_p521_valid y ⦃ r => r = true ↔ P.point (bytes y.val) ⦄
  dh : ∀ x y, P.point (bytes y.val) → X.ext_p521 x y ⦃ r => r.map coordinate = some (P.dh (bytes x.val) (bytes y.val)) ⦄
  base : ∀ x, X.ext_p521_base x ⦃ r => encoded r = P.base (bytes x.val) ⦄
  equal : ∀ a b, X.ext_equal a b ⦃ r => r = true ↔ a.val = b.val ⦄
  combine : ∀ k x, (P.combine k x).1 = sha3 32 (k.1 ++ x)

/-! ## The composite KEM -/

variable (P : Channels.Parts)
def IsSecret (s : composite.Secret) (seed : Bytes) : Prop := bytes s.mlkem.val = seed.take 64 ∧
  bytes s.scalar.val = seed.drop 64 ∧ encoded s.point = P.base (seed.drop 64)
abbrev Exchange := Array U8 98#usize → Array U8 133#usize → Result (Option (Array U8 66#usize))
/-- **The composite.** The three calls have the layout, the places of the test on points and the combiner of the composite, over the calls of ext. Under any ECDH f that refuses the draw and the point at hand, the call refuses. -/
def CompositeRefines : Prop := ∀ (X : Ext) (P : Channels.Parts), Outside X P →
  (∀ s, composite.generate s ⦃ r => IsSecret P r.1 (seedOf (stretch (key s))) ∧
    bytes r.2.val = (composite P).pub (seedOf (stretch (key s))) ⦄) ∧
  (∀ ek c, composite.encapsulate ek c ⦃ r => match r with
    | some x => (composite P).valid (bytes ek.val) ∧ (bytes x.1.val, key x.2) = (composite P).enc (bytes ek.val) (bytes c.val)
    | none => ¬ (composite P).valid (bytes ek.val) ⦄) ∧
  (∀ s seed ct, IsSecret P s seed → composite.decapsulate s ct ⦃ r => match r with
    | some k => (composite P).opens (bytes ct.val) ∧ key k = (composite P).dec seed (bytes ct.val)
    | none => ¬ (composite P).opens (bytes ct.val) ⦄) ∧
  (∀ (f : Exchange) (ek : Array U8 1701#usize) (c : Array U8 130#usize),
    (∀ x y, x.val = c.val.drop 32 → y.val = ek.val.drop 1568 → f x y = ok none) →
    @composite.encapsulate { X with ext_p521 := f } ek c ⦃ r => r = none ⦄) ∧
  ∀ (f : Exchange) (s : composite.Secret) (ct : Array U8 1701#usize), (∀ y, y.val = ct.val.drop 1568 → f s.scalar y = ok none) →
    @composite.decapsulate { X with ext_p521 := f } s ct ⦃ r => r = none ⦄

/-! ## The steps under any identity -/

/-- The bound on names, signatures and namespaces. Bodies stay below four times as much. -/
def cap : ℕ := 2 ^ 16
/-- The calls of the identity return on inputs within the bounds and compute I. The signer answers where `signs` holds. -/
structure Answers {T : Type} (inst : steps.Identity T) (me : T) (I : Identity) (signs : (ns msg : Bytes) → Prop) : Prop where
  (nameLen : I.«name».length ≤ cap) (sigLen : I.sigLen ≤ cap)
  own : inst.«name» me ⦃ r => bytes r.val = I.«name» ⦄
  len : inst.signature_len me ⦃ r => r.val = I.sigLen ⦄
  sign : ∀ ns m, ns.val.length ≤ 4 * cap → m.val.length ≤ 4 * cap → signs (bytes ns.val) (bytes m.val) →
    inst.sign me ns m ⦃ r => bytes r.val = I.sign (bytes ns.val) (bytes m.val) ∧ r.val.length ≤ cap ⦄
  verify : ∀ p ns m s, ns.val.length ≤ 4 * cap → m.val.length ≤ 4 * cap → inst.verify me p ns m s
    ⦃ r => r = true ↔ I.verify (bytes p.val) (bytes ns.val) (bytes m.val) (bytes s.val) ⦄

structure IsDialer (s : steps.Dialer) (ns peer seed : Bytes) : Prop where
  (ns_eq : bytes s.namespace.val = ns) (short : ns.length ≤ cap) (peer : bytes s.listener.val = peer)
  (secret : IsSecret P s.secret seed) (ek : bytes s.ek.val = (composite P).pub seed)
def keys (k : steps.Keys) : Keys := (key k.confirm_listener, key k.confirm_dialer, key k.session)
structure IsListener (s : steps.Listener) (ns peer body : Bytes) (k : Keys) : Prop where
  (ns_eq : bytes s.namespace.val = ns) (short : ns.length ≤ cap) (peer : bytes s.dialer.val = peer)
  (body_eq : bytes s.body.val = body) (small : body.length ≤ 4 * cap) (keys : keys s.keys = k)
/-- Both results refuse for one reason, or both pass with related values. -/
def Same {α β : Type} (rel : α → β → Prop) : core.result.Result α steps.Refusal → Except Refusal β → Prop
  | .Ok a, .ok b => rel a b
  | .Err e, .error e' => refusal e = e'
  | _, _ => False

/-- **The four steps** compute those of `Channels.Statement.Steps`, if the signer answers on the one string that a step signs. -/
def Refines : Prop := ∀ (X : Ext) (P : Channels.Parts) (T : Type) (inst : steps.Identity T) (me : T) (I : Identity) signs,
    Outside X P → Answers inst me I signs →
  (∀ ns peer draw, ns.val.length ≤ cap → peer.val.length ≤ cap → steps.dial_start ns peer draw ⦃ r =>
    let seed := seedOf (blocks (.dial 0 (bytes ns.val) (bytes peer.val)) draw)
    IsDialer P r.1 (bytes ns.val) (bytes peer.val) seed ∧ bytes r.2.val = (composite P).pub seed ⦄) ∧
  (∀ ns peer syn draw, ns.val.length ≤ cap →
    let step := listenStart (composite P) derive I (bytes ns.val) (bytes peer.val) (bytes syn.val)
      (coinsOf (blocks (.listen 0 (bytes ns.val) (bytes peer.val) (bytes syn.val)) draw))
    (∀ b, step = .ok b → signs (bytes ns.val ++ listenerLabel) b.1) → steps.listen_start inst me ns peer syn draw ⦃ r =>
      Same (fun a b => IsListener a.1 (bytes ns.val) (bytes peer.val) b.1 b.2.1 ∧ bytes a.2.val = b.2.2) r step ⦄) ∧
  (∀ s ns peer seed msg, IsDialer P s ns peer seed →
    let step := dialEnd (composite P) derive I ns peer seed (bytes msg.val)
    (∀ b, step = .ok b → signs (ns ++ dialerLabel) (peer ++ I.«name» ++ (composite P).pub seed ++ (bytes msg.val).take 1701)) →
    steps.dial_end inst me s msg ⦃ r => Same (fun a b => bytes a.1.val = b.1 ∧ key a.2 = b.2) r step ⦄) ∧
  (∀ s ns peer body k msg, IsListener s ns peer body k → steps.listen_end inst me s msg ⦃ r =>
    Same (fun a b => key a = b) r (listenEnd I ns peer body k (bytes msg.val)) ⦄) ∧
  ∀ k, steps.SessionKey.bytes k ⦃ r => r = k ⦄

/-! ## The ML-DSA-65 identity -/

open Fips204 Refine.Mldsa
/-- What the deterministic signer of the standards' suite gives on a string. -/
def signed (sk x : Bytes) : Option Bytes :=
  (unformat x).bind fun y => (Fips204.sign ml65 Fips204.real used sk y.2 y.1 (List.replicate 32 0)).join
/-- The standards' suite with the test on listed keys: no signature counts under a key in which more than 96 coefficients of
t1 are 0 or 1023. -/
def screened : Suite := { Consensus.standard used deterministic with
  verify pk m sig := decide (Filled ml65 pk) && (Consensus.standard used deterministic).verify pk m sig }
/-- The setting of the crate: cSHAKE256, deterministic ML-DSA-65 after the test, the composite over P and KMACXOF256. -/
def setting (digests : Bool) : Channels.Setting := ⟨screened, composite P, digests, derive⟩
def identity (digests : Bool) (pk sk : Bytes) : Identity :=
  (setting P digests).identity (if digests then 5261 else 3309) pk fun x => (signed sk x).getD []
structure IsStock (me : forms.Stock) (digests : Bool) (pk sk : Bytes) : Prop where
  (form : me.digest = digests) (set : me.key.set = .MlDsa65) (set' : me.expanded.set = .MlDsa65)
  (signing : IsSigning me.key sk) (expanded : IsPublic me.expanded pk) (pub : bytes me.public.val = pk)
  made : ∃ seed, keyGen ml65 Fips204.real used seed = some (pk, sk)
abbrev stock := forms.Stock.Insts.Chain_handshakeStepsIdentity

/-- **The identity.** `Stock::new` gives the keys of FIPS 204. Its four calls compute the identity of the game at this
suite, in both forms, and the signer answers where ML-DSA.Sign does. The hedge is cSHAKE256. -/
def StockRefines : Prop :=
  (∀ seed digests, forms.Stock.new .MlDsa65 seed digests ⦃ r => ∀ me ∈ r, ∃ pk sk,
    keyGen ml65 Fips204.real used (bytes seed.val) = some (pk, sk) ∧ IsStock me digests pk sk ⦄) ∧
  (∀ P me digests pk sk, IsStock me digests pk sk →
    Answers stock me (identity P digests pk sk) fun ns m => (signed sk (frame ns m)).isSome) ∧
  (∀ P digests sk x, (setting P digests).sign sk x = pure (signed sk x)) ∧
  ∀ s, hash.hedge s ⦃ r => bytes r.val = List.ofFn fun i : Fin 32 => cshake256 (ascii "pq-links/hedge") (bytes s.val) i ⦄
/-- **The test helps no forger.** Each forger of this suite is a forger of the standards' suite with at least the same chance. -/
def NoEasier : Prop := ∀ B, screened.euf B ≤ (Consensus.standard used deterministic).euf B

/-! ## The code and the game -/

def sent {α : Type} (f : α → Bytes) : core.result.Result α steps.Refusal → Option Bytes
  | .Ok a => some (f a)
  | .Err _ => none
/-- **The code replies as the honest party of the game.** Party i holds the key of a `Stock` identity whose signer answers.
Each step gives the reply of the game's call on the same draw or message, leaves a state that matches the new session,
and accepts the key that the session accepts. A message of another length is refused. -/
def CodeRunsGame : Prop := ∀ (X : Ext) (P : Channels.Parts) (me : forms.Stock) digests pk sk (n m i : ℕ) fake (st : Channels.State),
    Outside X P → IsStock me digests pk sk → st.pks[i]? = some pk →
  let G := setting P digests
  let len := if digests then 5261 else 3309
  let play (y : Blocks) := answer G n m (signer (fun x => (signed sk x).getD []) i) (boxOf G (pure y)) fake
  let answers (s : Session) (label ct : Bytes) := (signed sk (s.signed label ct)).isSome
  (∀ ns peer draw, ns.val.length ≤ cap → peer.val.length ≤ cap → st.sessions.length < n →
    let c := Channels.Call.dial i (bytes ns.val) (bytes peer.val)
    steps.dial_start ns peer draw ⦃ r => ∃ s, play (blocks c draw) c st = pure (some (bytes r.2.val), st.add s) ∧
      IsDialer P r.1 s.ns s.peer s.secret ∧ s.ek = G.pub s.secret ⦄) ∧
  (∀ ns peer syn draw, ns.val.length ≤ cap → st.sessions.length < n →
    let c := Channels.Call.listen i (bytes ns.val) (bytes peer.val) (bytes syn.val)
    (∀ r s ct, play (blocks c draw) c st = pure (r, st.add s) → s.ct = some ct → answers s listenerLabel ct) →
    steps.listen_start stock me ns peer syn draw ⦃ r => ∃ st', play (blocks c draw) c st = pure (sent (fun a => bytes a.2.val) r, st') ∧
      ∀ a, r = .Ok a → ∃ s ct k, st' = st.add s ∧ s.ct = some ct ∧ s.keys = some k ∧
        IsListener a.1 s.ns s.peer (s.body ct) k ⦄) ∧
  ∀ y a s (msg : Slice U8), st.sessions[a]? = some s → s.owner = i → s.me = Channels.«name» G pk → s.ended = none → ¬ s.accepted →
    let x := bytes msg.val
    (∀ d, s.dialer = true → IsDialer P d s.ns s.peer s.secret → s.ek = G.pub s.secret → answers s dialerLabel (x.take 1701) →
      steps.dial_end stock me d msg ⦃ r => (x.length ≠ 1701 + len + 32 → r = .Err .Length) ∧ (x.length = 1701 + len + 32 → ∃ st',
        play y (.synAck a (x.take 1701) ((x.drop 1701).take len) (x.drop (1701 + len))) st =
          pure (sent (fun a => bytes a.1.val) r, st') ∧ ∀ k, Accepts st' a k ↔ ∃ out, r = .Ok out ∧ key out.2 = k) ⦄) ∧
    ∀ l ct k, s.dialer = false → s.ct = some ct → s.keys = some k → IsListener l s.ns s.peer (s.body ct) k →
      steps.listen_end stock me l msg ⦃ r => (x.length ≠ len + 32 → r = .Err .Length) ∧ (x.length = len + 32 → ∃ st',
        play y (.ack a (x.take len) (x.drop len)) st = pure (sent (fun _ => []) r, st') ∧
          ∀ k, Accepts st' a k ↔ ∃ out, r = .Ok out ∧ key out = k) ⦄

end Refine.Handshake
