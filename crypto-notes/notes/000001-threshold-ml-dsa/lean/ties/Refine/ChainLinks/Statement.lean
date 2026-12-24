import Rust.ChainLinks.Funs
import Refine.Handshake.Statement
/-! # The crate chain-links computes the identities of the handshake

The crate puts ML-DSA keys under Commonware's signing traits and the steps of chain-handshake on its streams. Its rules
lie in identity.rs and frames.rs, which are translated down to Keccak and ML-DSA. Each claim says that the call returns,
so it neither panics nor overflows, and gives its result, at each of the three parameter sets. Three calls can panic, and
the claims say when: making a key whose generation passes a bound of FIPS 204, signing under the library's trait if no
signature comes, and reading the signer of a value shorter than a key, which neither decoding nor signing gives.

**Outside.** identity/library.rs holds the library's traits: most methods hand over to a call of identity.rs, and
decoding, the spread of a batch over threads, the atomic mark, text, hashing for tables and the draw of a seed lie there.
stream.rs holds the order of sends and reads, the arguments that it gives to the steps and to frames.rs (the Syn, and the
sizes of a name and a signature), the draw from source and clock, and the record layer. As in
Refine.Handshake, ML-KEM and P-521 are any functions that return, ECDH gives a value on each point that passes the test, the comparison of confirmations is taken as exact, and
the namespaces and names of handshakes have at most 65,536 bytes. Wiping, time and faults of the machine are not
modelled: a second signing equals the first, so no claim shows that each signature is made twice.

**The mark** of the claims is the value that one call reads at its start and hands back. No claim carries it from one call
to the next, which library.rs does. The mark is read when a signing begins, so one that is under way leaves even if another thread sets the mark.
A sound signer that gives up sets the mark too, which ends all signing of the process, votes included. No claim bounds the
chance of that. By the heuristic rates of FIPS 204, Table 1, it lies below 2^-300 for each string.

**Duties of the caller.** Each state serves one message, each draw has fresh entropy, and outside the handshake nothing is
signed under a namespace that ends in one of its three labels (duty 2 of specs/pq-links.md). No call refuses such a namespace: there the code signs, and the game's party refuses. The key
signs through these calls alone, and the signature behind the hedge is shown to nobody. The claims on the game speak of
single steps, and take namespaces and messages of other uses up to 2^18 bytes. No bound of the game is carried to the code, and no claim rests on the hedge.

**Read by hand.** The section on Hybrid writes out the four calls that stream.rs gives to the steps. The test twin.rs holds
Hybrid against the identity Stock of chain-handshake, which computes the same identity at ML-DSA-65, and decoding against
the test of length. The cell that keeps the expansion of a key is read as lean/ties/Rust/ChainLinks/Models/Once.lean says. The premise Cached holds
since PublicKey::expanded is the one function that fills the cell, which a test of the source counts. -/
noncomputable section
namespace Refine.ChainLinks
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Common Consensus Channels Fips204 Refine.Mldsa Refine.Handshake
open mldsa chain_handshake chain_links chain_links.identity

/-! ## The specification: the section Identities of specs/pq-links.md -/

section
variable (set : params.Set)
/-- The signed string: the length of the namespace, the namespace and the message. -/
def framed (ns m : Bytes) : Bytes := varint ns.length ++ ns ++ m
def nameOf (pk : Bytes) : Bytes := List.ofFn fun i : Fin 48 => Keccak.cshake256 (ascii "pq-links/name") pk i
/-- Deterministic Sign under the empty context string. It gives none if 1,000 attempts fail or a sampler passes its bound. -/
def signature (sk ns m : Bytes) : Option Bytes :=
  (Fips204.sign (par set) Fips204.real used sk (framed ns m) [] (List.replicate 32 0)).join
/-- The key passes the test on listed keys, and Verify under the empty context string accepts within the code's bounds on loops. -/
def Valid (pk ns m sig : Bytes) : Prop := Filled (par set) pk ∧
  Fips204.verify (par set) Fips204.real used pk (framed ns m) sig [] = some (some true)
/-- The check of the digest form: the carried key has this name, and the rest verifies under it. -/
def ValidNamed (peer ns m s : Bytes) : Prop :=
  nameOf (s.take (par set).pkLen) = peer ∧ Valid set (s.take (par set).pkLen) ns m (s.drop (par set).pkLen)
/-- The identity of a key pair in the digest form or the whole-key form. -/
def form (digests : Bool) (pk sk : Bytes) : Channels.Identity where
  «name» := if digests then nameOf pk else pk
  sigLen := if digests then (par set).pkLen + (par set).sigLen else (par set).sigLen
  sign ns m := (if digests then pk else []) ++ (signature set sk ns m).getD []
  verify := if digests then ValidNamed set else Valid set
open Classical in
/-- What may leave a signer whose halves are sk and pk: the signature, if it verifies under pk. -/
def released (pk sk ns m : Bytes) : Option Bytes := (signature set sk ns m).filter fun s => Valid set pk ns m s
/-- What a signer gives, and the mark after it: nothing under the mark, and the mark is set if no signature comes. -/
def underMark (mark : Bool) (made : Option Bytes) : Option Bytes × Bool := if mark then (none, true) else (made, made.isNone)
end

/-! ## Rust values as bytes -/

variable {L : Type} (lv : Level L) (set : params.Set)
/-- The constants of the level are those of the set. -/
structure IsLevel : Prop where
  set_eq : lv.SET = ok set
  key : lv.KEY ⦃ n => n.val = (par set).pkLen ⦄
  signature : lv.SIGNATURE ⦃ n => n.val = (par set).sigLen ⦄
def ofKey (k : PublicKey L) : Bytes := bytes k.1.val.bytes.val
def ofSignature (s : Signature L) : Bytes := bytes s.1.val.val.val
def ofName (n : Name L) : Bytes := bytes n.1.val
def ofNamed (s : NamedSignature L) : Bytes := bytes s.1.val.val.val
/-- The cell of the key is empty, or holds what expand gives on the key's bytes. -/
def Cached (k : PublicKey L) : Prop :=
  ∀ v ∈ k.1.val.expanded.held, forms.expand set (alloc.vec.Vec.deref k.1.val.bytes) = ok v
/-- The key holds the halves sk and pk, which need not belong together, and its cell agrees with pk. -/
structure Holds (me : PrivateKey L) (pk sk : Bytes) : Prop where
  (set_eq : me.val.signing.set = set) (signing : IsSigning me.val.signing sk)
  (pub : ofKey me.val.public = pk) (cached : Cached set me.val.public)
structure IsPrivate (me : PrivateKey L) (seed pk sk : Bytes) : Prop extends Holds set me pk sk where
  made : keyGen (par set) Fips204.real used seed = some (pk, sk)
  seed : bytes me.val.seed.val.val = seed
  filled : Filled (par set) pk
structure IsNamed (me : NamedKey L) (seed pk sk : Bytes) : Prop where
  (key : IsPrivate set me.key seed pk sk) (named : ofName me.name = nameOf pk)
/-- Namespaces and messages have at most 2^30 bytes each. -/
def Short (s : Slice U8) : Prop := s.val.length ≤ 2 ^ 30

/-! ## The calls of identity.rs -/

def Levels : Prop :=
  IsLevel MlDsa44.Insts.Chain_linksIdentityLevel .MlDsa44 ∧ IsLevel MlDsa65.Insts.Chain_linksIdentityLevel .MlDsa65 ∧
    IsLevel MlDsa87.Insts.Chain_linksIdentityLevel .MlDsa87 ∧ NAME.val = 48 ∧ SEED.val = 32

/-- A type whose values show their bytes, are copied whole, and are compared by their bytes as in a dictionary. The other
methods of these traits are the library's own. -/
structure ByBytes {T : Type} (read : T → Bytes) (d : core.ops.deref.Deref T (Slice U8)) (c : core.clone.Clone T)
    (o : core.cmp.Ord T) : Prop where
  deref : ∀ a, d.deref a ⦃ s => bytes s.val = read a ⦄
  clone : ∀ a, c.clone a ⦃ b => b = a ⦄
  eq : ∀ a b, o.eqInst.partialEqInst.eq a b ⦃ r => r = true ↔ read a = read b ⦄
  cmp : ∀ a b, o.cmp a b ⦃ r => r = compare (read a) (read b) ⦄
  partial_cmp : ∀ a b, o.partialOrdInst.partial_cmp a b ⦃ r => r = some (compare (read a) (read b)) ⦄
  rest : let e : core.cmp.PartialEq T T := { eq := o.eqInst.partialEqInst.eq }
    c = { clone := c.clone } ∧ o = { eqInst := { partialEqInst := e }, cmp := o.cmp
                                     partialOrdInst := { partialEqInst := e, partial_cmp := o.partialOrdInst.partial_cmp } }

/-- Keys, names and signatures are their bytes. -/
def Values : Prop :=
  (∀ v, PublicKey.new lv v ⦃ k => ofKey k = bytes v.val ∧ k.1.val.expanded.held = none ⦄) ∧
  (∀ v, Signature.new lv v ⦃ s => ofSignature s = bytes v.val ⦄) ∧
  (∀ a, Name.new lv a ⦃ n => ofName n = bytes a.val ⦄) ∧
  (∀ v, NamedSignature.new lv v ⦃ s => ofNamed s = bytes v.val ⦄) ∧
  ByBytes ofKey (PublicKey.Insts.CoreOpsDerefDerefSliceU8 lv) (PublicKey.Insts.CoreCloneClone lv)
    (PublicKey.Insts.CoreCmpOrd lv) ∧
  ByBytes ofSignature (Signature.Insts.CoreOpsDerefDerefSliceU8 lv) (Signature.Insts.CoreCloneClone lv)
    (Signature.Insts.CoreCmpOrd lv) ∧
  ByBytes ofName (Name.Insts.CoreOpsDerefDerefSliceU8 lv) (Name.Insts.CoreCloneClone lv) (Name.Insts.CoreCmpOrd lv) ∧
  ByBytes ofNamed (NamedSignature.Insts.CoreOpsDerefDerefSliceU8 lv) (NamedSignature.Insts.CoreCloneClone lv)
    (NamedSignature.Insts.CoreCmpOrd lv)

/-- A seed gives the keys of FIPS 204, if they pass the test on listed keys, or the call panics. The other calls read parts of a key, name it and expand it. -/
def Keys : Prop :=
  (∀ seed, match keyGen (par set) Fips204.real used (bytes seed.val) with
    | some (pk, sk) => PrivateKey.new lv seed ⦃ me => (Filled (par set) pk → IsPrivate set me (bytes seed.val) pk sk) ∧ pk.length = (par set).pkLen ⦄
    | none => PrivateKey.new lv seed = fail .panic) ∧
  (∀ me : PrivateKey L, PrivateKey.seed lv me ⦃ s => s = me.val.seed.val ⦄ ∧ PrivateKey.public lv me ⦃ k => k = me.val.public ⦄ ∧
    PrivateKey.Insts.CoreCloneClone.clone lv me ⦃ c => c = me ⦄ ∧
    NamedKey.Insts.CoreConvertFromPrivateKey.from lv me ⦃ n => n.key = me ∧ ofName n.name = nameOf (ofKey me.val.public) ⦄) ∧
  (∀ me : NamedKey L, NamedKey.public lv me ⦃ n => n = me.name ⦄ ∧ NamedKey.Insts.CoreCloneClone.clone lv me ⦃ c => c = me ⦄) ∧
  ∀ k, PublicKey.name lv k ⦃ n => ofName n = nameOf (ofKey k) ⦄ ∧
    (Cached set k → PublicKey.expanded lv k = if Filled (par set) (ofKey k) then
      verify.PublicKey.expand set (alloc.vec.Vec.deref k.1.val.bytes) else ok none)

/-- Both signers give the signature of FIPS 204 if it verifies under their own public key, and else set the mark. Under
the mark they give nothing. What leaves has the length of its type and passes the check of its form, under pk or the name
of pk, and under the keys of a seed that pass the test each signature leaves. -/
def Signs : Prop := ∀ pk sk (mark : Bool) ns m, Short ns → Short m →
  let out := released set pk sk (bytes ns.val) (bytes m.val)
  (∀ me, Holds set me pk sk →
    PrivateKey.signed lv me mark ns m ⦃ r => (r.1.map ofSignature, r.2) = underMark mark out ⦄) ∧
  (∀ me : NamedKey L, Holds set me.key pk sk →
    NamedKey.signed lv me mark ns m ⦃ r => (r.1.map ofNamed, r.2) = underMark mark (out.map (pk ++ ·)) ⦄) ∧
  (∀ s ∈ out, pk.length = (par set).pkLen ∧ s.length = (par set).sigLen ∧
    ValidNamed set (nameOf pk) (bytes ns.val) (bytes m.val) (pk ++ s)) ∧
  ∀ seed, keyGen (par set) Fips204.real used seed = some (pk, sk) → Filled (par set) pk → out = signature set sk (bytes ns.val) (bytes m.val)

/-- The checks take keys and signatures of any bytes. The signer is read from a value that is long enough to carry a key,
and the call panics on a shorter one. The verdicts of a batch pass if there is one and all are true. -/
def Checks : Prop :=
  (∀ ns m, Short ns → Short m →
    (∀ k s, Cached set k →
      PublicKey.passes lv k ns m s ⦃ r => r = true ↔ Valid set (ofKey k) (bytes ns.val) (bytes m.val) (ofSignature s) ⦄) ∧
    (∀ n s, Name.passes lv n ns m s ⦃ r => r = true ↔ ValidNamed set (ofName n) (bytes ns.val) (bytes m.val) (ofNamed s) ⦄) ∧
    ∀ s, if (par set).pkLen ≤ (ofNamed s).length then NamedSignature.signer lv s ns m ⦃ r =>
      ∀ x, r.map ofName = some x ↔ ValidNamed set x (bytes ns.val) (bytes m.val) (ofNamed s) ⦄
      else NamedSignature.signer lv s ns m = fail .panic) ∧
  ∀ v, all_pass v ⦃ r => r = true ↔ v.val ≠ [] ∧ ∀ b ∈ v.val, b = true ⦄

/-- **The identities.** At each level the calls compute the specification. -/
def Claim : Prop := Levels ∧ ∀ (L : Type) (lv : Level L) set, IsLevel lv set →
  Values lv ∧ Keys lv set ∧ Signs lv set ∧ Checks lv set

/-! ## The calls of frames.rs, under any identity -/

/-- **Frames.** The hedge is the hash of the signature on the empty message under its label. The first flight is the own
name and then the Syn. For names of a bytes and signatures of b bytes the bounds are the lengths of the four messages, and
the steps accept these lengths alone. -/
def Frames : Prop :=
  (∀ (T : Type) (inst : steps.Identity T) (me : T) (I : Channels.Identity) signs, Handshake.Answers inst me I signs →
    (signs (ascii "pq-links/hedge") [] → frames.hedge inst me ⦃ r => bytes r.val = List.ofFn fun i : Fin 32 =>
      Keccak.cshake256 (ascii "pq-links/hedge") (I.sign (ascii "pq-links/hedge") []) i ⦄) ∧
    ∀ syn, frames.opening inst me syn ⦃ r => r.val.map (bytes ·.val) = [I.name, bytes syn.val] ⦄) ∧
  (∀ a b : Usize, b.val ≤ cap → frames.bounds a b ⦃ r => if a.val < 2 ^ 32 then ∃ x, r = .Ok x ∧ x.hello.val = a.val ∧
    x.syn.val = 1701 ∧ x.syn_ack.val = 1701 + b.val + 32 ∧ x.ack.val = b.val + 32 else r = .Err .Length ⦄) ∧
  (∀ n : Usize, frames.bound n ⦃ r => if n.val < 2 ^ 32 then ∃ b, r = .Ok b ∧ b.val = n.val else r = .Err .Length ⦄) ∧
  ∀ X P (I : Channels.Identity) kdf ns peer x y k msg, Outside X P →
    ((∃ r, listenStart (composite P) kdf I ns peer msg x = .ok r) → peer.length = I.name.length ∧ msg.length = 1701) ∧
    ((∃ r, dialEnd (composite P) kdf I ns peer x msg = .ok r) → msg.length = 1701 + I.sigLen + 32) ∧
    ((∃ r, listenEnd I ns peer y k msg = .ok r) → msg.length = I.sigLen + 32)

/-! ## Hybrid, read by hand

stream.rs gives the steps an identity over any signer S: the bytes of its public key, the size of its signatures, the
bytes of Signer::sign, and Verifier::verify on a name and a signature that decode. Here S is PrivateKey or NamedKey, and
each trait method is replaced by the call to which library.rs hands it. -/

/-- DecodeExt::decode on these types: read_cfg takes exactly the size of the type, and a rest is refused. -/
def decode {T : Type} (size : Result Usize) (make : alloc.vec.Vec U8 → Result T) (s : Slice U8) : Result (Option T) := do
  let n ← size
  if s.val.length = n.val then do let x ← make ⟨s⟩; ok (some x) else ok none
def decodeName (s : Slice U8) : Result (Option (Name L)) :=
  if h : s.val.length = 48 then do let n ← Name.new lv (.from s.val h); ok (some n) else ok none
/-- library::marked, on the value that the mark has when the call begins: it panics under the mark, and unless a signature
comes. The value that it writes back is not read here. -/
def marked {T : Type} (sign : Bool → Result (Option T × Bool)) (mark : Bool) : Result T := do
  let r ← sign mark
  match mark, r.1 with
  | false, some x => ok x
  | _, _ => fail .panic
/-- The bytes of a value, by Deref and to_vec. -/
def shown {T : Type} (d : core.ops.deref.Deref T (Slice U8)) (x : Result T) : Result (alloc.vec.Vec U8) := do
  let x ← x
  let s ← d.deref x
  ok ⟨s⟩
/-- Both decode, and the check passes. -/
def both {N S : Type} (peer : Result (Option N)) (sig : Result (Option S)) (check : N → S → Result Bool) : Result Bool := do
  let peer ← peer
  let sig ← sig
  match peer, sig with
  | some peer, some sig => check peer sig
  | _, _ => ok false

/-- Hybrid over PrivateKey, with the mark of the process. -/
def whole : steps.Identity (PrivateKey L × Bool) where
  «name» me := shown (PublicKey.Insts.CoreOpsDerefDerefSliceU8 lv) (PrivateKey.public lv me.1)
  signature_len _ := lv.SIGNATURE
  sign me ns m := shown (Signature.Insts.CoreOpsDerefDerefSliceU8 lv) (marked (PrivateKey.signed lv me.1 · ns m) me.2)
  verify _ peer ns m sig := both (decode lv.KEY (PublicKey.new lv) peer) (decode lv.SIGNATURE (Signature.new lv) sig)
    fun peer sig => PublicKey.passes lv peer ns m sig
/-- Hybrid over NamedKey. -/
def named : steps.Identity (NamedKey L × Bool) where
  «name» me := shown (Name.Insts.CoreOpsDerefDerefSliceU8 lv) (NamedKey.public lv me.1)
  signature_len _ := do let a ← lv.KEY; let b ← lv.SIGNATURE; a + b
  sign me ns m := shown (NamedSignature.Insts.CoreOpsDerefDerefSliceU8 lv) (marked (NamedKey.signed lv me.1 · ns m) me.2)
  verify _ peer ns m sig := both (decodeName lv peer)
    (decode (do let a ← lv.KEY; let b ← lv.SIGNATURE; a + b) (NamedSignature.new lv) sig)
    fun peer sig => Name.passes lv peer ns m sig

/-- **Hybrid is the identity of the specification.** While the mark is not set, it meets in both forms and at each level
the premise under which the four steps compute theirs (Refine.Handshake.refines), and its signer panics where Sign gives
up. Under the mark it checks as before, and its signer panics on each input. The size of its names, from which stream.rs
forms the bound on Hello, is their length. -/
def Wraps : Prop := ∀ (L : Type) (lv : Level L) set seed pk sk, IsLevel lv set →
  let signs (ns m : Bytes) : Prop := (signature set sk ns m).isSome
  (∀ me, IsPrivate set me seed pk sk → Handshake.Answers (whole lv) (me, false) (form set false pk sk) signs ∧
    Handshake.Answers (whole lv) (me, true) (form set false pk sk) (fun _ _ => False) ∧
    lv.KEY ⦃ n => n.val = (form set false pk sk).name.length ⦄ ∧
    ∀ ns m, (whole lv).sign (me, true) ns m = fail .panic ∧ (Short ns → Short m → ¬ signs (bytes ns.val) (bytes m.val) →
      (whole lv).sign (me, false) ns m = fail .panic)) ∧
  ∀ me, IsNamed set me seed pk sk → Handshake.Answers (named lv) (me, false) (form set true pk sk) signs ∧
    Handshake.Answers (named lv) (me, true) (form set true pk sk) (fun _ _ => False) ∧
    NAME.val = (form set true pk sk).name.length ∧
    ∀ ns m, (named lv).sign (me, true) ns m = fail .panic ∧ (Short ns → Short m → ¬ signs (bytes ns.val) (bytes m.val) →
      (named lv).sign (me, false) ns m = fail .panic)

/-! ## The code and the game -/

/-- At ML-DSA-65 the specification's identity is that of the game of lean/Channels on the standards' suite after the test on listed keys. -/
def IsGame : Prop := ∀ P digests pk sk, form .MlDsa65 digests pk sk = Handshake.identity P digests pk sk ∧
  ∀ ns m, signature .MlDsa65 sk ns m = signed sk (frame ns m)

/-- The claim Refine.Handshake.CodeRunsGame of lean/ties/Refine/Handshake/Statement.lean, written for any identity, with the first flight after DialStart: each
step gives the reply of the game's call on the same draw or message, leaves a state that matches the new session, and
accepts the key that the session accepts. Under a namespace of another use, the signer gives the reply of the game's call
other, as it travels in the form. -/
def Plays {T : Type} (inst : steps.Identity T) (me : T) (digests : Bool) (pk sk : Bytes) : Prop :=
  ∀ (X : chain_handshake.Ext) (P : Channels.Parts) (n m i : ℕ) fake (st : Channels.State), Outside X P → st.pks[i]? = some pk →
  let G := setting P digests
  let len := if digests then 5261 else 3309
  let play (y : Channels.Blocks) := answer G n m (signer (fun x => (signed sk x).getD []) i) (boxOf G (pure y)) fake
  let answers (s : Session) (label ct : Bytes) := (signed sk (s.signed label ct)).isSome
  (∀ y (ns x : Slice U8), ns.val.length ≤ 4 * cap → x.val.length ≤ 4 * cap →
    ¬ (listenerLabel <:+ bytes ns.val ∨ dialerLabel <:+ bytes ns.val) → (signed sk (frame (bytes ns.val) (bytes x.val))).isSome →
    inst.sign me ns x ⦃ r => ∃ s, play y (.other i (bytes ns.val) (bytes x.val)) st = pure (some s, st) ∧
      bytes r.val = wrap G pk s ⦄) ∧
  (∀ ns peer draw, ns.val.length ≤ cap → peer.val.length ≤ cap → st.sessions.length < n →
    let c := Channels.Call.dial i (bytes ns.val) (bytes peer.val)
    steps.dial_start ns peer draw ⦃ r => ∃ s, play (blocks c draw) c st = pure (some s.ek, st.add s) ∧
      frames.opening inst me r.2 ⦃ flight => flight.val.map (bytes ·.val) = [s.me, s.ek] ⦄ ∧ s.me = Channels.«name» G pk ∧
      IsDialer P r.1 s.ns s.peer s.secret ∧ s.ek = G.pub s.secret ⦄) ∧
  (∀ ns peer syn draw, ns.val.length ≤ cap → st.sessions.length < n →
    let c := Channels.Call.listen i (bytes ns.val) (bytes peer.val) (bytes syn.val)
    (∀ r s ct, play (blocks c draw) c st = pure (r, st.add s) → s.ct = some ct → answers s listenerLabel ct) →
    steps.listen_start inst me ns peer syn draw ⦃ r => ∃ st', play (blocks c draw) c st = pure (sent (fun a => bytes a.2.val) r, st') ∧
      ∀ a, r = .Ok a → ∃ s ct k, st' = st.add s ∧ s.ct = some ct ∧ s.keys = some k ∧
        IsListener a.1 s.ns s.peer (s.body ct) k ⦄) ∧
  ∀ y a s (msg : Slice U8), st.sessions[a]? = some s → s.owner = i → s.me = Channels.«name» G pk → s.ended = none → ¬ s.accepted →
    let x := bytes msg.val
    (∀ d, s.dialer = true → IsDialer P d s.ns s.peer s.secret → s.ek = G.pub s.secret → answers s dialerLabel (x.take 1701) →
      steps.dial_end inst me d msg ⦃ r => (x.length ≠ 1701 + len + 32 → r = .Err .Length) ∧ (x.length = 1701 + len + 32 → ∃ st',
        play y (.synAck a (x.take 1701) ((x.drop 1701).take len) (x.drop (1701 + len))) st =
          pure (sent (fun a => bytes a.1.val) r, st') ∧ ∀ k, Accepts st' a k ↔ ∃ out, r = .Ok out ∧ key out.2 = k) ⦄) ∧
    ∀ l ct k, s.dialer = false → s.ct = some ct → s.keys = some k → IsListener l s.ns s.peer (s.body ct) k →
      steps.listen_end inst me l msg ⦃ r => (x.length ≠ len + 32 → r = .Err .Length) ∧ (x.length = len + 32 → ∃ st',
        play y (.ack a (x.take len) (x.drop len)) st = pure (sent (fun _ => []) r, st') ∧
          ∀ k, Accepts st' a k ↔ ∃ out, r = .Ok out ∧ key out = k) ⦄

/-- **The code replies as the honest party of the game**, under the crate's ML-DSA-65 keys in both forms, while the mark
is not set and where the signer answers on the string that the step would sign. -/
def CodeRunsGame : Prop := ∀ seed pk sk,
  let lv := MlDsa65.Insts.Chain_linksIdentityLevel
  (∀ me, IsPrivate .MlDsa65 me seed pk sk → Plays (whole lv) (me, false) false pk sk) ∧
  ∀ me, IsNamed .MlDsa65 me seed pk sk → Plays (named lv) (me, false) true pk sk

end Refine.ChainLinks
