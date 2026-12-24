import Channels.Statement.Composite
import Consensus.Statement.Standard
/-! # The handshake of peer links: the four steps on bytes

The steps of specs/pq-links.md as functions, with the parsing of messages and the kinds of refusal. The claim says that
the honest parties of the game run these steps, and the tie says that the Rust code computes them. -/
noncomputable section
namespace Channels
open Common Consensus Classical

/-- What the steps ask of an identity. -/
structure Identity where
  (name : Bytes) (sigLen : ℕ)
  sign : (ns msg : Bytes) → Bytes
  verify : (peer ns msg sig : Bytes) → Prop
inductive Refusal
  | length | key | signature | ciphertext | confirmation

variable (M : Kem) (kdf : Key → Bytes → Keys) (I : Identity)
/-- ListenStart on given coins: the body, the keys and the SynAck. -/
def listenStart (ns peer ek coins : Bytes) : Except Refusal (Bytes × Keys × Bytes) :=
  if ek.length ≠ M.ekLen ∨ peer.length ≠ I.name.length then .error .length
  else if ¬ M.valid ek then .error .key
  else
    let x := M.enc ek coins
    let body := I.name ++ peer ++ ek ++ x.1
    let k := kdf x.2 (body ++ ns)
    .ok (body, k, x.1 ++ I.sign (ns ++ listenerLabel) body ++ k.1.1)
/-- DialEnd under the key of a given seed: the Ack and the session key. -/
def dialEnd (ns peer seed synAck : Bytes) : Except Refusal (Bytes × Key) :=
  if synAck.length ≠ M.ctLen + I.sigLen + 32 ∨ peer.length ≠ I.name.length then .error .length
  else
    let ct := synAck.take M.ctLen
    let body := peer ++ I.name ++ M.pub seed ++ ct
    if ¬ I.verify peer (ns ++ listenerLabel) body ((synAck.drop M.ctLen).take I.sigLen) then .error .signature
    else if ¬ M.opens ct then .error .ciphertext
    else
      let k := kdf (M.dec seed ct) (body ++ ns)
      if synAck.drop (M.ctLen + I.sigLen) ≠ k.1.1 then .error .confirmation
      else .ok (I.sign (ns ++ dialerLabel) body ++ k.2.1.1, k.2.2)
/-- ListenEnd: the session key. -/
def listenEnd (ns peer body : Bytes) (k : Keys) (ack : Bytes) : Except Refusal Key :=
  if ack.length ≠ I.sigLen + 32 then .error .length
  else if ¬ I.verify peer (ns ++ dialerLabel) body (ack.take I.sigLen) then .error .signature
  else if ack.drop I.sigLen ≠ k.2.1.1 then .error .confirmation
  else .ok k.2.2

variable (G : Setting) (sigLen : ℕ) (pk : Bytes) (σ : Bytes → Bytes)
/-- The identity of a party with the key pk, whose signer answers by σ. -/
def Setting.identity : Identity where
  name := name G pk
  sigLen := sigLen
  sign ns msg := wrap G pk (σ (frame ns msg))
  verify peer ns msg sig := Verifies G peer (frame ns msg) sig
/-- A store in which key i alone signs, and answers. -/
def signer (i : ℕ) : KeyCall → Closed (Option Bytes)
  | .sign j msg => pure (if j = i then some (σ msg) else none)
  | _ => pure none
/-- The session that a reply leaves at place a has accepted, with this key. -/
def Accepts (st : State) (a : ℕ) (key : Key) : Prop :=
  ∃ s k, st.sessions[a]? = some s ∧ s.accepted ∧ s.keys = some k ∧ k.2.2 = key

/-- **The game runs the steps.** Let party i have the key pk. A call that starts a session on the blocks y replies as
DialStart or ListenStart. A message of the right length, cut into its fields, gets the reply of DialEnd or ListenEnd,
and the session accepts exactly if the step does. A message of another length is refused by the step, and the game lets
the adversary give fields of any length. -/
def GameRunsSteps : Prop := ∀ (G : Setting) (n m sigLen : ℕ) (fake : Option Key) (pk : Bytes) (σ : Bytes → Bytes)
    (y : Blocks) (st : State) (i : ℕ), st.pks[i]? = some pk →
  let I := G.identity sigLen pk σ
  let play := answer G n m (signer σ i) (boxOf G (pure y)) fake
  (∀ ns peer, st.sessions.length < n → play (.dial i ns peer) st = pure (some (G.pub (seedOf y)), st.add
    ⟨i, true, ns, I.name, peer, G.pub (seedOf y), seedOf y, none, none, none, False, Unsafe G st peer, False⟩)) ∧
  (∀ ns peer ek, st.sessions.length < n → play (.listen i ns peer ek) st = pure
    (match listenStart G.toKem G.kdf I ns peer ek (coinsOf y) with
    | .ok r => (some r.2.2, st.add ⟨i, false, ns, I.name, peer, ek, coinsOf y, some (G.enc ek (coinsOf y)).1, some r.2.1,
        none, False, Unsafe G st peer, False⟩)
    | .error _ => (none, st))) ∧
  (∀ a s msg, st.sessions[a]? = some s → s.owner = i → s.me = I.name → s.ended = none → ¬ s.accepted →
    (s.dialer = true → s.ek = G.pub s.secret → msg.length = G.ctLen + sigLen + 32 → ∃ st',
      let r := dialEnd G.toKem G.kdf I s.ns s.peer s.secret msg
      play (.synAck a (msg.take G.ctLen) ((msg.drop G.ctLen).take sigLen) (msg.drop (G.ctLen + sigLen))) st =
        pure (r.toOption.map (·.1), st') ∧ ∀ key, Accepts st' a key ↔ r.toOption.map (·.2) = some key) ∧
    (∀ ct k, s.dialer = false → s.ct = some ct → s.keys = some k → msg.length = sigLen + 32 → ∃ st',
      let r := listenEnd I s.ns s.peer (s.body ct) k msg
      play (.ack a (msg.take sigLen) (msg.drop sigLen)) st = pure (r.toOption.map fun _ => [], st') ∧
        ∀ key, Accepts st' a key ↔ r.toOption = some key))

/-- Both sides accept with one key. -/
def Runs (M : Kem) (kdf : Key → Bytes → Keys) (D L : Identity) (ns seed coins body : Bytes) : Prop :=
  ∃ k synAck ack, listenStart M kdf L ns D.name (M.pub seed) coins = .ok (body, k, synAck) ∧
    dialEnd M kdf D ns L.name seed synAck = .ok (ack, k.2.2) ∧ listenEnd L ns D.name body k ack = .ok k.2.2
/-- The signature of S on the body has the length that V expects, and passes its check. -/
def Passes (S V : Identity) (ns body : Bytes) : Prop :=
  (S.sign ns body).length = V.sigLen ∧ V.verify S.name ns body (S.sign ns body)
/-- **An honest run completes**, if both names have one length, the dialer's KEM key and the listener's ciphertext pass their checks, both signatures pass and the decapsulation is right. -/
def Completes : Prop := ∀ (M : Kem) (kdf : Key → Bytes → Keys) (D L : Identity) (ns seed coins body : Bytes),
  D.name.length = L.name.length → M.valid (M.pub seed) → M.opens (M.enc (M.pub seed) coins).1 →
  M.dec seed (M.enc (M.pub seed) coins).1 = (M.enc (M.pub seed) coins).2 →
  body = L.name ++ D.name ++ M.pub seed ++ (M.enc (M.pub seed) coins).1 →
  Passes L D (ns ++ listenerLabel) body → Passes D L (ns ++ dialerLabel) body → Runs M kdf D L ns seed coins body

open Fips204 in
/-- **On the standards.** With cSHAKE256 and ML-DSA-65 after any test on public keys, the check of an identity tests the key's name, applies the test
and runs ML-DSA.Verify under the empty context string. It passes each signature of a key that passes the test and whose generation stayed within the
bounds of FIPS 204. -/
def OnStandards : Prop := ∀ b rnd test (G : Setting), G.toSuite = (Consensus.standard b rnd).afterTest test →
  (∀ peer ns msg s, Verifies G peer (frame ns msg) s ↔ name G (keyOf G peer s) = peer ∧ test (keyOf G peer s) ∧
    Fips204.verify ml65 Fips204.real b (keyOf G peer s) (varint ns.length ++ ns ++ msg) (bare G s) [] = some (some true)) ∧
  ∀ k ∈ G.keygen.support, k.1 ≠ [] → test k.1 → ∀ ns msg sig, some sig ∈ (G.sign k.2 (frame ns msg)).support →
    Verifies G (name G k.1) (frame ns msg) (wrap G k.1 sig)

open Fips204 in
/-- **An honest run on the standards** completes if both keys were made and pass the test, the dialer's KEM key and the listener's ciphertext pass their checks, both signers answer and the decapsulation is
right. -/
def CompletesOnStandards : Prop := ∀ b rnd test (G : Setting), G.toSuite = (Consensus.standard b rnd).afterTest test →
  ∀ kD ∈ G.keygen.support, ∀ kL ∈ G.keygen.support, kD.1 ≠ [] → kL.1 ≠ [] → test kD.1 → test kL.1 →
  ∀ (σD σL : Bytes → Bytes) (ns seed coins body : Bytes), G.valid (G.pub seed) → G.opens (G.enc (G.pub seed) coins).1 →
  G.dec seed (G.enc (G.pub seed) coins).1 = (G.enc (G.pub seed) coins).2 →
  body = name G kL.1 ++ name G kD.1 ++ G.pub seed ++ (G.enc (G.pub seed) coins).1 →
  some (σL (frame (ns ++ listenerLabel) body)) ∈ (G.sign kL.2 (frame (ns ++ listenerLabel) body)).support →
  some (σD (frame (ns ++ dialerLabel) body)) ∈ (G.sign kD.2 (frame (ns ++ dialerLabel) body)).support →
  let len := if G.digests then ml65.pkLen + ml65.sigLen else ml65.sigLen
  Runs G.toKem G.kdf (G.identity len kD.1 σD) (G.identity len kL.1 σL) ns seed coins body

end Channels
