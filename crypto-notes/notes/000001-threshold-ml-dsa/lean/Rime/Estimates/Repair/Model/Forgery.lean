import Rime.Estimates.Repair.Model.Game
import Rime.Estimates.Repair.Proof.ExpandA.Game
/-! # Keys from seeds and repair: the forgery game

This module defines the game of the security proof (Definition 1 of proofs/rime.md, with the model of repair of proofs/rime-variants.md) for suites 7 and 11 of
specs/rime-variants.md: accept bits first, keys from seeds, repair,
and in suite 7 estimates of the share. The adversary is the network, every coordinator and the corrupt parties. It
names one group description, starts runs of key generation, delivers any reply, hands Recover any recovery data on
this description, asks for acknowledgements, sends any request of a session, and calls Request, Help, Restore and
Recover for new devices.

*Steps.* Key generation, Check, Load, Recover and the parts of repair are those of
Rime.Estimates.Repair.Model.Protocol and Rime.Estimates.Repair.Model.Game. No step is refused at a cap: the counts are
conditions of the win, and the number of new devices is a parameter of the set-up. A failed step shows only that it
failed. A Reveal request counts as the approval (V14). A process keeps one state under each handle for each step, so
commitments can be made ahead of the message, and each step uses up the state that it takes (V11). Sign computes the
estimates again from the keys, where the specification computes them once in Load.

*Ideal here.* SHAKE256 and SHAKE128 are random oracles, reached through a face (see Face). ML-DSA-87, ML-KEM-1024 and
F are fixed functions of the world, and their own calls of SHAKE stay outside the oracles. SampleInBall reads at most
256 bytes and a stream of ExpandA 8 blocks, and a short stream gives a short value, where FIPS 204 reads on. The noise
of estimates reads F at purpose 9, and the claims hold for each F, so also for the one that reads purpose 10 there, as
the specification does.

*What adds power to the adversary.* It may ask for an acknowledgement on any group identifier, and Request asks for
none and does not compare the group identifier with a published one. Restore shows the box and does not test that Request came first, and Recover on a new device takes any box. One
device may serve several places.

*What the game takes as given.* The corrupt set is fixed before the game starts. A party is honest only if all its
devices are, so a lost seed that someone else holds makes its party one of the fewer than T corrupt ones from the
start, and a repair revokes nothing. An honest helper serves an honest place only under a key that Request showed for
this group and place, which is the premise on check (V19) that no party can test. Request reads the group identifier
from data that Check accepts. A new device serves honest places alone, and the adversary plays the devices of corrupt
places on seeds of its own. An honest seed serves the named description alone, recovery data that name another
description are not modelled, and no state is copied or resumed. An attempt counts as released once each honest signer
has sent its flag set, whether or not a response followed. The options of the suite byte have no step, and the rows of
suite 11 above five parties are not among the 13. -/
open Common
noncomputable section
namespace Rime.Estimates.Repair.Model
open Classical Finset Function Shared.Games Common
variable {ρ : Row} {W : World ρ.n}
/-- The setting of a row in a world: the number of parties, the threshold, the law of pieces, the weights of the even
split, and the world. -/
abbrev setting (ρ : Row) (W : World ρ.n) := Masked.setting ρ W
/-- The signer of a row in a world, which fixes the uses of the hash in sessions and the checks of Load on estimates. -/
abbrev signer (ρ : Row) (W : World ρ.n) := Masked.signer ρ W

/-- What a run sends: the entry of round 1, the entry of round 2 with its signature, the entry of round 3 with the private
messages, the opening of round 4 (none if the party deals no piece), and at the end the certification with the view
and the public values. -/
inductive Sent (ρ : Row) (W : World ρ.n)
  | one (e : FirstEntry) | two (e : SecondEntry (setting ρ W) × W.identity.Sig) | three (e : ThirdEntry (setting ρ W)) (parcels : List (Parcel (setting ρ W)))
  | four (op : Option Seed) | certification (vw : Dig) (pub : Public (setting ρ W)) (s : Box × W.identity.Sig)
/-- What a party sends of a step's result. It drops the numbers of draws that the inner game shows. -/
def seen : Message (setting ρ W) → Option (Sent ρ W)
  | .one e => some (.one e) | .two e => some (.two e) | .three e l _ => some (.three e l) | .four op => some (.four op)
  | .certification vw pub s => some (.certification vw pub s) | .failed .. => none

section
open Rime.Estimates.Masked
/-- What a process keeps under each handle: whether the handle was offered, the values of a Commit, those of a Reveal with
its session, and those of a Sign with the challenges of the flagged attempts. -/
structure Store (ρ : Row) (W : World ρ.n) where
  (offered : Dig → Bool) (committed : Dig → Option (Values ρ)) (revealed : Dig → Option (Values ρ × Session ρ W))
  (flagged : Dig → Option (Values ρ × Flagged ρ W))
/-- Offer, Commit, Reveal, Sign and Respond, on a group that Check gave and the share that Load gave. Reveal checks (V12)
and (V13) and binds the session. Sign checks (V15), runs the accept test (V16) on the residual of the share, sends the
flags and records the picks of the flagged attempts. Respond checks (V17) and sends the masked responses, which use
the whole share. -/
def session (g : Group (setting ρ W)) (a : Share (setting ρ W)) :
    (y : Req ρ W) → Store ρ W → Z ρ W (Option y.Rep × Store ρ W × List (Note (setting ρ W)))
  | .offer, s => do let hd ← offer; pure (some hd, { s with offered := update s.offered hd true }, [.offer])
  | .commit hd salt, s => if s.offered hd then do
      let s' := { s with offered := update s.offered hd false }; let v ← values g a hd salt
      if ∀ k, (v.nonce k).isSome then do
        let hd' ← offer
        pure (some (v.commit, fun k => (encodeHigh (Common.image g.A ((v.nonce k).getD 0))).wrap + v.pad k, hd'),
          { s' with offered := update s'.offered hd' true, committed := update s.committed hd v }, [.offer, .commit])
      else pure (none, s', [.commit])
    else pure (none, s, [])
  | .reveal hd S cms sum ctx msg, s => match s.committed hd with
    | some v =>
      let s' := { s with committed := update s.committed hd none }
      if (a.i ∈ S.1 ∧ ctx.length < 256) ∧ cms a.i = v.commit then do
        let mu ← digest fips g.pk (format ctx msg); let con ← Masked.H (.session g.gid mu S (cms ·) sum)
        pure (some v.sd, { s' with revealed := update s.revealed hd (some (v, ⟨S, mu, con, cms, sum⟩)) },
          [.bind S con (format ctx msg)])
      else pure (none, s', [])
    | none => pure (none, s, [])
  | .sign hd sd, s => match s.revealed hd with
    | some (v, c) => do
      let s' := { s with revealed := update s.revealed hd none }
      let o ← each ρ.n fun j => if j ∈ c.S.1 then Masked.H (.commit g.gid j (sd j)) else pure (c.commits j, 0)
      if ∀ j, (o j).1 = c.commits j then do
        let pk ← picks g fips c (∑ j, (o j).2)
        if ∃ k, (pk k).isSome then do
          let lb ← Masked.H (.challenges c.ssid fun k => (pk k).elim (List.replicate 48 0) (·.ctilde))
          let R := rest a.i a.E (← noise (.estimate g.sid) id a.i) c.S
          let b ← each ρ.K fun k => (pk k).elim (pure false) fun y => flag R v lb k y.c
          let q (k : Fin ρ.K) := (pk k).filter fun _ => b k
          pure (some b, { s' with flagged := update s.flagged hd (some (v, ⟨c.S, lb, fun k => (q k).map (·.c)⟩)) },
            [.answer c.ssid ((List.finRange ρ.K).filterMap fun k => (q k).map (k, ·.point))])
        else pure (none, s', [])
      else pure (none, s', [])
    | none => pure (none, s, [])
  | .answer hd want, s => match s.flagged hd with
    | some (v, f) =>
      let s' := { s with flagged := update s.flagged hd none }
      if #{k | want k} ≤ 4 then do
        let z ← each ρ.K fun k => ((f.c k).filter fun _ => want k).elim (pure none) fun c => some <$> share a f.S v f.X k c
        pure (some z, s', [])
      else pure (none, s', [])
    | none => pure (none, s, [])
end

/-- The adversary's moves other than oracle calls. name, start, deliver, recover, ack and request are those of the forgery
game without repair. requestRepair is Request on the new device k for the place q. help is Help by process m. restore
is Restore on device k. recoverDevice is Recover on device k with a place and a box, and a success makes a new
process. -/
inductive Move (ρ : Row) (W : World ρ.n)
  | name (p : Description (setting ρ W)) | start (i : Fin ρ.n) | deliver (m : ℕ) (r : Reply (setting ρ W))
  | recover (i : Fin ρ.n) (r : RecoveryData (setting ρ W)) | ack (i : Fin ρ.n) (gid : Dig) | request (m : ℕ) (y : Masked.Req ρ W)
  | requestRepair (k : ℕ) (r : RecoveryData (setting ρ W)) (q : Fin ρ.n) | help (m : ℕ) (q : Fin ρ.n) (ek : W.kem.EK)
  | restore (k : ℕ) (r : RecoveryData (setting ρ W)) (q : Fin ρ.n) (l : List (Fin ρ.n × Parcel (setting ρ W)))
  | recoverDevice (k : ℕ) (r : RecoveryData (setting ρ W)) (q : Fin ρ.n) (b : Box)
abbrev Move.Reply : Move ρ W → Type
  | name _ => Unit | start _ | deliver .. => Option (Sent ρ W) | recover .. | recoverDevice .. => Bool | ack .. => Option W.identity.Sig
  | request _ y => Option y.Rep | requestRepair .. => Option W.kem.EK | help .. => Option (Parcel (setting ρ W)) | restore .. => Option Box
/-- The identity public keys that the game shows: that of each honest party, and none for corrupt ones. -/
abbrev Keys (ρ : Row) (W : World ρ.n) := Fin ρ.n → Option W.identity.VK
/-- The notes of the honest processes, each with its group identifier and party. -/
abbrev Log (ρ : Row) (W : World ρ.n) := List (Dig × Fin ρ.n × Note (setting ρ W))
/-- The game's state. devices holds the seeds of new devices, and homes the seed that loaded each process. keys lists the
key pairs of repair that devices derived, shown the keys that Request showed, helped the messages of helpers to honest
places, and restores counts the calls of Restore that passed Check. -/
structure State (ρ : Row) (W : World ρ.n) where
  (seed : Fin ρ.n → Key) (vk : Keys ρ W) (description : Option (Description (setting ρ W))) (runs : List (Fin ρ.n × Option (Run (setting ρ W))))
  (processes : List (Group (setting ρ W) × Held (setting ρ W))) (kept : ℕ → Store ρ W) (log : Log ρ W) (devices : ℕ → Key)
  (homes : List (Fin ρ.n ⊕ ℕ)) (keys : List (ℕ × Dig × Fin ρ.n)) (shown : List (Dig × Fin ρ.n × W.kem.EK))
  (helped : List (Gift (setting ρ W))) (restores : ℕ)
/-- The list with x added, unless it holds x. Repair draws no fresh bytes, so a repeated call makes no new key or message. -/
def once {β : Type} (l : List β) (x : β) : List β := if x ∈ l then l else l ++ [x]
variable (d : ℕ)
/-- The first step: it draws a 32-byte seed for every party and for each of d new devices, and shows the identity keys of
the honest parties. -/
def setup : X (signer ρ W) (Keys ρ W × State ρ W) := do
  let seed ← sample (unif (Fin ρ.n → Key)); let more ← sample (unif (Fin d → Key))
  let xi ← each ρ.n fun j => if j ∉ W.C then (H (T := signer ρ W) (.identity (seed j))).run else pure none
  let vk := fun j => (xi j).map fun y => (W.identity.gen y).1
  pure (vk, ⟨seed, vk, none, [], [], fun _ => ⟨fun _ => false, fun _ => none, fun _ => none, fun _ => none⟩, [],
    fun k => if h : k < d then more ⟨k, h⟩ else 0, [], [], [], [], 0⟩)
/-- How the game answers each move. A description is accepted once (V1). Runs, Recover, acknowledgements and the steps on
new devices are refused for corrupt parties, whose part the adversary plays itself. Help refuses the helper's own
place, and for an honest place a key that Request did not show (V19). Restore takes at most N messages and skips those
that name the repaired place as sender. -/
def answer : (y : Move ρ W) → State ρ W → X (signer ρ W) (y.Reply × State ρ W)
  | .name p, s => pure ((), if s.description = none ∧ p.name.length < 256 ∧ Injective p.keys ∧ ∀ j ∉ W.C, s.vk j = some (p.keys j)
      then { s with description := p } else s)
  | .start j, s => match s.description with
    | some p => if j ∉ W.C then
        (fun o => (o.bind (seen ·.1), { s with runs := s.runs ++ [(j, o.map (·.2))] })) <$> (start p (s.seed j) j).run
      else pure (none, s)
    | none => pure (none, s)
  | .deliver m r, s => match s.description, s.runs[m]? with
    | some p, some (j, some a) =>
      (fun o => (o.bind (seen ·.1), { s with runs := s.runs.set m (j, o.bind (·.2)) })) <$> (Plain.step p (s.seed j) j a r).run
    | _, _ => pure (none, s)
  | .recover j r, s => match s.description with
    | some p => if j ∉ W.C then (fun o => (o.isSome, { s with
          processes := s.processes ++ o.toList, homes := s.homes ++ o.toList.map fun _ => .inl j })) <$> (recover p (s.seed j) j r).run
      else pure (false, s)
    | none => pure (false, s)
  | .ack j gid, s => if j ∉ W.C then do
      let rnd ← sample (unif Key); (·, s) <$> (Plain.sign (s.seed j) "ack" gid rnd).run
    else pure (none, s)
  | .request m y, s => match s.processes[m]? with
    | some (g, a) => (fun r => (r.1, { s with kept := update s.kept m r.2.1, log := r.2.2.map (g.gid, a.i, ·) ++ s.log }))
        <$> (session g a.toShare y (s.kept m)).via (a.answer (T := signer ρ W))
    | none => pure (none, s)
  | .requestRepair k r q, s => (·.getD (none, s)) <$> OptionT.run do
    let p ← need s.description; test (k < d ∧ q ∉ W.C); let g ← check p r; let e ← repairKem (s.devices k) g.gid q
    pure (some e.1, { s with keys := once s.keys (k, g.gid, q), shown := (g.gid, q, e.1) :: s.shown })
  | .help m q ek, s => match s.processes[m]?, s.homes[m]? with
    | some (g, a), some h => if q ≠ a.i ∧ (q ∉ W.C → (g.gid, q, ek) ∈ s.shown) then
        (·, { s with helped := if q ∉ W.C then once s.helped (h, g.gid, a.i, q, ek) else s.helped }) <$>
          (Plain.give (h.elim s.seed s.devices) g.gid q a ek).run
      else pure (none, s)
    | _, _ => pure (none, s)
  | .restore k r q l, s => (·.getD (none, s)) <$> OptionT.run do
    let p ← need s.description; test (k < d ∧ q ∉ W.C ∧ l.length ≤ ρ.n); let g ← check p r; let e ← repairKem (s.devices k) g.gid q
    let x ← offered g.gid q e.2 (l.filter (·.1 ≠ q)); let ok ← tested r.publicValues x
    let b ← OptionT.lift (need (found q (passed x ok)) >>= Plain.rebox (s.devices k) g.gid q r.publicValues).run
    pure (b, { s with keys := once s.keys (k, g.gid, q), restores := s.restores + 1 })
  | .recoverDevice k r q b, s => (·.getD (false, s)) <$> OptionT.run do
    let p ← need s.description; test (k < d ∧ q ∉ W.C); let x ← reopen p (s.devices k) q r b; let a ← load r.publicValues q (keys x.2)
    pure (true, { s with processes := s.processes ++ [(x.1, a)], homes := s.homes ++ [.inr k] })
/-- The counts: qRun runs of key generation in all, qG runs of one honest party, qOff offers, under each group identifier
qC commitments and qS bound sessions, the new devices, the key pairs of repair, the messages of helpers to honest
places in all and under one key, and the calls of Restore. No count reads acknowledgements, so the moves alone bound
the signatures of identity keys. qC counts a Commit whose draw failed, and the messages count a Help that refused an
invalid key. Section 4 of proofs/rime-variants.md counts calls of the three steps of repair (Q_r) and the requested keys times the largest number of devices that help for
one key (Q_k). Here messages bounds the pairs of a key and a helping device that Help served, and the bounds pay for keys times perKey ciphertexts, the product that stands for Q_k. -/
structure Counts where (qRun qG qOff qC qS devices keys messages perKey restores : ℕ)
/-- The run of the game kept the counts. If least holds, some honest party made at most qG runs, and otherwise the party h
of the world did. -/
def Within (k : Counts) (least : Prop) (s : State ρ W) : Prop :=
  s.runs.length ≤ k.qRun ∧ (∃ j ∉ W.C, (least ∨ j = W.h) ∧ s.runs.countP (·.1 = j) ≤ k.qG) ∧
  (s.log.countP (·.2.2 matches .offer) ≤ k.qOff ∧ ∀ gid,
    (under (G := setting ρ W) s.log gid).countP (·.2 matches .commit) ≤ k.qC ∧ #(sessionIds (under (G := setting ρ W) s.log gid)) ≤ k.qS) ∧
  s.keys.length ≤ k.keys ∧ s.helped.length ≤ k.messages ∧
  (∀ gid q ek, s.helped.countP (fun y => (y.2.1, y.2.2.2) = (gid, q, ek)) ≤ k.perKey) ∧ s.restores ≤ k.restores
/-- The point y is the pick of a released attempt: some honest party bound a session with this identifier, and every
honest signer of that session sent the flag of one attempt set, with this pick. -/
def Released (l : List (Fin ρ.n × Note (setting ρ W))) (y : Bytes) : Prop := ∃ (S : SignerSet (setting ρ W)) (con : Dig) (k : ℕ),
  (∃ j msg, (j, .bind S con msg) ∈ l) ∧ ∀ j ∈ S.1, j ∉ W.C → ∃ pts, (j, .answer con pts) ∈ l ∧ (k, y) ∈ pts
/-- The three wins for a first signature whose challenge input is y. Weak: no honest party bound a session on the message.
Released: y is not the pick of a released attempt. Strong: a released win, or a second, different signature with the
same challenge input. -/
def Wins (l : List (Fin ρ.n × Note (setting ρ W))) (msg y : Bytes) (twice : Prop) : Win → Prop
  | .weak => ∀ j S con, (j, .bind S con msg) ∉ l
  | .released => ¬ Released l y
  | .strong => ¬ Released l y ∨ twice
/-- The verdict. Check accepts the recovery data for the named description, the first signature verifies under the group's
key with a context of under 256 bytes, the win holds, and the run kept the counts. -/
def final (k : Counts) (least : Prop) (c : Win) (f : Forgery (setting ρ W)) (s : State ρ W) : X (signer ρ W) Bool :=
  s.description.elim (pure false) fun p => do
    (← (check p f.recoveryData).run).elim (pure false) fun g => do
      let msg := format f.ctx f.msg
      let a ← pointOf (fun y => call (Ora.f y)) g.pk msg f.first; let b ← pointOf (fun y => call (Ora.f y)) g.pk msg f.second
      pure (decide (f.ctx.length < 256 ∧ (∃ y ∈ a, Wins (under (G := setting ρ W) s.log g.gid) msg y (f.first ≠ f.second ∧ b = some y) c) ∧
        Within k least s))

/-- How the game realizes its random oracles. Z and V are the oracles' points and answers, with the laws ν. O and Rep are
the adversary's calls and their answers, shown reads a call from the oracles, and text says how honest code reads its
uses of the hash. -/
structure Face {G : Setting} (T : Signer G) where
  (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (O : Type) (Rep : O → Type)
  (shown : (o : O) → Prog Z V (Rep o)) (text : (z : Ora T) → Prog Z V z.Ans)
section
variable {G : Setting} {T : Signer G}
/-- One random oracle for each use of the hash. -/
def typed (T : Signer G) : Face T := ⟨Ora T, Ora.Ans, Ora.law, Ora T, Ora.Ans, fun z => call z, fun z => call z⟩
/-- SHAKE256 as one random function on byte strings, and ExpandA as one random function of ρ. If whole holds, a call shows
the whole stream. Otherwise it shows the bytes of the model's answer at that input, then zeros. -/
def bytes (C : Whole.Coding T) (whole : Bool) : Face T :=
  ⟨Whole.Hash, Whole.Hash.Ans C.L, Whole.Hash.law C.L, Whole.Hash, Whole.Hash.Ans C.L,
    fun | .o y => Whole.shown C whole y <$> call (Whole.Hash.o y) | .a rho => call (Whole.Hash.a rho), C.text⟩
/-- SHAKE256 as one random function on byte strings, and SHAKE128 at the 34-byte inputs of ExpandA as one random function
with 8 blocks of output. A call of SHAKE256 shows the bytes of the model's answer at that input, then zeros. -/
def both (C : Whole.Coding T) : Face T :=
  ⟨Wide.Spot ⊕ Whole.Hash, Wide.With (Whole.Hash.Ans C.L), laws (fun _ => unif Wide.Stream) (Whole.Hash.law C.L),
    Wide.Spot ⊕ Bytes, Two (fun _ => Wide.Stream) fun _ => B C.L,
    fun | .inl y => Wide.shake y | .inr y => Whole.shown C false y <$> Wide.bytes C (.o y), fun z => (C.text z).via (Wide.bytes C)⟩
end
variable (Φ : Face (signer ρ W))
abbrev Replies := Two Φ.Rep (Move.Reply (ρ := ρ) (W := W))
/-- An adversary: given the honest identity keys, a program that calls the oracles of a face, makes moves, and hands in
recovery data, a context, a message and two signatures, which may be equal. -/
abbrev Player := Keys ρ W → Prog (Φ.O ⊕ Move ρ W) (Replies Φ) (Forgery (setting ρ W))
/-- How the game answers a call: an oracle call through the face, and a move through answer. -/
def host : (y : Φ.O ⊕ Move ρ W) → State ρ W → Prog Φ.Z Φ.V (Replies Φ y × State ρ W)
  | .inl o, s => (·, s) <$> Φ.shown o
  | .inr y, s => (answer d y s).via Φ.text
/-- The forgery game on a face, with its counts, its reading of the count qG and its win. -/
def game (k : Counts) (least : Prop) (c : Win) : Game (Keys ρ W) (Replies Φ) (Forgery (setting ρ W)) :=
  .on Φ.ν ((setup k.devices).via Φ.text) (host k.devices Φ) fun f s => (final k least c f s).via Φ.text
/-- The chance of a win. -/
def chance (k : Counts) (least : Prop) (c : Win) (A : Player Φ) : ℝ := (game Φ k least c).chance A
end Rime.Estimates.Repair.Model
