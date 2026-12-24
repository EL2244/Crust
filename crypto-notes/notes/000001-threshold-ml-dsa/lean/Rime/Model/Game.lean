import Rime.Model.ExpandA
/-! # Rime: the forgery game

This module defines the game of the security proof for the masked form (Definition 1 of proofs/rime.md), on the protocol of the specification, specs/rime.md.
The adversary is the network, every coordinator and the corrupt parties. It names one group
description, starts runs of key generation for honest parties, delivers any reply to any run, hands any recovery data
to Recover, asks for acknowledgements, and sends any session request to any process that passed Recover. A Reveal
request counts as the application's approval. At the end it hands in recovery data, a context, a message and a
signature.

*Ideal here.* SHAKE256 and SHAKE128 are random oracles, reached through a face (see Face). ML-DSA-87, ML-KEM-1024 and
F are fixed functions of the world, and their own calls of SHAKE stay outside the oracles, where the proof lets them
call the oracles. Each step runs whole on fresh bytes.

*How the game reads the specification.* A run keeps its draw key and reads its draws again. A process keeps one state
under each handle for each step, and a new state replaces an older one under an equal handle. A run ends when a step
of its party returns nothing. The checks (V1) to (V16) are numbered as in the specification, and later numbers belong
to options with games of their own. Two switches (Tests) add checks that the bare protocol lacks: the check on the
digests of empty deals, which the specification runs at the first reply (V2), and four checks on zero outputs of the
hash, which the specification does not run.

*What adds power to the adversary.* It may ask for an acknowledgement on any group identifier, and it may call the
oracles before it names the description. A Reveal whose signer set lacks the party, or whose context has 256 bytes or more, leaves its state in place, where (V11) uses it up.

*What the game takes as given.* The corrupt set is fixed before the game starts, an honest seed serves the named
description alone, and no state is copied or resumed. The specification's setting is Tests with zeros off and
emptyDeals on (Rime.checks of Rime.Statement). The game has the weak and the released win, on one signature. The count
qH covers the adversary's own oracle calls, and the claims pay for honest calls by a count of moves. The counts of
runs, offers, commitments and sessions are conditions of the win (Within), since no code keeps them. Recover reads the
named description, so it takes no recovery data of another description. A Commit that uses up its handle counts as a
commitment, also if its nonce draw fails. A group's name has under 256 bytes. Requests and replies are values of the
right types, so the checks of lengths are implicit. -/
open Common
noncomputable section
namespace Rime.Model
open Classical Finset Function Shared.Games Common
variable {ρ : Row} {W : World ρ.n} {α : Type}
/-- The setting of a row of the masked form in a world: the row's number of parties, threshold, piece law, weights of the
even split, key check, and the world. -/
abbrev setting (ρ : Row) (W : World ρ.n) := Masked.setting ρ W
/-- The masked signer of a row in a world, as a signing form that the game runs. -/
abbrev signer (ρ : Row) (W : World ρ.n) := Masked.signer ρ W
/-- Checks that a party may run beyond the bare protocol. zeros runs four checks that fail only at a zero output of the
hash. emptyDeals checks at the first reply that the digest of each empty deal is the digest of the empty string, which
is a part of check (V2) of the specification. -/
structure Tests where (zeros emptyDeals : Bool)
/-- The bare protocol, with neither switch of Tests set. -/
def noTests : Tests := ⟨false, false⟩

/-- A signature under a party's identity key, in one of the contexts "rime/keygen/round", "rime/keygen/certify" and
"rime/keygen/ack". The identity key pair comes from the party's seed, and rnd is given. -/
def identitySign (seed : Key) (c : String) (m : Dig) (rnd : Key) : Y (signer ρ W) W.identity.Sig := do
  need (W.identity.sign (W.identity.gen (← H (.identity seed))).2 (context c) m.bytes rnd)
/-- What a run sends: the entry of round 1, the entry of round 2 with its signature, the entry of round 3 with the private
messages to parties of higher number, the opening of round 4 (none if the party deals no piece), and at the end the
certification with the view and the public values. -/
inductive Message (ρ : Row) (W : World ρ.n)
  | one (e : FirstEntry) | two (e : SecondEntry (setting ρ W) × W.identity.Sig) | three (e : ThirdEntry (setting ρ W)) (parcels : List (Parcel (setting ρ W)))
  | four (op : Option Seed) | certification (vw : Dig) (pub : Public (setting ρ W)) (s : Box × W.identity.Sig)
variable (x : Tests) (p : Description (setting ρ W)) (seed : Key) (i : Party (setting ρ W))
/-- Round 1 of key generation for party i: it draws the run's key from 32 fresh bytes, and commits to its coin and to the
seeds that it deals to each party of higher number. The check (V1) on the description is run when the description is
named. -/
def round1 : Y (signer ρ W) (Message ρ W × Run (setting ρ W)) := do
  let pid ← H (.description p); let run ← H (.run seed pid (← OptionT.lift (sample (unif Key))))
  let rs ← H (.draw run pid .role)
  let e : FirstEntry := ⟨← H (.draw run pid .nonce), ← H (.coin pid i (← H (.dealDraw rs .coin))),
    ← (above i).mapM fun j => do H (.dealDigest pid i j (← dealSeeds rs i j))⟩
  pure (.one e, .one run rs e)
/-- Rounds 2, 3 and 4 and the certification, each on the reply to the round before, with checks (V2) to (V9). A step
returns nothing at its first failed check, and the run ends there. After the certification the run ends with the box
of the party's secret values. -/
def round : Run (setting ρ W) → Reply (setting ρ W) → Y (signer ρ W) (Message ρ W × Option (Run (setting ρ W)))
  | .one run rs mine, .one e => do
    let pid ← H (.description p)
    test (e i = mine ∧ ∀ j, (e j).deals.length = (above j).length)
    if x.emptyDeals then all (parties _) fun j => all ((above j).filter (sent j · = [])) fun k => do
      test ((e j).deal j k = some (← H (.dealDigest pid j k [])))
    let vw₁ ← view pid 1 fun j => .one (e j)
    let m : SecondEntry (setting ρ W) := ⟨(W.kem.gen (← H (.draw run vw₁ .kem))).1, ← H (.dealDraw rs .coin)⟩
    let s ← identitySign seed "round" (← H (.round vw₁ 2 (number i) (← H (.entry (.two m))))) (← H (.draw run vw₁ .sig))
    pure (.two (m, s), some (.two run rs vw₁ e (m, s)))
  | .two run rs vw₁ e₁ mine, .two e => do
    let pid ← H (.description p); test (e i = mine)
    all (parties _) fun j => do test (W.identity.verify (p.keys j) (context "round")
      (← H (.round vw₁ 2 (number j) (← H (.entry (.two (e j).1))))).bytes (e j).2)
    test (∀ j, W.kem.valid (e j).1.ek)
    all (parties _) fun j => do test ((← H (.coin pid j (e j).1.coin)) = (e₁ j).coin)
    let vw₂ ← view vw₁ 2 fun j => .two (e j).1
    let (rho, sid) ← H (.rho vw₁ fun j => (e j).1.coin); let A ← expandA rho
    let E ← (dealtBy i).mapM fun C => do piece (← H (.dealDraw rs (.seed C))) sid C
    let out ← (above i).mapM fun j => do
      let (enc, key) := W.kem.enc (e j).1.ek (← H (.draw run vw₂ (.m (number j) (e j).1.ek)))
      let ps ← H (.pair key vw₂ (number i) (number j) enc); let y ← dealSeeds rs i j; let y' := hide y (← H (.pad ps))
      test (x.zeros → y = [] ∨ y' ≠ y); pure ((enc, y'), ← H (.tag ps y'), ← H (.give ps))
    let κ := (← H (.rootKey (← H (.dealDraw rs .root)))).1
    let ids ← ((above i).zip out).mapM fun (j, o) => do keyId (← H (.pairKey o.2.2)) sid i j
    let img ← if dealtBy i = [] then pure none else do
      let op ← H (.dealDraw rs (.opening vw₂)); let (head, pad) ← H (.image vw₂ i op)
      test (x.zeros → op ≠ 0 ∧ ∀ k, pad k ≠ 0)
      pure (some (head, List.zipWith Wide.xor (E.map fun y => Wide.of (Common.image A y.2)) (List.ofFn pad)))
    let m : ThirdEntry (setting ρ W) := ⟨out.map (·.2.1), ← keyId κ sid i i, ids, none, img⟩
    pure (.three m (out.map (·.1)),
      some (.three run rs vw₁ vw₂ e₁ rho sid (fun j => (out[(above i).idxOf j]?.map (·.2.2)).getD 0) m))
  | .three run rs vw₁ vw₂ e₁ rho sid upper mine, .three e parcel => do
    let pid ← H (.description p)
    test (e i = mine ∧ (∀ j ∈ below i, (parcel j).2.length = (sent j i).length) ∧ ∀ j, (e j).tags.length = (above j).length ∧
      Listed j (e j).pairIds (e j).sessionKey ∧ (e j).images.map (·.2.length) = if dealtBy j = [] then none else some (dealtBy j).length)
    let dk := (W.kem.gen (← H (.draw run vw₁ .kem))).2
    let got ← (below i).mapM fun j => do
      let ps ← H (.pair (W.kem.dec dk (parcel j).1) vw₂ (number j) (number i) (parcel j).1)
      test ((e j).tags[(above j).idxOf i]? = some (← H (.tag ps (parcel j).2)))
      let y := hide (parcel j).2 (← H (.pad ps))
      test ((e₁ j).deal j i = some (← H (.dealDigest pid j i y))); pure (y, ← H (.give ps))
    let vw₃ ← view vw₂ 3 fun j => .three (e j)
    let op ← if dealtBy i = [] then pure none else some <$> H (.dealDraw rs (.opening vw₂))
    pure (.four op, some (.four run rs vw₂ vw₃ rho sid e (fun j => (got[j.val]?.map (·.2)).getD (upper j))
      (fun j => (got[j.val]?.map (·.1)).getD []) op))
  | .four run rs vw₂ vw₃ rho sid e₃ ps got mine, .four e => do
    test (e i = mine ∧ ∀ j, (e j).isSome ↔ dealtBy j ≠ [])
    let pads ← (parties _).mapM fun j => (e j).elim (pure []) fun op => do
      let (head, pad) ← H (.image vw₂ j op); test ((e₃ j).images.map (·.1) = some head); pure (List.ofFn pad)
    let im (C : PieceSet (setting ρ W)) : Option (Vec 6 Fq) := do
      let j ← dealer C; let k := (dealtBy j).idxOf C
      Wide.read (Wide.xor (← (← (e₃ j).images).2[k]?) (← (← pads[j.val]?)[k]?))
    test (∀ C, (im C).isSome)
    let pub : Public (setting ρ W) := ⟨rho, sid, fun j => ((e₃ j).rootId, (e₃ j).pairIds, (e₃ j).sessionKey), fun C => (im C).getD 0⟩
    let vw₄ ← view vw₃ 4 fun j => .four (e j)
    let gid ← H (.group (← H (.description p)) vw₄ (← H (.publicValues pub)))
    let κ ← (others i).mapM fun j => H (.pairKey (ps j))
    let sp ← (held i).mapM fun C => match dealer C with
      | some j => if j = i then H (.dealDraw rs (.seed C)) else pure ((got j).getD ((sent j i).idxOf C) 0)
      | none => failure
    let sec := flat ((← H (.dealDraw rs .root)) :: κ ++ sp)
    let mac ← H (G := setting ρ W) (.mac seed gid (number i) sec); let b : Box := (xorBytes sec (← H (.box seed mac)).bytes, mac)
    discard (load pub i (keys (← unbox seed gid (number i) b))); test (x.zeros → b.1 ≠ sec)
    pure (.certification vw₄ pub (b, ← identitySign seed "certify" (← H (.certify gid (number i) b)) (← H (.draw run vw₄ .sig))), none)
  | _, _ => failure

section
open Rime.Masked
/-- What a process keeps under each handle: whether the handle was offered, the values of a Commit, and the values and
session of a Reveal. Each step takes the state that the step before it left and uses it up (V11), but a Reveal whose signer set lacks the party, or whose
context has 256 bytes or more, leaves it in place. -/
structure Store (ρ : Row) (W : World ρ.n) where
  (offered : Dig → Bool) (committed : Dig → Option (Values ρ)) (revealed : Dig → Option (Values ρ × Session ρ W))
/-- The steps Offer, Commit, Reveal and Sign of the masked form, on a group that Check gave and the share that Load gave.
Commit draws K nonces and sends their cells under a pad. Reveal checks (V12) and (V13), computes μ and the session
identifier, and binds it. Sign checks the openings of the commitments (V15), computes the picks and the challenges,
runs the accept test on each attempt (V16), and answers each flagged attempt with a masked response. The notes that a
step leaves record the offers, commitments, bound sessions and answered attempts. -/
def session (g : Group (setting ρ W)) (a : Share (setting ρ W)) :
    (y : Req ρ W) → Store ρ W → Z ρ W (Option y.Rep × Store ρ W × List (Note (setting ρ W)))
  | .offer, s => do let hd ← offer; pure (some hd, { s with offered := update s.offered hd true }, [.offer])
  | .commit hd salt, s => if s.offered hd then do
      let s' := { s with offered := update s.offered hd false }; let v ← values g a hd salt
      if ∀ k, (v.nonce k).isSome then do
        let hd' ← offer
        pure (some (v.commit, fun k => (cellOf (Common.image g.A ((v.nonce k).getD 0))).wrap + v.pad k, hd'),
          { s' with offered := update s'.offered hd' true, committed := update s.committed hd v }, [.offer, .commit])
      else pure (none, s', [.commit])
    else pure (none, s, [])
  | .reveal hd S cms sum ctx msg, s => match s.committed hd with
    | some v => if a.i ∈ S.1 ∧ ctx.length < 256 then
        let s' := { s with committed := update s.committed hd none }
        if cms a.i = v.commit then do
          let mu ← digest fips g.pk (format ctx msg); let con ← Masked.H (.session g.gid mu S (cms ·) sum)
          pure (some v.sd, { s' with revealed := update s.revealed hd (some (v, ⟨S, mu, con, cms, sum⟩)) },
            [.bind S con (format ctx msg)])
        else pure (none, s', [])
      else pure (none, s, [])
    | none => pure (none, s, [])
  | .sign hd sd, s => match s.revealed hd with
    | some (v, c) => do
      let s' := { s with revealed := update s.revealed hd none }
      let o ← each ρ.n fun j => if j ∈ c.S.1 then Masked.H (.commit g.gid j (sd j)) else pure (c.commits j, 0)
      if ∀ j, (o j).1 = c.commits j then do
        let pk ← picks g fips c (∑ j, (o j).2)
        if ∃ k, (pk k).isSome then do
          let lb ← Masked.H (.challenges c.ssid fun k => (pk k).elim (List.replicate 48 0) (·.ctilde))
          let z ← each ρ.K fun k => (pk k).elim (pure none) fun y => share a c.S v lb k y.c
          pure (some z, s', [.answer c.ssid ((List.finRange ρ.K).filterMap fun k => (z k).bind fun _ => (pk k).map (k, ·.point))])
        else pure (none, s', [])
      else pure (none, s', [])
    | none => pure (none, s, [])
end

/-- The adversary's moves other than oracle calls. name names the group description once. start starts a run of key
generation for an honest party. deliver hands a reply to a run, which the runs' numbers name in the order of their
starts. recover hands recovery data to Recover for an honest party; a success makes a new process. ack asks an honest
party to acknowledge a group identifier. request sends a session request to a process. -/
inductive Move (ρ : Row) (W : World ρ.n)
  | name (p : Description (setting ρ W)) | start (i : Fin ρ.n) | deliver (m : ℕ) (r : Reply (setting ρ W))
  | recover (i : Fin ρ.n) (r : RecoveryData (setting ρ W)) | ack (i : Fin ρ.n) (gid : Dig) | request (m : ℕ) (y : Masked.Req ρ W)
abbrev Move.Reply : Move ρ W → Type
  | name _ => Unit | start _ | deliver .. => Option (Message ρ W) | recover .. => Bool | ack .. => Option W.identity.Sig
  | request _ y => Option y.Rep
/-- The identity public keys that the game shows: that of each honest party, and none for corrupt ones. -/
abbrev Keys (ρ : Row) (W : World ρ.n) := Fin ρ.n → Option W.identity.VK
/-- The notes of the honest processes, each with its group identifier and party. -/
abbrev Log (ρ : Row) (W : World ρ.n) := List (Dig × Fin ρ.n × Note (setting ρ W))
/-- The game's state: all parties' seeds, the honest identity keys, the named description, the runs with their parties,
the processes with their groups and shares, the states kept under handles, and the log. -/
structure State (ρ : Row) (W : World ρ.n) where
  (seed : Fin ρ.n → Key) (vk : Keys ρ W) (description : Option (Description (setting ρ W))) (runs : List (Fin ρ.n × Option (Run (setting ρ W))))
  (processes : List (Group (setting ρ W) × Held (setting ρ W))) (kept : ℕ → Store ρ W) (log : Log ρ W)
/-- The game's first step: it draws a 32-byte seed for every party and shows the identity keys of the honest ones. -/
def setup : X (signer ρ W) (Keys ρ W × State ρ W) := do
  let seed ← sample (unif (Fin ρ.n → Key))
  let xi ← each ρ.n fun j => if j ∉ W.C then (H (T := signer ρ W) (.identity (seed j))).run else pure none
  let vk := fun j => (xi j).map fun y => (W.identity.gen y).1
  pure (vk, ⟨seed, vk, none, [], [], fun _ => ⟨fun _ => false, fun _ => none, fun _ => none⟩, []⟩)
/-- How the game answers each move. A description is accepted once, if its name has under 256 bytes, its keys are distinct
and each honest party's key stands at its place (V1). Runs, Recover and acknowledgements are refused for corrupt
parties. -/
def answer : (y : Move ρ W) → State ρ W → X (signer ρ W) (y.Reply × State ρ W)
  | .name p, s => pure ((), if s.description = none ∧ p.name.length < 256 ∧ Injective p.keys ∧ ∀ j ∉ W.C, s.vk j = some (p.keys j)
      then { s with description := p } else s)
  | .start j, s => match s.description with
    | some p => if j ∉ W.C then
        (round1 p (s.seed j) j).run >>= fun o => pure (o.map (·.1), { s with runs := s.runs ++ [(j, o.map (·.2))] })
      else pure (none, s)
    | none => pure (none, s)
  | .deliver m r, s => match s.description, s.runs[m]? with
    | some p, some (j, some a) =>
      (round x p (s.seed j) j a r).run >>= fun o => pure (o.map (·.1), { s with runs := s.runs.set m (j, o.bind (·.2)) })
    | _, _ => pure (none, s)
  | .recover j r, s => match s.description with
    | some p => if j ∉ W.C then
        (recover p (s.seed j) j r).run >>= fun o => pure (o.isSome, { s with processes := s.processes ++ o.toList })
      else pure (false, s)
    | none => pure (false, s)
  | .ack j gid, s => if j ∉ W.C then do
      let rnd ← sample (unif Key); (·, s) <$> (identitySign (s.seed j) "ack" gid rnd).run
    else pure (none, s)
  | .request m y, s => match s.processes[m]? with
    | some (g, a) => (fun r => (r.1, { s with kept := update s.kept m r.2.1, log := r.2.2.map (g.gid, a.i, ·) ++ s.log }))
        <$> (session g a.toShare y (s.kept m)).via (a.answer (T := signer ρ W))
    | none => pure (none, s)
/-- The counts of the proof: qH calls of the oracles by the adversary (proofs/rime.md also counts honest calls), qRun runs of key generation in all, qG runs of one
honest party, qOff offers, and under each group identifier qC commitments and qS bound session identifiers. -/
structure Counts where (qH qRun qG qOff qC qS : ℕ)
/-- The run of the game kept the counts. If least holds, some honest party made at most qG runs; otherwise the party h of
the world did. -/
def Within (k : Counts) (least : Prop) (s : State ρ W) : Prop :=
  s.runs.length ≤ k.qRun ∧ (∃ j ∉ W.C, (least ∨ j = W.h) ∧ s.runs.countP (·.1 = j) ≤ k.qG) ∧
  s.log.countP (·.2.2 matches .offer) ≤ k.qOff ∧ ∀ gid,
    (under (G := setting ρ W) s.log gid).countP (·.2 matches .commit) ≤ k.qC ∧ #(sessionIds (under (G := setting ρ W) s.log gid)) ≤ k.qS
/-- The point y is the pick of a released attempt: some honest party bound a session with this identifier, and every
honest signer of that session answered it with the same attempt's flag set and this pick. -/
def Released (l : List (Fin ρ.n × Note (setting ρ W))) (y : Bytes) : Prop := ∃ (S : SignerSet (setting ρ W)) (con : Dig) (k : ℕ),
  (∃ j msg, (j, .bind S con msg) ∈ l) ∧ ∀ j ∈ S.1, j ∉ W.C → ∃ pts, (j, .answer con pts) ∈ l ∧ (k, y) ∈ pts
/-- What the adversary hands in: recovery data, a context, a message and a signature. -/
structure Output (ρ : Row) (W : World ρ.n) where (recoveryData : RecoveryData (setting ρ W)) (ctx msg sig : Bytes)
/-- The win, for an adversary that reports n calls. Check accepts the recovery data for the named description, the
signature verifies under the group's key with a context of under 256 bytes, and its challenge input μ ‖ w₁ is new: for
the weak win no honest party bound a session on the message, and otherwise the input is the pick of no released
attempt. The run kept the counts, and n is at most qH. -/
def final (k : Counts) (least : Prop) (weak : Bool) (f : Output ρ W × ℕ) (s : State ρ W) : X (signer ρ W) Bool :=
  s.description.elim (pure false) fun p => do
    (← (check p f.1.recoveryData).run).elim (pure false) fun g => do
      let l := under (G := setting ρ W) s.log g.gid; let msg := format f.1.ctx f.1.msg
      let a ← pointOf (fun y => call (Ora.f y)) g.pk msg f.1.sig
      pure (decide (f.1.ctx.length < 256 ∧ (∃ y ∈ a, if weak then ∀ j S con, (j, .bind S con msg) ∉ l else ¬ Released l y) ∧
        Within k least s ∧ f.2 ≤ k.qH))

/-- How the game realizes its random oracles. Z and V are the oracles' points and answers, with the laws ν. O and Rep are
the calls that the adversary makes and their answers, shown reads a call from the oracles, and text says how honest
code reads its uses of the hash from the oracles. -/
structure Face {G : Setting} (T : Signer G) where
  (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (O : Type) (Rep : O → Type)
  (shown : (o : O) → Prog Z V (Rep o)) (text : (z : Ora T) → Prog Z V z.Ans)
section
variable {G : Setting} {T : Signer G}
/-- A face with one random oracle for each use of the hash, as the proof's typed oracles. -/
def typed (T : Signer G) : Face T := ⟨Ora T, Ora.Ans, Ora.law, Ora T, Ora.Ans, fun z => call z, fun z => call z⟩
/-- SHAKE256 as one random function on byte strings, read with the specification's heads, lengths and encodings, and
ExpandA as one random function of ρ. If whole holds, a call shows the whole stream; otherwise it shows the bytes that
the model's answer at that input holds, then zeros. -/
def bytes (C : Whole.Coding T) (whole : Bool) : Face T :=
  ⟨Whole.Hash, Whole.Hash.Ans C.L, Whole.Hash.law C.L, Whole.Hash, Whole.Hash.Ans C.L,
    fun | .o y => Whole.shown C whole y <$> call (Whole.Hash.o y) | .a rho => call (Whole.Hash.a rho), C.text⟩
/-- SHAKE256 as one random function on byte strings, and SHAKE128 at the 34-byte inputs of ExpandA as one random function
with 8 blocks of output. A call of SHAKE256 shows the bytes of the model's answer at that input, then zeros. Honest code computes the matrix by ExpandA as FIPS
204 writes it, but with zeros where a stream runs out. This is the face closest to
the specification. -/
def both (C : Whole.Coding T) : Face T :=
  ⟨Wide.Spot ⊕ Whole.Hash, Wide.With (Whole.Hash.Ans C.L), laws (fun _ => unif Wide.Stream) (Whole.Hash.law C.L),
    Wide.Spot ⊕ Bytes, Two (fun _ => Wide.Stream) fun _ => B C.L,
    fun | .inl y => Wide.shake y | .inr y => Whole.shown C false y <$> Wide.bytes C (.o y), fun z => (C.text z).via (Wide.bytes C)⟩
end
variable (Φ : Face (signer ρ W))
abbrev Replies := Two Φ.Rep (Move.Reply (ρ := ρ) (W := W))
/-- An adversary: given the honest identity keys, a program that calls the oracles of a face and makes moves. -/
abbrev Player (α : Type) := Keys ρ W → Prog (Φ.O ⊕ Move ρ W) (Replies Φ) α
/-- How the game answers a call: an oracle call through the face, and a move through answer. -/
def host : (y : Φ.O ⊕ Move ρ W) → State ρ W → Prog Φ.Z Φ.V (Replies Φ y × State ρ W)
  | .inl o, s => (·, s) <$> Φ.shown o
  | .inr y, s => (answer x y s).via Φ.text
/-- The forgery game on a face, with its checks, counts, reading of the cap on runs, and notion of win. -/
def game (k : Counts) (least : Prop) (weak : Bool) : Game (Keys ρ W) (Replies Φ) (Output ρ W × ℕ) :=
  .on Φ.ν (setup.via Φ.text) (host x Φ) fun f s => (final k least weak f s).via Φ.text
/-- The adversary with a count of its own oracle calls. -/
def tallied {Φ : Face (signer ρ W)} (A : Player Φ α) : Player Φ (α × ℕ) := fun vk =>
  (A vk).serve (fun y n => (·, n + y.isLeft.toNat) <$> call y) 0
/-- The chance of a win with at most qH oracle calls by the adversary. The proof in proofs/rime.md also counts honest calls. -/
def printed (k : Counts) (least : Prop) (weak : Bool) (A : Player Φ (Output ρ W)) : ℝ := (game x Φ k least weak).chance (tallied A)
/-- The chance of a win with no cap on the adversary's calls. -/
def chance (k : Counts) (least : Prop) (weak : Bool) (A : Player Φ (Output ρ W)) : ℝ :=
  (game x Φ k least weak).chance fun vk => (·, 0) <$> A vk
end Rime.Model
