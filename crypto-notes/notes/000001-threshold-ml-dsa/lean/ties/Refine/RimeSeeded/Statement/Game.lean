import Refine.RimeSeeded.Statement.Calls
import Refine.Rime.Statement.Game
import Rime.Estimates.Statement
/-! # The forgery game with repairs, played with the translated calls

The adversary is that of the model's game on both hashes (Rime/Estimates/Repair/Model/Forgery.lean), but the translated code
answers it, and its messages to runs, processes and devices are strings of bytes. The host gives each call fresh bytes, and
keeps one state for each step under its handle. It hands a request the state under the request's first 64 bytes, from the
signer that made it, and the call uses that state up. SHAKE256 and SHAKE128 are random tables, while F, ML-DSA-87 and ML-KEM are fixed functions.

The host asks a helper for a parcel for another honest party only under a key that a new device showed for this key's name
and this place, which stands for check (V19). It gives Reveal and the calls of repair the name of the key and does not show it. So an
approval counts under the key of the process that gets it, no move names another key, and no bound rests on the refusal of such
a name, which guards only a host that takes the name from the approval and not from the signer. No move changes the memory of
a signer, so each helper passes the test on its mac and its list. Where a
request for a device's key fails at an acknowledgement, the host shows the key all the same, as the model asks for none. The
name follows from the recovery data by three calls of the hash, and that refusal from the name. For a host that shows them,
these calls count as the adversary's own. The number of new devices is fixed, they serve honest places alone, and refused steps of repair use up counts as in the model.

The log follows what crosses the wire, a failed draw at Commit, and an approved Reveal whose Sign in the same call fails. An
attempt is released once each honest signer has set its accept bit. The model's verifier judges the forgery, and Judged
links it to FIPS 204's Verify in pure mode, within the bounds of the crate mldsa on its streams. A panic, an overflow, a call
that does not return, and an answer of Recover, Reveal, Sign or a new device to data that do not decode or fail Check count
as a win. No game takes place if an honest seed gives no identity key. The adversary sees that a call refused,
and not why. It may ask for an acknowledgement on any name. It names one description, and the corrupt parties are fixed at
the start. The seeds of honest parties and of new devices never leak, also when they are lost. A new device has a seed of
its own, which shows no identity key and signs no acknowledgement. A host that copies a state, repeats fresh bytes on any
device, uses a seed under a second description, acknowledges on a repaired signer or passes on the reasons of refusals, which
depend on secrets, is outside the game. -/
noncomputable section
namespace Rime.Tie.Seeded
open Classical Function MeasureTheory Aeneas Aeneas.Std Rust rime
open Common hiding fixed
open Rime.Encoding hiding entryBytes publicBytes
open Rime.Estimates.Masked (Wraps Req Session)
open Rime.Estimates.Repair (Home Gift)
open Rime.Estimates.Repair.Model (Counts Move Sent once)
open Rime.Tie (decode slice handle returned spotBytes why dig flagBytes responsesBytes)
variable (φ : Fns) {ρ : Estimates.Row} (κ : Tie.Caps ρ.n) {α : Type}

/-! ## Tables -/
abbrev face := Estimates.shakes (wire φ κ)
abbrev Tables := (z : (face φ κ).Z) → (face φ κ).V z
instance (z : (face φ κ).Z) : MeasurableSpace ((face φ κ).V z) := ⊤
/-- The identity keys that the game shows. -/
abbrev Identities := Estimates.Repair.Model.Keys ρ (world φ κ)
variable {φ κ}
/-- The streams of the tables. SHAKE128 is read at the inputs of ExpandA alone. -/
def Tables.oracles (g : Tables φ κ) : Oracles (ρ := ρ.toRow) φ κ :=
  ⟨fun y => Estimates.Whole.stream (g (.inr (.o y))), fun y => if h : ∃ p, spotBytes p = y then Estimates.Whole.stream (g (.inl h.choose)) else 0⟩

/-! ## The game -/
/-- With a Reveal request the adversary names the signer set u, the context c and the message e that the application
approves, and the host adds the name of the process's key. In the calls of repair, k numbers a new device and q is the party whose place it takes. -/
inductive Call (φ : Fns) {ρ : Estimates.Row} (κ : Tie.Caps ρ.n)
  | name (p : Description (G φ κ)) | start (i : Fin ρ.n) | deliver (m : ℕ) (b : Slice U8) | recover (i : Fin ρ.n) (b : Slice U8)
  | ack (i : Fin ρ.n) (gid : Dig) | offer (m : ℕ) | commit (m : ℕ) (b : Slice U8) | reveal (m : ℕ) (b : Slice U8) (u : U16) (c e : Slice U8)
  | pair (m : ℕ) (b : Slice U8) (u : U16) (c e : Slice U8) | sign (m : ℕ) (b : Slice U8) | respond (m : ℕ) (b : Slice U8)
  | request (k : ℕ) (q : Fin ρ.n) (b : Slice U8) | give (m : ℕ) (q : Fin ρ.n) (ek : Slice U8)
  | take (k : ℕ) (q : Fin ρ.n) (b : Slice U8) (v : Slice (alloc.vec.Vec U8)) | reload (k : ℕ) (q : Fin ρ.n) (b c : Slice U8)
abbrev Replies (φ : Fns) {ρ : Estimates.Row} (κ : Tie.Caps ρ.n) := Two (face φ κ).Rep fun _ : Call φ κ => Option Bytes
abbrev Player (φ : Fns) {ρ : Estimates.Row} (κ : Tie.Caps ρ.n) (α : Type) := Identities φ κ → Prog ((face φ κ).O ⊕ Call φ κ) (Replies φ κ) α
/-- The states under handles. A state after Reveal comes with the session that its request named. -/
structure Kept (φ : Fns) {ρ : Estimates.Row} (κ : Tie.Caps ρ.n) where
  (offered : Dig → Option session.Offer) (committed : Dig → Option session.Committed)
  (revealed : Dig → Option (session.Revealed × Session ρ (world φ κ))) (flagged : Dig → Option session.Flagged)
/-- A process comes with its party, the group that the model's Check gives on its recovery data, and its device. The last
fields are the model's records of repair. -/
structure State (φ : Fns) {ρ : Estimates.Row} (κ : Tie.Caps ρ.n) where
  (seed : Fin ρ.n → Key) (devices : ℕ → Key) (vk : Identities φ κ) (description : Option (Description (G φ κ)))
  (runs : List (Fin ρ.n × Option keygen.KeyGen)) (processes : List (session.Signer × Fin ρ.n × Group (G φ κ) × Home (G φ κ)))
  (kept : ℕ → Kept φ κ) (log : Estimates.Repair.Model.Log ρ (world φ κ)) (crashed : Bool) (keys : List (ℕ × Dig × Fin ρ.n))
  (shown : List (Dig × Fin ρ.n × B 1568)) (helped : List (Gift (G φ κ))) (restores : ℕ)
def State.note (s : State φ κ) (m : ℕ) (k : Kept φ κ) (gid : Dig) (i : Fin ρ.n) (l : List (Note (G φ κ))) : State φ κ :=
  { s with kept := update s.kept m k, log := l.map (gid, i, ·) ++ s.log }
/-- Device k has shown the key ek for the place q. -/
def State.shows (s : State φ κ) (k : ℕ) (q : Fin ρ.n) (g : Group (G φ κ)) (ek : B 1568) : State φ κ :=
  { s with keys := once s.keys (k, g.gid, q), shown := (g.gid, q, ek) :: s.shown }
/-- The number of a party, as a word. -/
def word (q : Fin ρ.n) : U16 := ⟨.ofNat 16 (q.val + 1)⟩
variable (O : Oracles (ρ := ρ.toRow) φ κ)
/-- The session that a Reveal request names. -/
def named (g : Group (G φ κ)) (S : SignerSet (G φ κ)) (cms : Fin ρ.n → Dig) (sum : Wraps ρ) (ctx msg : Bytes) : Session ρ (world φ κ) :=
  let mu := value (oracle O) () (digest hf g.pk (format ctx msg)); ⟨S, mu, hs O (.session g.gid mu S (cms ·) sum), cms, sum⟩
/-- The points of the attempts whose bits are set in the reply out to a Sign request with the seeds sd. -/
def answered (g : Group (G φ κ)) (c : Session ρ (world φ κ)) (sd : Fin ρ.n → Seed) (out : Bytes) : List (ℕ × Bytes) :=
  let pk := value (oracle O) () (Estimates.Masked.picks g.toGroup hf c (∑ j ∈ c.S.1, (hs O (.commit g.gid j (sd j))).2))
  (List.finRange ρ.K).filterMap fun k : Fin ρ.K =>
    if (out.getD (k.val / 8) 0).val.testBit (k.val % 8) then (pk k).map (k.val, ·.point) else none
/-- What the host and the front read from bytes. The parts of a value that its bytes leave free are zero. -/
def ReadsReply (i : Fin ρ.n) (n : ℕ) (b : Bytes) (y : Reply (G φ κ)) : Prop :=
  (Fits i n y ∧ replyBytes i y = b) ∧ ∀ e x, y = .three e x → ∀ j ∉ below (G := G φ κ) i, x j = ((0 : B 1568), [])
def ReadsReveal (i : Fin ρ.n) (b : Bytes) (y : Req ρ (world φ κ)) : Prop :=
  IsReveal i b y ∧ ∀ hd S cms sum ctx msg, y = .reveal hd S cms sum ctx msg → ∀ j ∉ S.1, cms j = 0
def ReadsSign (hd : Dig) (S : SignerSet (G φ κ)) (b : Bytes) (sd : Fin ρ.n → Seed) : Prop := b = signBytes hd S sd ∧ ∀ j ∉ S.1, sd j = 0
def ReadsConfirmed (p : Description (G φ κ)) (b : Bytes) (y : RecoveryData (G φ κ)) : Prop :=
  ∃ data rest, data.length < 2 ^ 32 ∧ b = confirmedBytes data [rest] ∧ IsRecord p data y ∧ rest.length = 4627 * ρ.n
/-- An acknowledgement in the confirmed data b does not verify. -/
def Unacked (p : Description (G φ κ)) (g : Group (G φ κ)) (b : Bytes) : Prop :=
  ∃ data rest j, data.length < 2 ^ 32 ∧ b = confirmedBytes data [rest] ∧ ¬ Acks p g j ((rest.drop (4627 * j.val)).take 4627)
/-- The group of the recovery data that P reads, if they pass Check. -/
def checked (p : Description (G φ κ)) (P : RecoveryData (G φ κ) → Prop) : Option (Group (G φ κ)) := (decode P).bind fun y => run O () (check p y)
variable [X : rime.Ext]
/-- One call on the fresh bytes r and f, with d new devices. -/
def serve (d : ℕ) (r : Key) (f : Seed) : Call φ κ → State φ κ → Result (Option Bytes × State φ κ)
  | .name p, s => .ok (none, if s.description = none ∧ Names p ∧ ∀ j ∉ κ.C, s.vk j = some (p.keys j) then { s with description := p } else s)
  | .start i, s => s.description.elim (.ok (none, s)) fun p => if i ∈ κ.C then .ok (none, s) else do
      let w ← slice (paramsBytes (wire φ κ) p)
      let y ← keygen.KeyGen.start (arr _ (s.seed i)) w (arr _ r)
      match y with
      | .Ok (a, m) => .ok (bytes m.val, { s with runs := s.runs ++ [(i, some a)] })
      | .Err _ => .ok (none, { s with runs := s.runs ++ [(i, none)] })
  | .deliver m b, s => match s.runs[m]? with
    | some (i, some a) => do
      let y ← keygen.KeyGen.reply a b
      match y with
      | .Ok (.Round a' out) => .ok (bytes out.val, { s with runs := s.runs.set m (i, some a') })
      | .Ok (.Certified out) => .ok (bytes out.val, { s with runs := s.runs.set m (i, none) })
      | .Err _ => .ok (none, { s with runs := s.runs.set m (i, none) })
    | _ => .ok (none, s)
  | .recover i b, s => s.description.elim (.ok (none, s)) fun p => if i ∈ κ.C then .ok (none, s) else do
      let w ← slice (paramsBytes (wire φ κ) p)
      let y ← session.Signer.recover (arr _ (s.seed i)) w b
      match y with
      | .Ok x =>
        (checked O p (IsRecord p (bytes b.val))).elim (.fail .panic) fun g =>
          .ok (some [], { s with processes := s.processes ++ [(x, i, g, .inl i)] })
      | .Err _ => .ok (none, s)
  | .ack i gid, s => if i ∈ κ.C then .ok (none, s) else do
      let c ← slice (ascii "ack")
      let m ← slice gid.bytes
      let y ← describe.identity_sign (arr _ (s.seed i)) c m (arr _ r)
      match y with
      | .Ok out => .ok (bytes out.val, s)
      | .Err _ => .ok (none, s)
  | .offer m, s => (s.processes[m]?).elim (.ok (none, s)) fun (x, i, g, _) => do
      let (o, out) ← session.Signer.offer x (arr _ f)
      let k := s.kept m
      .ok (bytes out.val, s.note m { k with offered := update k.offered (fixed 64 out.val) o } g.gid i [.offer])
  | .commit m b, s => (s.processes[m]?).elim (.ok (none, s)) fun (x, i, g, _) =>
      let k := s.kept m; (k.offered (handle b)).elim (.ok (none, s)) fun o => do
      let k' := { k with offered := update k.offered (handle b) none }
      let y ← session.Signer.commit x o b (arr _ f)
      match y with
      | .Ok (c, o', out) => .ok (bytes out.val, s.note m { k' with
          offered := update k'.offered (fixed 64 (out.val.drop (out.length - 64))) o'
          committed := update k.committed (handle b) c } g.gid i [.offer, .commit])
      | .Err e => .ok (none, s.note m k' g.gid i (if why e = .nobody then [.commit] else []))
  | .reveal m b u c e, s => (s.processes[m]?).elim (.ok (none, s)) fun (x, i, g, _) =>
      let k := s.kept m; (k.committed (handle b)).elim (.ok (none, s)) fun w => do
      let k' := { k with committed := update k.committed (handle b) none }
      let y ← session.Signer.read_reveal x w b
      match y, decode (ReadsReveal (φ := φ) (κ := κ) i (bytes b.val)) with
      | .Ok q, some (.reveal _ S cms sum ctx msg) => do
          let z := named O g S cms sum ctx msg
          let y ← session.Signer.reveal x q (arr _ g.gid) u c e
          match y with
          | .Ok (next, out) => .ok (bytes out.val, s.note m { k' with revealed := update k.revealed (handle b) (some (next, z)) } g.gid i
              [.bind S z.ssid (format (bytes c.val) (bytes e.val))])
          | .Err _ => .ok (none, s.note m k' g.gid i [])
      | .Ok _, _ => .fail .panic
      | .Err _, _ => .ok (none, s.note m k' g.gid i [])
  | .pair m b u c e, s => (s.processes[m]?).elim (.ok (none, s)) fun (x, i, g, _) =>
      let k := s.kept m; (k.committed (handle b)).elim (.ok (none, s)) fun w => do
      let k' := { k with committed := update k.committed (handle b) none }
      let y ← pair.Signer.read_pair x w b
      match y, decode (ReadsReveal (φ := φ) (κ := κ) i ((bytes b.val).take (b.length - 48))) with
      | .Ok (q, other), some (.reveal _ S cms sum ctx msg) => do
          let z := named O g S cms sum ctx msg
          let y ← pair.Signer.reveal_and_flag x q (arr _ g.gid) u c e other.deref
          let k'' := { k' with revealed := update k.revealed (handle b) none }
          let bound := s.note m k'' g.gid i [.bind S z.ssid (format (bytes c.val) (bytes e.val))]
          match y with
          | .Ok (next, out) =>
            let sd : Fin ρ.n → Seed := fun j => if j = i then fixed 48 out.val else fixed 48 other.val
            .ok (bytes out.val, bound.note m { k'' with flagged := update k.flagged (handle b) next } g.gid i
              [.answer z.ssid (answered O g z sd (bytes (out.val.drop 48)))])
          | .Err _ => .ok (none, if Approves u c e S ctx msg then bound else s.note m k' g.gid i [])
      | .Ok _, _ => .fail .panic
      | .Err _, _ => .ok (none, s.note m k' g.gid i [])
  | .sign m b, s => (s.processes[m]?).elim (.ok (none, s)) fun (x, i, g, _) =>
      let k := s.kept m; (k.revealed (handle b)).elim (.ok (none, s)) fun (z, c) => do
      let k' := { k with revealed := update k.revealed (handle b) none }
      let y ← session.Signer.flag x z b
      match y with
      | .Ok (next, out) =>
        (decode (ReadsSign (handle b) c.S (bytes b.val))).elim (.fail .panic) fun sd =>
          .ok (bytes out.val, s.note m { k' with flagged := update k.flagged (handle b) next } g.gid i
            [.answer c.ssid (answered O g c sd (bytes out.val))])
      | .Err _ => .ok (none, s.note m k' g.gid i [])
  | .respond m b, s => (s.processes[m]?).elim (.ok (none, s)) fun (x, i, g, _) =>
      let k := s.kept m; (k.flagged (handle b)).elim (.ok (none, s)) fun z => do
      let k' := { k with flagged := update k.flagged (handle b) none }
      let y ← session.Signer.respond_to x z b
      match y with
      | .Ok out => .ok (bytes out.val, s.note m k' g.gid i [])
      | .Err _ => .ok (none, s.note m k' g.gid i [])
  | .request k q b, s => s.description.elim (.ok (none, s)) fun p => if ¬ (k < d ∧ q ∉ κ.C) then .ok (none, s) else do
      let w ← slice (paramsBytes (wire φ κ) p)
      let y ← repair.repair_key (arr _ (s.devices k)) w b (word q)
      match y, checked O p (ReadsConfirmed p (bytes b.val)) with
      | .Ok (gid, ek), some g => if dig gid = g.gid then .ok (bytes ek.val, s.shows k q g (fixed 1568 ek.val)) else .fail .panic
      | .Ok _, none => .fail .panic
      | .Err .Nobody, some g =>
        let ek := φ.ek (hk O (.mend (s.devices k) g.gid (.kem (q.val + 1))))
        if Unacked p g (bytes b.val) then .ok (ek.bytes, s.shows k q g ek) else .fail .panic
      | .Err _, _ => .ok (none, s)
  | .give m q ek, s => (s.processes[m]?).elim (.ok (none, s)) fun (x, i, g, h) =>
      if q ∉ κ.C ∧ q ≠ i ∧ (g.gid, q, fixed 1568 ek.val) ∉ s.shown then .ok (none, s) else do
      let y ← repair.Signer.repair_parcel x (arr _ g.gid) (word q) ek
      let s' := if q ∉ κ.C ∧ q ≠ i ∧ ek.length = 1568 then { s with helped := once s.helped (h, g.gid, i, q, fixed 1568 ek.val) } else s
      match y with
      | .Ok out => .ok (bytes out.val, s')
      | .Err _ => .ok (none, s')
  | .take k q b v, s => s.description.elim (.ok (none, s)) fun p => if ¬ (k < d ∧ q ∉ κ.C) then .ok (none, s) else do
      let w ← slice (paramsBytes (wire φ κ) p)
      let g := checked O p (IsRecord p (bytes b.val))
      let y ← repair.Signer.take_parcels (arr _ (s.devices k)) w b (arr _ (g.elim 0 (·.gid))) (word q) v
      let s' := (g.filter fun _ => v.length ≤ ρ.n).elim s fun g =>
        { s with keys := once s.keys (k, g.gid, q), restores := s.restores + 1 }
      match y, g with
      | .Ok out, some _ => .ok (bytes out.val, s')
      | .Ok _, none => .fail .panic
      | .Err _, _ => .ok (none, s')
  | .reload k q b c, s => s.description.elim (.ok (none, s)) fun p => if ¬ (k < d ∧ q ∉ κ.C) then .ok (none, s) else do
      let w ← slice (paramsBytes (wire φ κ) p)
      let y ← repair.Signer.recover_repaired (arr _ (s.devices k)) w b (word q) c
      match y with
      | .Ok x =>
        (checked O p (IsRecord p (bytes b.val))).elim (.fail .panic) fun g =>
          .ok (some [], { s with processes := s.processes ++ [(x, q, g, .inr k)] })
      | .Err _ => .ok (none, s)
/-- The identity key of each honest party, if its seed gives one. -/
def identities (seed : Fin ρ.n → Key) : Result (Identities φ κ) := each ρ.n fun j => if j ∈ κ.C then .ok none else do
  let y ← describe.identity_key (arr _ (seed j))
  match y with | .Ok k => .ok (some (fixed 2592 k.val)) | .Err _ => .ok none
omit X
/-- What the judge reads of the state: the description, the parties of the runs, the log and the records of repair. -/
def State.judged (s : State φ κ) : Estimates.Repair.Model.State ρ (world φ κ) :=
  ⟨s.seed, s.vk, s.description, s.runs.map (·.1, none), [], fun _ => ⟨fun _ => false, fun _ => none, fun _ => none, fun _ => none⟩, s.log,
    s.devices, [], s.keys, s.shown, s.helped, s.restores⟩
variable (code : Tables φ κ → rime.Ext) (k : Counts) (least : Prop) (c : Win)
def host (g : Tables φ κ) : (y : (face φ κ).O ⊕ Call φ κ) → State φ κ → PMF (Replies φ κ y × State φ κ)
  | .inl o, s => (·, s) <$> Common.fixed g ((face φ κ).shown o)
  | .inr y, s => (fun τ : Key × Seed => (returned (serve (X := code g) g.oracles k.devices τ.1 τ.2 y s)).getD
      (none, { s with crashed := true })) <$> unif _
variable (A : Player φ κ (Forgery (G φ κ)))
/-- The chance of a win on the tables g. -/
def wins (g : Tables φ κ) : ENNReal := ((unif ((Fin ρ.n → Key) × (Fin k.devices → Key))).bind fun seed =>
  (returned (identities (φ := φ) (κ := κ) (X := code g) seed.1)).elim (.pure true) fun vk => if ∃ j ∉ κ.C, vk j = none then .pure false else
    (lawWith (host code k g) (A vk) ⟨seed.1, fun l => if h : l < k.devices then seed.2 ⟨l, h⟩ else 0, vk, none, [], [],
      fun _ => ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩, [], false, [], [], [], 0⟩).map fun z =>
        z.2.crashed || value (oracle g.oracles) () (Estimates.Repair.Model.final k least c z.1 z.2.judged)) true
/-- Its mean from above, over tables that are drawn whole. -/
def chance : ℝ := (⨅ (u : Tables φ κ → ENNReal) (_ : Measurable u) (_ : wins code k least c A ≤ u),
  ∫⁻ g, u g ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure).toReal

/-! ## The adversary of the model's game -/
/-- What the front keeps: the description, the party and round of each run, the party of each process, the handles under
which the code holds a state (after Offer 0, Commit 1, Reveal 2 and Sign 3), and the signers of each session. -/
structure Front (φ : Fns) {ρ : Estimates.Row} (κ : Tie.Caps ρ.n) where
  (description : Option (Description (G φ κ))) (runs : List (Fin ρ.n × ℕ)) (processes : List (Fin ρ.n))
  (live : ℕ → ℕ → Dig → Bool) (signers : ℕ → Dig → Option (SignerSet (G φ κ)))
def Front.put (s : Front φ κ) (m step : ℕ) (hd : Dig) (b : Bool) : Front φ κ :=
  { s with live := update s.live m (update (s.live m) step (update (s.live m step) hd b)) }
abbrev Below (φ : Fns) {ρ : Estimates.Row} (κ : Tie.Caps ρ.n) :=
  Prog ((face φ κ).O ⊕ Move ρ (world φ κ)) (Estimates.Repair.Model.Replies (face φ κ))
def move (y : Move ρ (world φ κ)) : Below φ κ y.Reply := call (Sum.inr y)
def sentBytes : Sent ρ (world φ κ) → Bytes
  | .one e => messageBytes (φ := φ) (κ := κ) (.one e) | .two e => messageBytes (.two e) | .three e l => messageBytes (.three e l [])
  | .four op => messageBytes (φ := φ) (κ := κ) (.four op) | .certification vw pub s => messageBytes (.certification vw pub s)
/-- The front passes each call of a hash on. It decodes each message and passes it on as two moves at most. -/
def front (vk : Identities φ κ) : (y : (face φ κ).O ⊕ Call φ κ) → Front φ κ → Below φ κ (Replies φ κ y × Front φ κ)
  | .inl o, s => (·, s) <$> call (Sum.inl o)
  | .inr (.name p), s => (fun _ => (none, if s.description = none ∧ Names p ∧ ∀ j ∉ κ.C, vk j = some (p.keys j)
      then { s with description := p } else s)) <$> move (.name p)
  | .inr (.start i), s => (fun e => (e.map sentBytes,
      if s.description.isSome ∧ i ∉ κ.C then { s with runs := s.runs ++ [(i, 1)] } else s)) <$> move (.start i)
  | .inr (.deliver m b), s => (s.runs[m]?).elim (pure (none, s)) fun (i, n) =>
      let y := (decode (ReadsReply i n (bytes b.val))).getD (if n = 4 then .one fun _ => ⟨0, 0, []⟩ else .four fun _ => none)
      (fun e => (e.map sentBytes, { s with runs := s.runs.set m (i, n + 1) })) <$> move (.deliver m y)
  | .inr (.recover i b), s => (s.description.bind fun p => decode (IsRecord p (bytes b.val))).elim (pure (none, s)) fun y =>
      (fun e => if e then (some [], { s with processes := s.processes ++ [i] }) else (none, s)) <$> move (.recover i y)
  | .inr (.ack i gid), s => (fun e => (e.map B.bytes, s)) <$> move (.ack i gid)
  | .inr (.offer m), s => (fun e => (e.map B.bytes, e.elim s (s.put m 0 · true))) <$> move (.request m .offer)
  | .inr (.commit m b), s => let s' := s.put m 0 (handle b) false
      if s.live m 0 (handle b) ∧ b.length = 96 then (fun e => (e.map commitBytes,
        e.elim s' fun x => (s'.put m 0 x.2.2 true).put m 1 (handle b) true)) <$> move (.request m (.commit (handle b) (fixed 32 (b.val.drop 64))))
      else pure (none, s')
  | .inr (.reveal m b u c e), s => let s' := s.put m 1 (handle b) false
      match (s.processes[m]?).bind fun i => decode (ReadsReveal (φ := φ) (κ := κ) i (bytes b.val)) with
      | some (.reveal hd S cms sum ctx msg) => if s.live m 1 hd ∧ Approves u c e S ctx msg then
          (fun y => (y.map B.bytes, y.elim s' fun _ =>
            { s'.put m 2 hd true with signers := update s.signers m (update (s.signers m) hd S) })) <$>
            move (.request m (.reveal hd S cms sum ctx msg))
        else pure (none, s')
      | _ => pure (none, s')
  | .inr (.pair m b u c e), s => let s' := s.put m 1 (handle b) false
      match (s.processes[m]?).bind fun i => (i, ·) <$> decode (ReadsReveal (φ := φ) (κ := κ) i ((bytes b.val).take (b.length - 48))) with
      | some (i, .reveal hd S cms sum ctx msg) => if s.live m 1 hd ∧ Approves u c e S ctx msg ∧ ρ.t = 2 ∧ 48 ≤ b.length then
          move (.request m (.reveal hd S cms sum ctx msg)) >>= fun y => y.elim (pure (none, s')) fun own =>
            (fun f => (f.map fun f => own.bytes ++ flagBytes f, f.elim (s'.put m 2 hd false) fun _ => (s'.put m 2 hd false).put m 3 hd true)) <$>
              move (.request m (.sign hd fun j => if j = i then own else fixed 48 (b.val.drop (b.length - 48))))
        else pure (none, s')
      | _ => pure (none, s')
  | .inr (.sign m b), s => let s' := s.put m 2 (handle b) false
      match s.live m 2 (handle b), (s.signers m (handle b)).bind fun S => decode (ReadsSign (handle b) S (bytes b.val)) with
      | true, some sd => (fun f => (f.map flagBytes, f.elim s' fun _ => s'.put m 3 (handle b) true)) <$> move (.request m (.sign (handle b) sd))
      | _, _ => pure (none, s')
  | .inr (.respond m b), s => let s' := s.put m 3 (handle b) false
      match s.live m 3 (handle b), decode fun want : Fin ρ.K → Bool => bytes b.val = (handle b).bytes ++ flagBytes want with
      | true, some want => (fun z => (z.map responsesBytes, s')) <$> move (.request m (.answer (handle b) want))
      | _, _ => pure (none, s')
  | .inr (.request k q b), s => (s.description.bind fun p => decode (ReadsConfirmed p (bytes b.val))).elim (pure (none, s)) fun y =>
      (fun e => (e.map B.bytes, s)) <$> move (.requestRepair k y q)
  | .inr (.give m q ek), s => ((s.processes[m]?).filter fun _ => ek.length = 1568).elim (pure (none, s)) fun i =>
      (fun e => (e.map fun x => le16 (i.val + 1) ++ parcelBytes x, s)) <$> move (.help m q (fixed 1568 ek.val))
  | .inr (.take k q b v), s => ((s.description.bind fun p => decode (IsRecord p (bytes b.val))).filter fun _ => v.length ≤ ρ.n).elim
      (pure (none, s)) fun y => (fun e => (e.map boxBytes, s)) <$> move (.restore k y q ((owned v.val).filterMap (parcelOf q)))
  | .inr (.reload k q b c), s => ((s.description.bind fun p => decode (IsRecord p (bytes b.val))).filter fun _ =>
      c.length = 32 * secretLength (G := G φ κ) q + 64).elim (pure (none, s)) fun y =>
      (fun e => if e then (some [], { s with processes := s.processes ++ [q] }) else (none, s)) <$> move (.recoverDevice k y q (boxOf (bytes c.val)))
def Front.start : Front φ κ := ⟨none, [], [], fun _ _ _ => false, fun _ _ => none⟩
def toModel (A : Player φ κ α) : Identities φ κ → Below φ κ α := fun vk => Prod.fst <$> (A vk).serve (front vk) Front.start

/-- If returned signatures verify and ML-KEM keys of other lengths fail their check, an adversary wins against the code with at most the chance with
which it wins the model's game behind the front, and with the same chance if each seed gives a key. The front adds no call of a hash, and at most
doubles the messages. -/
def Carries : Prop := ∀ (φ : Fns), ∀ ρ ∈ Estimates.rows, ∀ (κ : Tie.Caps ρ.n) (code : Tables φ κ → rime.Ext), Sound φ →
  (∀ g, Computes (X := code g) φ g.oracles ∧ @Lengths (code g)) → ∀ k least c (A : Player φ κ (Forgery (G φ κ))),
    chance code k least c A ≤ Estimates.forgeChance (wire φ κ) k least c (toModel A) ∧
    ((∀ x, φ.made x) → chance code k least c A = Estimates.forgeChance (wire φ κ) k least c (toModel A)) ∧
    (∀ q, (∀ vk, Law.Calls Sum.isLeft (A vk) q) → ∀ vk, Law.Calls Sum.isLeft (toModel A vk) q) ∧
    ∀ N, Sends Sum.isLeft A N → Sends Sum.isLeft (toModel A) (2 * N)
/-- Each string of bytes that the host or the front decodes has one value at most. No parser is written here. The code's
own readers (read_reply, read_pending, read_sign, read_respond, check_confirmed and group::check) find these values by their lengths. -/
def Unique : Prop := ∀ (φ : Fns), ∀ ρ ∈ Estimates.rows, ∀ (κ : Tie.Caps ρ.n) (b : Bytes),
  (∀ i n, Set.Subsingleton {y | ReadsReply (φ := φ) (κ := κ) i n b y}) ∧
  (∀ p : Description (G φ κ), Set.Subsingleton {y | IsRecord p b y} ∧ Set.Subsingleton {y | ReadsConfirmed p b y}) ∧
  (∀ i, Set.Subsingleton {y | ReadsReveal (φ := φ) (κ := κ) i b y}) ∧ (∀ hd S, Set.Subsingleton {y | ReadsSign (φ := φ) (κ := κ) hd S b y}) ∧
  Injective (flagBytes (K := ρ.K))
/-- The matrix of a group that Check gives is ExpandA of its seed. -/
def Expanded : Prop := ∀ (φ : Fns) {ρ : Estimates.Row} (κ : Tie.Caps ρ.n) (O : Oracles (ρ := ρ.toRow) φ κ) p y,
  ∀ g ∈ run O () (check p y), g.A = O.matrix g.rho
/-- A signature that FIPS 204's Verify accepts under the key of a group gives a point to the model's judge. -/
def Judged : Prop := ∀ (φ : Fns) {ρ : Estimates.Row} (κ : Tie.Caps ρ.n) (O : Oracles (ρ := ρ.toRow) φ κ) (g : Group (G φ κ)) (ctx msg sig : Bytes),
  g.A = O.matrix g.rho → Fips204.verify Fips204.ml65 (xof O) Refine.Mldsa.used g.pk.encode msg sig ctx = some (some true) →
  ctx.length < 256 ∧ (value (oracle O) () (pointOf hf g.pk (format ctx msg) sig)).isSome
end Rime.Tie.Seeded
