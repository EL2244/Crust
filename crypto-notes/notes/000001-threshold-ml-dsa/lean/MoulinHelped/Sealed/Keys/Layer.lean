import MoulinHelped.Sealed.Layer
/-! # Helped Moulin under the sealed layer: key generation, resharing, batches, the deposit and online phases

This file adds key generation and resharing to `Sealed/Layer`, whose steps serve batches, the deposit and online phases of four and six rounds unchanged. Round 1 of a
key run carries the nonce and a ciphertext for each partner, on coins from the secret of the draw. The reply hands over ciphertexts,
whose hash stands in the list, and each pair key is the sum of two values under the two secrets. From round 3 on all parties seal
their messages. Old parties of a resharing send their masked shares in round 4, then view tags and empty messages in rounds 5 and 6, and new parties alone
tag rounds 7 to 9. An old party makes the outer tests alone on the replies to rounds 4 and 5. From the reply to round 7 of a resharing on, the
hash covers the list of new parties alone, where specs/moulin-majority-bytes.md lists all places, and free fields of the reply give the adversary
the same room. Both kinds of run end with the tag test, and a party stores only after it. The wide integers of key generation
come from the secret and the hash after round 23. A party stores its share with its keys to the parties of its committee.

What gives the adversary more. It starts each run with no approval, on any sharing that the party ever stored, and no test asks for
an empty disk. This covers restarts on old stores. Tests 4 and 5 of Admit, on approvals of runs and order numbers, are absent. Free
starts do no harm here only since `Setup.Ok` makes each committee fit, so no key can move to a committee with too many corrupt parties. The adversary may move
each key to the committee that it likes best, whose approvals then excuse.
A new party starts on any named key, which only the records of the honest old parties bind. From `Sealed/Layer` these points carry
over: supplied draws, copies, approvals of messages that stay, replies that are not parsed, and inputs out of turn that are refused.
Its set-up, its fixed store and its one uniform key for each pair do not. A party counts as good also if its nonce serves under another
identifier, or if a copy never steps from a state from which another process stepped.

Ideal or left out. Each machine starts with a uniform secret hedge and an honest key of the KEM, from a sound source. Honest steps have no other
coins, so all secrecy of a key run rests on these two. Hash, PRF and XOF are random oracles, and `Wire` gives the bytes of a sealed message, as in `Sealed/Layer`. The KEM is
ideal and never fails. The key of a machine is apart from all others. A ciphertext is a uniform string for each receiver and
coins, and its secret is a uniform string that the receiver and the makers of the ciphertext get. A corrupt receiver does not get the
coins, which decapsulation of ML-KEM would show. Each call of the KEM is a counted classical step, so coins cannot be searched offline,
and the terms of ML-KEM are absent (`Keys/RealKem` has the form with a KEM that all can run, with its terms). A pair key is kept as its name, the task and two ciphertexts, and formed at each use. Toward a machine
outside the run the steps read a stored or a spare uniform key, which no message of the specification reads. The pads of a key run after the commit point come
from the streams under the run key, where the specification expands the pair key on the identifier, and the wide integers from four streams under one seed. The draw holds neither kind nor role. A
process of a key run refuses handed view tags and never complains, and it says nothing on its last reply, whether the tests pass or fail.
Key files, marks, reports, order numbers, erasure, expiry and the clock are absent. A process tests the hash of its private part
before the sum, and reads its share and keys at the start. Committees are fixed with their T and f, no machine sits in two of them, a resharing goes to
another committee with the same parameter set, and corruption is static. `Setup.Ok` bounds it in each committee, and the bound T - 1 in `model` is not read.

A party also counts as good if it takes no step, which carries each resharing on a key that nobody stored.

What gives the adversary less. The good party of a batch is a signer, so beside T - 1 corrupt signers the
one honest signer bears no hit. A sharing is named by the identifier of the run that made it, so copies that stored under two hashes
of one run hold one sharing, and a start reads the first share that the party stored under a public part. Sessions that differ in the
name of the sharing alone are then one session, so the budget is stricter there than in the specification. The budget ranges over all
sessions of all keys, and the caps on identifiers of key runs stand in the goal (the claims allow 2^23 for key generation).

The goal is a forgery at approval: one set of T signers on any stored sharing of the same key generation and public key excuses a message. A resharing needs no approval, so approvals of any committee to which the network moved the key excuse a message. An approval
names the key, its key generation, the committee, the signers and the attempts, and not the sharing as in the specification. Approvals do not add up across
committees. `Keys/Secret` has the goal on keys and shares, and `Keys/OneKey` the claim that one identifier gives one public key. `Keys/Stored` has the consistency of
stored shares, with no report. -/
noncomputable section
namespace MoulinHelped.Sealed.Keys
open Classical Finset Function Common Common.Threshold
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α : Type}

/-! ## The KEM and the pair keys -/
abbrev Ct := Fin 1568 → Fin 256
/-- Coins of an encapsulation, or its secret. -/
abbrev Short := Fin 32 → Fin 256
/-- Encapsulate to party j on given coins, or ask for the secret of a ciphertext to j. -/
inductive Kem (G : Setup) | encaps (j : Party G) (coins : Short) | secret (j : Party G) (c : Ct)
abbrev Kem.Ans : Kem G → Type | encaps .. => Ct | secret .. => Short
/-- The ciphertexts and secrets so far, and who made which ciphertext. -/
structure Vault (G : Setup) where
  (made : List ((Party G × Short) × Ct) := []) (secrets : List ((Party G × Ct) × Short) := []) (knows : List (Option (Party G) × Party G × Ct) := [])
def Kem.serve {Q : Type} {R : Q → Type} (caller : Option (Party G)) : (x : Kem G) → Vault G → Prog Q R (x.Ans × Vault G)
  | .encaps j m, z => (fun c => (c, { z with made := ((j, m), c) :: z.made, knows := (caller, j, c) :: z.knows })) <$>
      (z.made.lookup (j, m)).elim (sample (unif Ct)) pure
  | .secret j c, z => if caller = some j ∨ (caller, j, c) ∈ z.knows then
      (fun k => (k, { z with secrets := ((j, c), k) :: z.secrets })) <$> (z.secrets.lookup (j, c)).elim (sample (unif Short)) pure
    else pure (0, z)
/-- The name of a pair key: the task of the run that made it, and the ciphertexts of the lower and of the higher party. -/
abbrev Handle (G : Setup) := Task G × Ct × Ct
/-- The names of a party's keys. With no name the spare key serves. -/
abbrev Ring (G : Setup) := Party G → Option (Handle G)
/-- The further points: the hash of handed ciphertexts, a half of a pair key, coins, and the streams of wide integers. -/
inductive More (G : Setup)
  | cts (c : Party G → Ct) | half (k : Short) (a b : Party G) (h : Handle G) | coins (sv : Dig) (t : Task G) (i j : Party G) | wide (seed : Dig)
abbrev More.Ans : More G → Type | coins .. => Short | wide _ => Fin 4 → Stream | _ => Dig
def More.law : (x : More G) → PMF x.Ans | cts _ => unif _ | half .. => unif _ | coins .. => unif _ | wide _ => unif _
abbrev Oracle (G : Setup) := Sealed.Oracle G ⊕ More G
abbrev Oracle.Ans (G : Setup) : Oracle G → Type := Two (Sealed.Oracle.Ans G) More.Ans
def Oracle.law (G : Setup) : (z : Oracle G) → PMF (Oracle.Ans G z) := laws (Sealed.Oracle.law G) More.law

/-! ## What a process asks -/
/-- A call of Sealed/Layer under the keys κ; the hash of ciphertexts; a ciphertext to j; a stream of a key run; wide integers. -/
inductive Wish (G : Setup)
  | old (κ : Ring G) (x : Want G) | cts (c : Party G → Ct) | send (s : Source) (t : Task G) (j : Party G)
  | flow (j : Party G) (h : Option (Handle G)) (rid : Dig) (out : Bool) | wide (s : Source) (th : Dig)
abbrev Wish.Ans : Wish G → Type | old _ x => x.Ans | cts _ => Dig | send .. => Ct | flow .. => PairStreams | wide .. => Vals
abbrev Acts (G : Setup) := Prog (Wish G) Wish.Ans
def wish (x : Wish G) : Acts G x.Ans := .ask x .ret
abbrev Real (G : Setup) := Prog (Oracle G ⊕ Kem G) (Two (Oracle.Ans G) Kem.Ans)
def point (x : Point G) : Real G x.Ans := .ask (.inl (.inl (.inr x))) .ret
def more (x : More G) : Real G x.Ans := .ask (.inl (.inr x)) .ret
def kem (x : Kem G) : Real G x.Ans := .ask (.inr x) .ret
/-- The ciphertext from a to b in the name h. -/
def Handle.from (h : Handle G) (a b : Party G) : Ct := if a < b then h.2.1 else h.2.2
/-- The wide integers from four streams. -/
def wideOf (s : Fin 4 → Stream) : Vals := fun k => (nth (fun n : Fin 1301 => drawGa (nth s) (13, 0) n) k : ℤ)
/-- The parties whose keys a call reads. -/
def peers (i : Party G) : Want G → List (Party G)
  | .runKey j _ | .tag j .. | .check j .. | .expects _ j _ => [j] | .close _ _ s .. | .due _ s _ => others s i
  | .deposit _ _ s | .padded _ s .. | .verdict _ s .. => others s i | _ => []
variable (i : Party G) (spare : Party G → Dig) (hedge : Dig)
/-- The key of party i toward j. -/
def keyOf (j : Party G) : Option (Handle G) → Real G Dig
  | none => pure (spare j)
  | some h => do
    let a ← more (.half (← kem (.secret j (h.from i j))) i j h); let b ← more (.half (← kem (.secret i (h.from j i))) j i h)
    pure fun k => a k ^^^ b k
def secretOf (s : Source) : Real G Dig := do point (.secret (← point (.draw hedge s)) i s.1)
def Wish.real : (x : Wish G) → Real G x.Ans
  | .old κ x => do
    let l ← (peers i x).mapM fun j => (j, ·) <$> keyOf i spare j (κ j)
    (x.real i (fun j => (l.lookup j).getD 0) hedge).via fun z => .ask (.inl (.inl z)) .ret
  | .cts c => more (.cts c)
  | .send s t j => do kem (.encaps j (← more (.coins (← secretOf i hedge s) t i j)))
  | .flow j h rid out => do
    let rk ← point (.keyed (← keyOf i spare j h) (.run rid (pairOf i j)))
    if out then point (.streams rk i j) else point (.streams rk j i)
  | .wide s th => do wideOf <$> more (.wide ((← point (.seeds (← secretOf i hedge s) th i)) 0))

/-! ## The inner steps of a key run -/
/-- The number that stands for an identifier in the public part of a share. -/
def code (x : Dig) : ℕ := Nat.ofDigits 256 ((List.ofFn x).map (·.1))
/-- The steps up to the next message, with the share that they store. -/
def asking (own : OutputShares) : PostCommit G α → X (PostCommit G α × Option (KeyInfo × Vals))
  | .ask (.store key share) k => (fun y => (y.1, some (key, share own))) <$> asking own (k ())
  | .ask x k => answered x >>= fun y => asking own (k y)
  | p => pure (p, none)
abbrev Moved (G : Setup) := Out G × Memory G × Option (KeyInfo × Vals)
variable (t : Task G) (m : Memory G)
def onward (a : Phase G) (p : PostCommit G (Option ReadyBatch)) : Code G (Moved G) := do
  let y ← (asking a.own p).via fun z => call (Need.ora z)
  let z ← send t true a y.1
  pure (z.1, { m with phases := update m.phases 0 (some z.2) }, y.2)
/-- The party fetches its streams and sends its message of round 2. -/
def dealt : Code G (Out G × Memory G) := do
  let keys ← each G.n fun j => do pure (← call (Need.stream t j true), ← call (Need.stream t j false))
  let y ← send t false ⟨i, ⟨t, [{}]⟩, ⟨keys, 0, 0⟩, [], none, none⟩ (match t.plan.party t i with | .send _ k => k {} 0 | p => p)
  pure (y.1, { batch := some y.2 })
/-- The commit point, as in Model/Game, with the stored share, the identifier and the wide integers w. -/
def entered (share : Vals) (rid : Dig) (w : Vals) (a : Batch G) (κ : PrepResult G) : Code G (Moved G) :=
  let out := κ.out i a.own + Pi.single .pad (padOver i (t.padSet i) a.own.streams .online); let m := { m with batch := some a }
  match t with
  | .keygen _ => onward t m ⟨i, a.transcript, out + Pi.single .wideMask w, [], none, none⟩ ((fun _ => none) <$> keygenFinish t i rid (code rid) (code rid))
  | .reshare S key ρ => onward t m ⟨i, a.transcript, fun x => match x, decide (i ∈ S) with
      | .key, true => share | .pad, true => cut (5912, 2608) (out .pad - out .part)
      | .keyMask, false => cut (5912, 2608) (out .keyMask) | .tagTest, false => skip (5912, 2608) (out .keyMask) | .pad, false => out .pad
      | _, _ => 0, [], none, none⟩ ((fun _ => none) <$> resharing t i key ρ (code rid))
  | _ => pure ((.quiet, 0), m, none)
/-- An old party of a resharing. -/
def Departs : Prop := t matches .reshare .. ∧ i ∉ t.receivers
/-- What an old party sends on reply number n + 1: an empty message in rounds 5 and 6. -/
def lingers (n : ℕ) : PostCommit G (Option ReadyBatch) := if n ≤ 4 then .send {} fun _ _ => .fail else .fail
/-- A reply from round 2 on. After its message of round 4, an old party of a resharing has no entry or tag to test, and takes no inner step. -/
def replied (share : Vals) (rid : Dig) (w : Vals) (r : Broadcast G) (handed : Bool → Party G → Vals) (tags : Party G → Mac) : Code G (Moved G) :=
  match m.phases 0, m.batch with
  | some a, _ => do
    let some (.inr p) ← hear t true a r handed tags | pure ((.quiet, 0), m, none)
    onward t m { a with transcript := ⟨t, r :: a.transcript.past⟩, wait := none } (if Departs i t then lingers a.transcript.past.length else p)
  | none, some a => do
    let some (.inr p) ← hear t false a r handed tags | pure ((.quiet, 0), m, none)
    let a := { a with transcript := ⟨t, r :: a.transcript.past⟩, wait := none,
                      own := ⟨a.own.streams, t.receives a.transcript.past.length a.own.received handed, a.own.dither⟩ }
    match p with
    | .done κ => entered i t m share rid w a κ
    | p => (fun y => (y.1, { m with batch := some y.2 }, none)) <$> send t false a p
  | none, none => pure ((.quiet, 0), m, none)

/-! ## A process -/
/-- The state of Sealed/Layer, the names of the keys, the share that the start read, and the ciphertexts sent. -/
structure Seat (G : Setup) where (proc : Proc G) (ring : Ring G) (share : Vals) (sent : Party G → Ct := 0)
/-- A stored share with its keys. -/
abbrev Record (G : Setup) := KeyInfo × Vals × Ring G
/-- All parties of a run. -/
def everyone : Finset (Party G) := t.parties ∪ t.receivers
/-- The parties with which i makes new keys: none in a batch, else all others, or for an old party of a resharing the new ones. -/
def mates : Finset (Party G) := match t with
  | .batch .. => ∅ | .keygen _ => t.parties.erase i | .reshare .. => if i ∈ t.receivers then (everyone t).erase i else t.receivers
/-- The parties that tag the message formed after d replies. -/
def tagging (d : ℕ) : Finset (Party G) := match t with
  | .reshare .. => if 6 ≤ d then t.receivers else everyone t | _ => taggers t d
/-- The threshold of a request is that of the committee. Batches need no set-up. -/
def formOf (W : Wire G) : Form G Unit := ⟨.ret ((), fun _ => false), fun l _ => l.head?.elim 0 (G.threshold ·.committee), W⟩
def old (κ : Ring G) (p : Steps G α) : Acts G α := p.via fun x => wish (.old κ x)
variable (W : Wire G) (a : Seat G)
/-- The inner steps read the streams of the run, test tags on the hash u and make tags on the hash v. -/
def Seat.needs (u v : Dig) : (x : Need G) → Acts G x.Ans
  | .stream _ j out => wish (.flow j (a.ring j) a.proc.rid out)
  | x => old a.ring (Sealed.needs i a.proc.rid u v x)
/-- The result of a step: the word, the process, and a share to store. -/
abbrev Result (G : Setup) := Option (Word G × Seat G × Option (Record G))
def Seat.drop : Acts G (Result G) := pure (some (.nothing, { a with proc.live := false }, none))
/-- The reply to round 1 of a key run, with the ciphertexts for this party. -/
def Seat.greet (nonces : Party G → Dig) (cts : Party G → Ct) (list : Party G → Dig) : Acts G (Result G) := do
  let t := a.proc.t
  if list i ≠ (← wish (.cts (only (mates i t) cts))) ∨ nonces i ≠ a.proc.nonce then a.drop else
  let rid ← old a.ring (want (.hash (.rid t (only (everyone t) nonces))))
  let th ← old a.ring (want (.hash (.view rid {} (only (everyone t) list))))
  let a : Seat G := { a with
    proc := { a.proc with rid := rid, first := th, th := th }
    ring := fun j => if j ∈ mates i t then some (if i < j then (t, a.sent j, cts j) else (t, cts j, a.sent j)) else a.ring j }
  let y ← (dealt i t).via (a.needs i th th)
  pure (some (match y.1.1 with | .sent b => .deal b [] [] | _ => .nothing, { a with proc.memory := y.2 }, none))
/-- A later reply of a key run. The party tests its hash, then the sum, then the inner reply, and says nothing if one fails. -/
def Seat.reply (r : Broadcast G) (handed : Bool → Party G → Vals) (tags : Party G → Mac) (sum : Option Mark) (list : Party G → Dig) :
    Acts G (Result G) := do
  let p := a.proc; let s := tagging p.t p.depth
  if list i ≠ (← old a.ring (want (.hash (.part handed tags sum)))) then a.drop else
  if ¬ (← if p.depth = 1 then pure sum.isNone else sum.elim (pure false) fun y => old a.ring (want (.due p.th s y))) then a.drop else
  let th ← old a.ring (want (.hash (.view p.th r (only s list))))
  let w ← if p.t matches .keygen _ ∧ commits p.memory then wish (.wide p.source th) else pure 0
  let y ← (replied i p.t p.memory a.share p.rid w r handed tags).via (a.needs i p.th th)
  let p := { p with th := th, past := r :: p.past, memory := y.2.1 }
  let .sent b := y.1.1 | a.drop
  let last := Departs i p.t ∧ p.depth = 5
  let z ← old a.ring (want (.close .view th (tagging p.t p.depth) last (p.bytes i (formOf W) b 0 y.1.2)))
  pure (some (.sealed z, { a with proc := { p with live := ¬ last } },
    y.2.2.map fun x => (x.1, x.2, fun j => if j ∈ G.members x.1.committee then a.ring j else none)))
/-- The key of a task. -/
def keyIn : Task G → Option KeyInfo | .batch _ key _ | .reshare _ key _ => some key | .keygen _ => none
/-- An input of Sealed/Layer, or the reply to round 1 of a key run. -/
inductive Given (G : Setup) | layer (x : Input G Unit) | greet (nonces : Party G → Dig) (cts : Party G → Ct) (list : Party G → Dig)
def Seat.take (armed : List (Request (types G Unit))) : Given G → Acts G (Result G)
  | .layer x => if a.proc.t matches .batch .. then
      Option.map (fun y => (y.1, { a with proc := y.2 }, none)) <$>
        old a.ring (a.proc.take i (formOf W) ((keyIn a.proc.t).toList.map (i, ·, a.share)) armed x)
    else match x with
      | .reply r handed tags sum list => if a.proc.live ∧ a.proc.waits then a.reply i W r handed tags sum list else pure none
      | _ => pure none
  | .greet nonces cts list => if a.proc.live ∧ a.proc.depth = 0 ∧ ¬ a.proc.t matches .batch .. then a.greet i nonces cts list else pure none

/-! ## The scheme -/
inductive Order (G : Setup) | start (p : ℕ) (t : Task G) (s : Source) | copy (p p' : ℕ) | give (p : ℕ) (x : Given G)
/-- The approved requests, each share that the machine ever stored, and its processes. -/
structure Desk (G : Setup) where
  (armed : List (Request (types G Unit)) := []) (records : List (Record G) := []) (procs : ℕ → Option (Seat G) := fun _ => none)
/-- The word, the ciphertexts of round 1, the session and number of the step as in Sealed/Layer, and the public part of a stored share. -/
structure Said (G : Setup) where (word : Word G := .nothing) (cts : List Ct := []) (mark : Option (Task G × Dig × ℕ) := none) (stored : Option KeyInfo := none)
/-- The share and the keys that a start reads. A party of a batch, and an old party of a resharing, must hold the sharing. -/
def Desk.holds (d : Desk G) (t : Task G) : Option (Vals × Ring G) :=
  if i ∈ t.parties then (keyIn t).elim (some (0, fun _ => none)) (d.records.lookup ·) else some (0, fun _ => none)
def Desk.step (d : Desk G) : Command (types G Unit) ⊕ Order G → Acts G (Said G × Desk G)
  | .inl (.sign r) => pure ({}, { d with armed := r :: d.armed })
  | .inl _ => pure ({}, d)
  | .inr (.start p t s) => match d.holds i t with
    | some y => if d.procs p = none ∧ t.Ok ∧ i ∈ everyone t then do
        let u ← wish (.old y.2 (.nonce s)); let l := (mates i t).sort (· ≤ ·); let c ← l.mapM fun j => wish (.send s t j)
        pure ({ word := .nonce u, cts := c }, { d with
          procs := update d.procs p (some ⟨{ t := t, source := s, nonce := u }, y.2, y.1, fun j => ((l.zip c).lookup j).getD 0⟩) })
      else pure ({}, d)
    | none => pure ({}, d)
  | .inr (.copy p p') => pure ({}, if d.procs p' = none then { d with procs := update d.procs p' (d.procs p) } else d)
  | .inr (.give p x) => do
    let some a := d.procs p | pure ({}, d)
    let some (w, b, y) ← a.take i W d.armed x | pure ({}, d)
    let n := b.proc.depth
    pure ({ word := w, mark := if n = 0 then none else some (b.proc.t, b.proc.rid, a.proc.age), stored := y.map (·.1) },
      { d with records := d.records ++ y.toList, procs := update d.procs p (some { b with proc.age := if n = 0 then 0 else a.proc.age + 1 }) })
/-- The scheme. A machine starts with its spare keys and its hedge. -/
@[reducible] def layered : Scheme (types G Unit) (Oracle G) (Oracle.Ans G) where
  In := Order G
  Out := Said G
  State := ((Party G → Dig) × Dig) × Desk G
  Shared := Vault G
  Ask := Kem G
  Ans := Kem.Ans
  setup := do
    let K ← sample (unif (Party G × Party G → Dig)); let hedge ← sample (unif (Party G → Dig))
    pure (([], ()), fun i => ((fun j => K (pairOf i j), hedge i), {}), {})
  card _ i := i
  coins := .pure ()
  step i _ x _ s := (fun y => ((y.1, []), s.1, y.2)) <$> (s.2.step i W x).via (Wish.real i s.1.1 s.1.2)
  ideal _ caller x z := x.serve caller z
  verify _ k msg σ := (do KeyOnly.accepts hash 55 ⟨k.1, ← call (Ora.a k.1), k.2⟩ msg σ : X _).via fun z => .ask (.inl (.inl z)) .ret

/-! ## The budget and the goal -/
variable {W} (w : Log (layered W))
def ages (j : Party G) (rid : Dig) : List ℕ := w.events.filterMap fun
  | .step i _ _ ⟨_, _, some (_, x, n), _⟩ _ => if i = j ∧ x = rid then some n else none
  | _ => none
/-- Party j is honest, and its steps under rid lie on one line. -/
def Good (j : Party G) (rid : Dig) : Prop := ¬ w.Corrupt j ∧ (ages w j rid).Nodup
/-- An honest party stepped under rid, on the task t. -/
def Ran (t : Task G) (rid : Dig) : Prop := ∃ i run x y n notes, .step i run x y notes ∈ w.events ∧ y.mark = some (t, rid, n)
/-- Each session has a good party: a signer of a batch, or any party of a key run. -/
def Budget : Prop := ∀ t rid, Ran w t rid → ∃ g ∈ (if t matches .batch .. then t.signers else everyone t), Good w g rid
/-- The caps count identifiers, so they bind copies too. -/
def Capped : Prop := {rid | ∃ ρ, Ran w (.keygen ρ) rid}.ncard ≤ G.maxKeys ∧ {rid | ∃ S key ρ, Ran w (.reshare S key ρ) rid}.ncard ≤ G.maxReshares
/-- An honest party stored a share with this public part. -/
def Stored (key : KeyInfo) : Prop := ∃ i run x y notes, .step i run x y notes ∈ w.events ∧ y.stored = some key
/-- All honest parties of some set of T signers approved the message, for a stored sharing of the same key generation with the same public key. -/
def Excused (key : KeyInfo) (msg : Bytes) : Prop := ∃ key' S ts, Stored w key' ∧ key'.keyNo = key.keyNo ∧ key'.rho = key.rho ∧ key'.t = key.t ∧
  S ⊆ G.members key'.committee ∧ #S = G.threshold key'.committee ∧ ∀ j ∈ S \ G.corrupt, w.Approved j ⟨holding G Unit (formOf W).level [key'] key', S, msg, .attempts ts⟩
def model (W : Wire G) : Model (layered W) := .static fun c => c.T - 1
/-- The adversary names a stored sharing, a message and a signature. -/
abbrev Claim := KeyInfo × Bytes × Sig
def forged (f : Claim) (g : Config (layered W)) : Prog (Oracle G) (Oracle.Ans G) Prop := do
  pure ((← (layered W).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2) ∧ Stored g.log f.1 ∧ ¬ Excused g.log f.1 f.2.1 ∧ Budget g.log ∧ Capped g.log)
/-- The chance of a forgery within the budget and the caps. -/
def forgery (W : Wire G) (A : Threshold.Adversary (layered W) Claim) : ℝ := (model W).adv (.random (Oracle.law G)) G.corrupt forged A
end MoulinHelped.Sealed.Keys
