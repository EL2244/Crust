import MoulinMajority.Sealed.Adaptive.Layer
import MoulinMajority.Model.Bytes.Wire
/-! # Majority Moulin under the sealed layer with falls: key generation, resharing, batches and online phases, with a real KEM

The processes are those of `Sealed/Keys/Layer` with the KEM of `Sealed/Keys/RealKem/Layer`, copied to the types of the game with falls (`Keys/Same` proves this step by step). There is one change in the code: the PRF under the
secret of a ciphertext is an oracle on bytes, whose input ends with the two ciphertexts of the pair, and a half of a pair key is the first 64 bytes of its answer. The input begins with a one-to-one code of the task and
the two parties, and orders the ciphertexts by direction. The specification has a hash of the description or of the task there, and puts the ciphertext of the lower index first. The KEM is free code and calls none of
the oracles. There is no set-up of keys to sign with. All machines start honest and empty, and each key generation and resharing runs under the layer. The adversary is the network and the coordinator. It supplies each draw, copies processes, starts each run with no approval, and lets any
machine fall between two steps. A machine stands until it falls. A party of a batch and an old party of a resharing start on any sharing that they ever stored, and a new party on any named key, which only the records of the
standing old parties bind.

*What a fall shows.* It shows the seed of the machine's KEM key, its hedge and spare keys, each secret that it encapsulated, each share that it ever stored, its approvals, and the memory of each of its processes. Nothing is
erased. With the supplied draws and the recorded inputs, seed, hedge and spare keys give each value that a process ever held, the coins of its ciphertexts among
them, by calls of the oracles. The adversary speaks for the machine from then on.
All oracles are random, and the reductions program some of them at a fall (`Keys/Statement`).

*What is refused.* No first fall of a machine is refused, also past the bound f. The game answers nothing to a second fall, to a step of a fallen machine, to a second command under one run number, and to a read of the directory in the
name of a standing machine. A machine ignores a command to make or to move a key, since orders start key runs. It ignores a start at a place that holds a process, on a task that is not fit or does not name it, or on a sharing that it must hold
and does not. A process refuses an input out of turn, but for one reply after round 6 of an online phase. A process of a key run drops its run, with no
complaint, at a reply that fails a test.

*The budget* is read at the end. At most f members of each committee have fallen, and each session under which a machine stepped has an eligible party that never fell and whose steps lie on one line: a signer of a batch, or any party of a
key run. The caps on key generations and resharings count identifiers, and are read at the end too. Budget and caps range over all committees and keys, where
proofs/resets-moulin-majority.md counts key by key and hands a key over once its budget fails. So one
committee past its bound, one session with no good party, or a passed cap voids the claims on all keys, for good. Five steps at each member of any one committee do this, with no fall and no approval (15 steps at
N = 3, `Keys/WitnessVoids`), where proofs/resets-moulin-majority.md gives up the key of this session alone. A committee must stay under its bound also after its
key has moved on, so Corollary H of that file is left out.

*The goals.* A forgery or a secret key counts under each sharing that a party stored while it stood, and a share counts if its holder never fell. A message is excused by one signing set, for any stored sharing with the same identifier
of key generation, whose standing members all approved one request. Members that fell need not approve. A request names the signers and the attempts, of which there may be none. An approval of the specification names
the sharing and the message, the signers as an option, and never the attempts. The sharing may lie in another committee, and may carry another public key, since key consistency is not claimed. The excuse is read at the end
and at approval, where proofs/resets-moulin-majority.md reads the start of the phase. So T - f approvals and f falls, also later ones, excuse a message with no
session. A key moves with no approval to any other committee of the setup, so T and f
are those of the weakest committee. These are 65 approvals and 63 falls if each committee has T = 128. If one has T = 3, two approvals and one fall there excuse
a message under a key that 128 machines made. That file counts only the committees toward which a standing old party approved a move.

All other limits of the two files above hold here too, but for static corruption. All keys of the KEM come from honest key generation, since a machine has one key for life and starts honest.
Left out beside these: approvals and certificates of key runs, first bytes, bytes on the wire, a fall inside a step, a read that is no fall, erasure, the clock, key consistency,
identification, key files, three rounds and helped Moulin. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α : Type}

/-! ## The KEM and the pair keys -/
abbrev Ct := Fin 1568 → Fin 256
/-- Coins of an encapsulation, or its secret. -/
abbrev Short := Fin 32 → Fin 256
/-- Encapsulate to party j on given coins, or ask for the secret of a ciphertext to j. -/
inductive Kem (G : Setup) | encaps (j : Party G) (coins : Short) | secret (j : Party G) (c : Ct)
abbrev Kem.Ans : Kem G → Type | encaps .. => Ct | secret .. => Short
/-- The name of a pair key: the task of the run that made it, and the ciphertexts of the lower and of the higher party. -/
abbrev Handle (G : Setup) := Task G × Ct × Ct
/-- The names of a party's keys. With no name the spare key serves. -/
abbrev Ring (G : Setup) := Party G → Option (Handle G)
/-- The bytes of sealed messages, the KEM, and the first part of the input of a half of a pair key, which names the task and the two parties. -/
structure Gear (G : Setup) extends Wire G where
  (K : MoulinMajority.Kem) (head : Task G × Party G × Party G → Bytes) (apart : Injective head)
/-- The further points: the hash of handed ciphertexts, the PRF under the secret of a ciphertext, coins, and the streams of wide integers. -/
inductive More (G : Setup)
  | cts (c : Party G → Ct) | half (k y : Bytes) | coins (sv : Dig) (t : Task G) (i j : Party G) | wide (seed : Dig)
abbrev More.Ans : More G → Type | coins .. => Short | wide _ => Fin 4 → Stream | half .. => Stream | cts _ => Dig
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
  | .runKey j _ | .tag j .. | .check j .. | .expects _ j _ => [j] | .close _ _ s .. | .due _ s _ => others s i | _ => []
/-- The input of the half from a to b. -/
def Gear.input (W : Gear G) (a b : Party G) (h : Handle G) : Bytes := W.head (h.1, a, b) ++ List.ofFn (h.from b a) ++ [0, 0, 0] ++ List.ofFn (h.from a b)
/-- The first 64 bytes of two streams, added. -/
def joined (u v : Stream) : Dig := fun k => nth u k ^^^ nth v k
variable (W : Gear G) (i : Party G) (spare : Party G → Dig) (hedge : Dig)
/-- The key of party i toward j. -/
def keyOf (j : Party G) : Option (Handle G) → Real G Dig
  | none => pure (spare j)
  | some h => do
    let a ← more (.half (List.ofFn (← kem (.secret j (h.from i j)))) (W.input i j h))
    pure (joined a (← more (.half (List.ofFn (← kem (.secret i (h.from j i)))) (W.input j i h))))
def secretOf (s : Source) : Real G Dig := do point (.secret (← point (.draw hedge s)) i s.1)
def Wish.real : (x : Wish G) → Real G x.Ans
  | .old κ x => do
    let l ← (peers i x).mapM fun j => (j, ·) <$> keyOf W i spare j (κ j)
    (x.real i (fun j => (l.lookup j).getD 0) hedge).via fun z => .ask (.inl (.inl z)) .ret
  | .cts c => more (.cts c)
  | .send s t j => do kem (.encaps j (← more (.coins (← secretOf i hedge s) t i j)))
  | .flow j h rid out => do
    let rk ← point (.keyed (← keyOf W i spare j h) (.run rid (pairOf i j)))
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
  let out := κ.out i a.own + Pi.single .pad (padOver i t.parties a.own.streams .online); let m := { m with batch := some a }
  match t with
  | .keygen _ => onward t m ⟨i, a.transcript, out + Pi.single .wideMask w, [], none, none⟩ ((fun _ => none) <$> keygenFinish t i rid (code rid) (code rid))
  | .reshare S key ρ => onward t m ⟨i, a.transcript, fun x => if i ∉ S then (if x = .keyMask then out x else 0) else match x with
      | .key => share | .pad => out .pad - out .part | .checkCoin | .blind => out x | _ => 0, [], none, none⟩ ((fun _ => none) <$> resharing t i key ρ (code rid))
  | _ => pure ((.quiet, 0), m, none)
/-- A reply from round 2 on. -/
def replied (share : Vals) (rid : Dig) (w : Vals) (r : Broadcast G) (handed : Bool → Party G → Vals) (tags : Party G → Mac) : Code G (Moved G) :=
  match m.phases 0, m.batch with
  | some a, _ => do
    let some (.inr p) ← hear t true a r handed tags | pure ((.quiet, 0), m, none)
    onward t m { a with transcript := ⟨t, r :: a.transcript.past⟩, wait := none } p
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
def formOf (W : Gear G) : Form G Unit := ⟨.ret ((), fun _ => false), fun l _ => l.head?.elim 0 (G.threshold ·.committee), W.toWire⟩
def old (κ : Ring G) (p : Steps G α) : Acts G α := p.via fun x => wish (.old κ x)
variable (a : Seat G)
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
  let last := p.t matches .reshare .. ∧ i ∉ p.t.receivers ∧ p.depth = 5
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
      | .reply r handed tags sum list => if a.proc.live ∧ a.proc.waits then a.reply W i r handed tags sum list else pure none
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
    let some (w, b, y) ← a.take W i d.armed x | pure ({}, d)
    let n := b.proc.depth
    pure ({ word := w, mark := if n = 0 then none else some (b.proc.t, b.proc.rid, a.proc.age), stored := y.map (·.1) },
      { d with records := d.records ++ y.toList, procs := update d.procs p (some { b with proc.age := if n = 0 then 0 else a.proc.age + 1 }) })
def asCt (b : Bytes) : Ct := fun n => b.getD n 0
/-- The ciphertext and its secret. -/
def encaps (pk : Bytes) (m : Short) : Ct × Short := (asCt (W.K.enc pk m).1, (W.K.enc pk m).2)
/-- The secret that the holder of the seed x reads. -/
def decaps (x : Dig) (c : Ct) : Short := W.K.dec (W.K.gen x).2 (List.ofFn c)
def publicKeys (x : Party G → Dig) : Party G → Bytes := fun j => (W.K.gen (x j)).1
/-- The seed of the machine's key, the public keys of all machines, and the ciphertexts that it made with their secrets, oldest first. -/
structure Purse (G : Setup) where (seed : Dig) (pk : Party G → Bytes) (made : List ((Party G × Ct) × Short) := [])
/-- Machine i runs the KEM. It decapsulates a ciphertext to itself, and has kept the secret of one that it made. -/
def Purse.use : (x : Oracle G ⊕ Kem G) → Purse G → Prog (Oracle G) (Oracle.Ans G) (Two (Oracle.Ans G) Kem.Ans x × Purse G)
  | .inl z, b => .ask z fun y => .ret (y, b)
  | .inr (.encaps j m), b => let y := encaps W (b.pk j) m; pure (y.1, { b with made := b.made ++ [((j, y.1), y.2)] })
  | .inr (.secret j c), b => pure (if j = i then decaps W b.seed c else (b.made.lookup (j, c)).getD 0, b)
/-- The spare keys, the hedge and the purse. -/
abbrev Store (G : Setup) := ((Party G → Dig) × Dig) × Purse G
/-- One step of machine i. -/
def running (s : Store G × Desk G) (x : Command (types G Unit) ⊕ Order G) : Prog (Oracle G) (Oracle.Ans G) (Said G × Store G × Desk G) :=
  (fun y => (y.1.1, (s.1.1, y.2), y.1.2)) <$> ((s.2.step W i x).via (Wish.real W i s.1.1.1 s.1.1.2)).serve (Purse.use W i) s.1.2
/-- The scheme. The one ideal resource is a directory of public keys. -/
@[reducible] def layered : Scheme (types G Unit) (Oracle G) (Oracle.Ans G) where
  In := Order G
  Out := Said G
  State := Store G × Desk G
  Shared := Party G → Bytes
  Ask := Party G
  Ans _ := Bytes
  setup := do
    let K ← sample (unif (Party G × Party G → Dig)); let hedge ← sample (unif (Party G → Dig)); let x ← sample (unif (Party G → Dig))
    pure (([], ()), fun i => (((fun j => K (pairOf i j), hedge i), { seed := x i, pk := publicKeys W x }), {}), publicKeys W x)
  card _ i := i
  coins := .pure ()
  step i _ x _ s := onOracles ((fun y => ((y.1, []), y.2)) <$> running W i s x)
  ideal _ _ j z := pure (z j, z)
  verify _ k msg σ := (do KeyOnly.accepts hash 55 ⟨k.1, ← call (Ora.a k.1), k.2⟩ msg σ : X _).via fun z => .ask (.inl (.inl z)) .ret

/-! ## The budget and the goal -/
variable {W} (w : Log (layered W))
def ages (j : Party G) (rid : Dig) : List ℕ := w.events.filterMap fun
  | .step i _ _ ⟨_, _, some (_, x, n), _⟩ _ => if i = j ∧ x = rid then some n else none
  | _ => none
/-- Party j has not fallen, and its steps under rid lie on one line. -/
def Good (j : Party G) (rid : Dig) : Prop := ¬ w.Corrupt j ∧ (ages w j rid).Nodup
/-- A party stepped under rid, on the task t, while it stood. -/
def Ran (t : Task G) (rid : Dig) : Prop := ∃ i run x y n notes, .step i run x y notes ∈ w.events ∧ y.mark = some (t, rid, n)
/-- At most f members of each committee have fallen, and each session has a good party: a signer of a batch, or any party of a key run. -/
def Budget : Prop := G.Bears {j | w.Corrupt j} ∧ ∀ t rid, Ran w t rid → ∃ g ∈ (if t matches .batch .. then t.signers else everyone t), Good w g rid
/-- The caps count identifiers, so they bind copies too. -/
def Capped : Prop := {rid | ∃ ρ, Ran w (.keygen ρ) rid}.ncard ≤ G.maxKeys ∧ {rid | ∃ S key ρ, Ran w (.reshare S key ρ) rid}.ncard ≤ G.maxReshares
/-- A party stored a share with this public part while it stood. -/
def Stored (key : KeyInfo) : Prop := ∃ i run x y notes, .step i run x y notes ∈ w.events ∧ y.stored = some key
/-- All parties of some signing set that have not fallen approved the message, for a stored sharing of the same key generation in any committee. -/
def Excused (key : KeyInfo) (msg : Bytes) : Prop := ∃ key' S ts, Stored w key' ∧ key'.keyNo = key.keyNo ∧ S ⊆ G.members key'.committee ∧
  G.threshold key'.committee ≤ #S ∧ ∀ j ∈ S, ¬ w.Corrupt j → w.Approved j ⟨holding G Unit (formOf W).level [key'] key', S, msg, .attempts ts⟩
/-- Any machine may fall at any time. -/
def model (W : Gear G) : Model (layered W) := .adaptive fun c => c.T - 1
/-- The adversary names a stored sharing, a message and a signature. -/
abbrev Claim := KeyInfo × Bytes × Sig
def forged (f : Claim) (g : Config (layered W)) : Prog (Oracle G) (Oracle.Ans G) Prop := do
  pure ((← (layered W).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2) ∧ Stored g.log f.1 ∧ ¬ Excused g.log f.1 f.2.1 ∧ Budget g.log ∧ Capped g.log)
/-- A stored sharing with a secret key, or a party and a sharing with the party's share modulo P or modulo q. -/
inductive Guess (G : Setup)
  | key (k : KeyInfo) (s : Pair) | modP (i : Party G) (k : KeyInfo) (x : Both Fp) | modQ (i : Party G) (k : KeyInfo) (y : Vec 5 Fq)
/-- Party i has not fallen and has stored a share with the public part k, whose value meets P. -/
def Keeps (g : Config (layered W)) (i : Party G) (k : KeyInfo) (P : Vals → Prop) : Prop :=
  ¬ g.log.Corrupt i ∧ ∃ y ∈ (g.state i).2.records, y.1 = k ∧ P y.2.1
/-- The named secret is right. -/
def found : Goal (layered W) (Guess G)
  | .key k s, g => .ask (.inl (.inl (Ora.a k.rho))) fun A => .ret (Stored g.log k ∧ Finds A k.t s)
  | .modP i k x, g => pure (Keeps g i k fun v => x = both fun c => (v c).1)
  | .modQ i k y, g => pure (Keeps g i k fun v => ∀ c, y c = (v c).2)
/-- A right secret within the budget and the caps. -/
def exposed : Goal (layered W) (Guess G) := fun a g => do pure ((← found a g) ∧ Budget g.log ∧ Capped g.log)
/-- The chance of reaching a goal, where all machines start honest. -/
def chance (W : Gear G) (win : Goal (layered W) α) (A : Threshold.Adversary (layered W) α) : ℝ := (model W).adv (.random (Oracle.law G)) ∅ win A
end MoulinMajority.Adaptive.Sealed.Keys
