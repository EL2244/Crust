import MoulinHelped.Sealed.OnBytes.Process
/-! # Helped Moulin under the sealed layer, on bytes: key generation and resharing on keys that corrupt members choose

The machines of `OnBytes/Keys/Process`, with resharing as in `Sealed/Keys/Layer`, and with points of the oracle that read the numbers of parties, since two committees share indices. Each start brings the bytes of its
committees. The task must hold their hashes, of which the points here give all but two bytes. The name of a pair key holds the hash of the committee in key generation and of the task in a resharing, less two bytes.
A party encapsulates to a corrupt party under the key that the bytes list, and keeps the secret with the name. To an honest party it encapsulates under that party's own key. The coins read the task and the listed key.
These steps branch on the set of corrupt parties, which no real party knows. The branch is a device of the proof: on bytes both sides send the ciphertext under the listed key and form the key from the same two secrets.
The list of hashes in a reply of a resharing holds all places. An old party sends its term in round 4, and view tags with empty messages in rounds 5 and 6. A new party starts on a named public part, and a run wins only if
an honest party had stored it under that name. The last reply of a key run gets one byte if it passes its tests. A bid of its own signs a key file in four rounds. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves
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
/-- The run that made a pair key: the hash of its committee or, in a resharing, of its task, less two bytes; the secret that went to the partner if that is corrupt; and the old and the new
committee, which are one in key generation. -/
structure Made where (cx : Bytes) (own : Short) (old new : ℕ)
/-- The name of a pair key: its run, and the ciphertexts of the lower and of the higher party. -/
abbrev Handle (_ : Setup) := Made × Ct × Ct
def Handle.bare (h : Handle G) : Handle G := ({ h.1 with own := 0 }, h.2)
/-- Coins in the first 32 bytes, and back. -/
def pad (m : Short) : Ct := fun n => if h : n.1 < 32 then m ⟨n, h⟩ else 0
def head (u : Ct) : Short := fun n => u (n.castLE (by decide))
/-- A hash less its first two bytes. -/
abbrev Rear := Fin 62 → Fin 256
/-- The names of a party's keys, and the new parties of the session. With no name the spare key serves. -/
structure Ring (G : Setup) where (of : Party G → Option (Handle G)) (new : Finset (Party G))
instance : CoeFun (Ring G) fun _ => Party G → Option (Handle G) := ⟨Ring.of⟩
/-- The task of a key run, with no key in it, its parts, and the key that the committee lists for a receiver. -/
structure Deal (G : Setup) where (t : Task G) (parts : List Bytes) (key : Bytes)
instance : Coe (Deal G) (Task G) := ⟨Deal.t⟩

/-! ## Points that read numbers -/
/-- A number, or a party where no session has one. -/
abbrev Tab' (G : Setup) := ℕ ⊕ Party G
abbrev Labels (G : Setup) := Tab' G × Tab' G
/-- The number of j, where R holds the new parties. -/
def number (R : Finset (Party G)) (j : Party G) : ℕ := G.point j + if j ∈ R then 128 else 0
/-- Some session has this pair under this name: two parties of one committee, a party with itself, or an old and a new party of the run that made the key. -/
def Proper (h : Option (Handle G)) (R : Finset (Party G)) (a b : Party G) : Prop :=
  G.committee a = G.committee b ∧ (a ∈ R ↔ b ∈ R) ∧ (G.point a ≠ G.point b ∨ a = b) ∨ G.committee a ≠ G.committee b ∧ (a ∈ R ↔ b ∉ R) ∧ number R a ≠ number R b ∧
    ∃ x ∈ h, (a ∈ R ↔ G.committee a = x.1.new) ∧ (b ∈ R ↔ G.committee b = x.1.new)
/-- The numbers of a pair in two bytes each. -/
def nums (h : Option (Handle G)) (R : Finset (Party G)) (a b : Party G) : Labels G :=
  if Proper h R a b then (.inl (number R a), .inl (number R b)) else (.inr a, .inr b)
/-- The same in one byte each, or, in a resharing, in two bytes, for which 2^16 is added. -/
def marks (h : Option (Handle G)) (R : Finset (Party G)) (a b : Party G) : Labels G := let w := if R = ∅ then 0 else 2 ^ 16
  if Proper h R a b then (.inl (number R a + w), .inl (number R b + w)) else (.inr a, .inr b)
/-- The same by rising place. -/
def rising (h : Option (Handle G)) (R : Finset (Party G)) (p : Party G × Party G) : Labels G :=
  if Proper h R p.1 p.2 ∧ number R p.2 < number R p.1 then marks h R p.2 p.1 else marks h R p.1 p.2
/-- The uses of a pair key. -/
inductive Keying (G : Setup)
  | run (rid : Dig) (n : Labels G) | echo (n : Labels G) (th : Dig) (e : Tagged) | mark (l : Label) (n : Labels G) (v : Dig)
  | pad (v : Dig) (n : Labels G)
abbrev Keying.Ans : Keying G → Type | run .. => Dig | echo .. => Mac | mark .. => Mark | pad .. => Lane
/-- The points of OnBytes/Process, with numbers. Nonces and secrets read the key of a machine. -/
inductive Spot (G : Setup)
  | hash (x : Raw) | keyed (key : Dig) (u : Keying G) | draw (hedge : Dig) (s : Source) | nonce (draw : Dig) (i : Party G) (period : ℕ)
  | secret (draw : Dig) (i : Party G) (period : ℕ) | seeds (secret th : Dig) (n : ℕ) | streams (runKey : Dig) (n : Labels G)
  | bindKey (runKey rid : Dig) (n : Labels G) | bindSeed (seed nonce : Dig) (n : ℕ) (c : Fin 64) | dither (seed rid salt : Dig) (n : ℕ) (c : Fin 64)
  | markHash (v : Dig) (a b : ℕ) (tag : Mark) | cover (l : Label) (sum : Mark) (v : Dig) (n : ℕ) | audit (rid : Dig) (word : Bytes)
abbrev Spot.Ans : Spot G → Type
  | keyed _ u => u.Ans | seeds .. => Fin 64 → Dig | streams .. => PairStreams | bindKey .. | bindSeed .. => Bind | dither .. => Eight
  | cover .. | audit .. => Stream | _ => Dig
def Spot.law : (x : Spot G) → PMF x.Ans
  | keyed _ (.run ..) => unif _ | keyed _ (.echo ..) => unif _ | keyed _ (.mark ..) => unif _ | keyed _ (.pad ..) => unif _ | dither .. => unif _
  | hash _ => unif _ | draw .. => unif _ | nonce .. => unif _ | secret .. => unif _ | seeds .. => unif _ | streams .. => unif _
  | bindKey .. => unif _ | bindSeed .. => unif _ | markHash .. => unif _ | cover .. => unif _ | audit .. => unif _
/-- A use of the key with the name h, in a session with the new parties R. -/
@[reducible] def keying (h : Option (Handle G)) (R : Finset (Party G)) : Keyed G → Keying G
  | .run rid p => .run rid (rising h R p) | .echo a b th e => .echo (marks h R a b) th e | .mark l a b v => .mark l (nums h R a b) v
  | .pad v p => .pad v (marks h R p.1 p.2)
/-- The other party of a use by i. -/
def peer (i : Party G) : Keyed G → Party G | .run _ (a, b) | .echo a b .. | .mark _ a b _ | .pad _ (a, b) => if a = i then b else a
/-- The point that party i reads under the names κ. Streams and bindings outside key runs are those of batches. -/
@[reducible] def spot (i : Party G) (κ : Ring G) : Point G → Spot G
  | .hash x => .hash x | .keyed k u => .keyed k (keying (κ (peer i u)) κ.new u) | .draw hedge s => .draw hedge s | .nonce d j p => .nonce d j p
  | .secret d j p => .secret d j p | .seeds sv th j => .seeds sv th (G.point j) | .streams rk a b => .streams rk (nums none ∅ a b)
  | .bindKey rk rid p => .bindKey rk rid (nums none ∅ p.1 p.2) | .bindSeed y u j c => .bindSeed y u (G.point j) c
  | .dither y rid salt j c => .dither y rid salt (G.point j) c | .markHash v a b y => .markHash v (number κ.new a) (number κ.new b) y
  | .cover l y v j => .cover l y v (number κ.new j) | .audit rid word => .audit rid word
def unspot (i : Party G) (κ : Ring G) : (x : Point G) → (spot i κ x).Ans → x.Ans
  | .keyed _ (.run ..), y | .hash _, y | .draw .., y | .nonce .., y | .secret .., y | .markHash .., y => y
  | .keyed _ (.echo ..), y => y | .keyed _ (.mark ..), y => y | .keyed _ (.pad ..), y => y | .seeds .., y => y | .streams .., y => y | .bindKey .., y | .bindSeed .., y => y
  | .dither .., y => y | .cover .., y | .audit .., y => y
/-- The further points: a half of a pair key, coins, the key of the wide integers and their streams, and the hashes of the task of a
resharing and of the bytes y of committee ρ, less two bytes. -/
inductive More (G : Setup)
  | half (k : Short) (a b : Party G) (h : Handle G) | coins (sv : Dig) (t : Deal G) (i j : Party G) | source (seed : Dig) | wide (key : Dig)
  | context (parts : List Bytes) (old new : ℕ) | cohort (y : Bytes) (ρ : ℕ)
abbrev More.Ans : More G → Type | coins .. => Short | wide _ => Fin 4 → Stream | context .. | cohort .. => Rear | _ => Dig
def More.law : (x : More G) → PMF x.Ans
  | half .. => unif _ | coins .. => unif _ | source _ => unif _ | wide _ => unif _ | context .. => unif _ | cohort .. => unif _
abbrev Oracle (G : Setup) := (Ora ⊕ Spot G) ⊕ More G
abbrev Oracle.Ans (G : Setup) : Oracle G → Type := Two (Two Ora.Ans Spot.Ans) More.Ans
def Oracle.law (G : Setup) : (z : Oracle G) → PMF (Oracle.Ans G z) := laws (laws Ora.law Spot.law) More.law

/-! ## What a process asks -/
/-- The handed ciphertexts by sender, the party and the task on which they were read, and their bytes. -/
structure Handed (G : Setup) where (of : Party G → Ct) (i : Party G) (t : Task G) (bytes : Bytes)
instance : CoeFun (Handed G) fun _ => Party G → Ct := ⟨Handed.of⟩
/-- A call of OnBytes/Process under the keys κ; the hash of ciphertexts; a ciphertext to j, or the coins for it if j is corrupt; a stream of a key run with the new parties R; wide integers; the hash of a
task or of a committee. -/
inductive Wish (G : Setup)
  | old (κ : Ring G) (x : Want G) | cts (c : Handed G) | send (s : Source) (t : Deal G) (j : Party G)
  | flow (j : Party G) (h : Option (Handle G)) (rid : Dig) (out : Bool) (R : Finset (Party G)) | wide (s : Source) (th : Dig)
  | context (parts : List Bytes) (old new : ℕ) | cohort (y : Bytes) (ρ : ℕ)
abbrev Wish.Ans : Wish G → Type | old _ x => x.Ans | cts _ => Dig | send .. => Ct | flow .. => PairStreams | wide .. => Vals | context .. | cohort .. => Rear
abbrev Acts (G : Setup) := Prog (Wish G) Wish.Ans
def wish (x : Wish G) : Acts G x.Ans := .ask x .ret
abbrev Real (G : Setup) := Prog (Oracle G ⊕ Kem G) (Two (Oracle.Ans G) Kem.Ans)
def point (x : Spot G) : Real G x.Ans := .ask (.inl (.inl (.inr x))) .ret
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
/-- The key of party i toward j. Toward a corrupt party the name holds the secret that i made. -/
def keyOf (j : Party G) : Option (Handle G) → Real G Dig
  | none => pure (spare j)
  | some h => if j ∈ G.corrupt then do
      let a ← more (.half h.1.2 i j h.bare); let b ← more (.half (← kem (.secret i (h.from j i))) j i h.bare)
      pure fun k => a k ^^^ b k
    else do
      let a ← more (.half (← kem (.secret j (h.from i j))) i j h); let b ← more (.half (← kem (.secret i (h.from j i))) j i h)
      pure fun k => a k ^^^ b k
def secretOf (s : Source) : Real G Dig := do point (.secret (← point (.draw hedge s)) i (s.1 % 2 ^ 64))
def Wish.real : (x : Wish G) → Real G x.Ans
  | .old κ x => do
    let l ← (peers i x).mapM fun j => (j, ·) <$> keyOf i spare j (κ j)
    (x.real i (fun j => (l.lookup j).getD 0) hedge).via fun
      | .inl z => .ask (.inl (.inl (.inl z))) .ret | .inr y => unspot i κ y <$> point (spot i κ y)
  | .cts c => point (.hash (.part c.bytes))
  | .send s t j => do
    let m ← more (.coins (← secretOf i hedge s) t i j)
    if j ∈ G.corrupt then pure (pad m) else kem (.encaps j m)
  | .flow j h rid out R => do
    let k ← keyOf i spare j h; let x := if out then (i, j) else (j, i)
    let rk ← point (.keyed k (.run rid (rising h R (pairOf i j))))
    pure (update (← point (.streams rk (nums h R x.1 x.2))) .online (← point (.keyed k (.pad rid (marks h R x.1 x.2)))))
  | .wide s th => do wideOf <$> more (.wide (← more (.source ((← point (.seeds (← secretOf i hedge s) th (G.point i))) 0))))
  | .context parts ρ ρ' => more (.context parts ρ ρ')
  | .cohort y ρ => more (.cohort y ρ)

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
/-- The state of OnBytes/Process, the names of the keys, the share that the start read, the answers to its calls of send (a ciphertext, or the coins for it
toward a corrupt party), and the bytes of its committees. -/
structure Seat (G : Setup) where (proc : Proc G) (ring : Ring G) (share : Vals) (sent : Party G → Ct := 0) (about : Bytes × Bytes := ([], []))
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
/-- The parties s by place: old parties first. -/
def placed (s : Finset (Party G)) : List (Party G) := (s \ t.receivers).sort (· ≤ ·) ++ (s ∩ t.receivers).sort (· ≤ ·)
/-- The task with no key in it but the committee. -/
def bare : Task G := match t with
  | .batch S key K => .batch S ⟨0, 0, key.committee, 0, 0⟩ K | .reshare S key ρ => .reshare S ⟨0, 0, key.committee, 0, 0⟩ ρ | t => t
/-- The committee that a run ends in. -/
def target : ℕ := match t with | .reshare _ _ ρ => ρ | t => t.committee
/-- The bytes that list j, among those of the old and of the new committee. -/
def listing (about : Bytes × Bytes) (j : Party G) : Bytes := if j ∈ t.receivers then about.2 else about.1
/-- The formats of OnBytes/Process; the task with no key that parts name between two committees, with the name of its sharing; and the
ciphertexts that a private part hands to a party. -/
structure Wire (G : Setup) extends OnBytes.Wire G where
  (shape : List Bytes → ℕ → ℕ → Option (Task G × Bytes)) (cts : Task G → Party G → Bytes → Option (Party G → Ct))
  (keyIn : Bytes → Party G → Bytes) (wrap : Bytes → Short → Ct × Short)
/-- The ciphertext to j and the secret that the name keeps, from the answer c to a call of send, where y holds the bytes of the committee. -/
def Wire.sealed (W : Wire G) (y : Bytes) (j : Party G) (c : Ct) : Ct × Short := if j ∈ G.corrupt then W.wrap (W.keyIn y j) (head c) else (c, 0)
/-- The threshold of a request is that of the committee. Batches need no set-up. -/
def formOf (W : Wire G) : Form G Unit := ⟨.ret ((), fun _ => false), fun l _ => l.head?.elim 0 (G.threshold ·.committee), W.toWire⟩
def old (κ : Ring G) (p : Steps G α) : Acts G α := p.via fun x => wish (.old κ x)
variable (W : Wire G) (a : Seat G)
/-- The inner steps read the streams of the run, and test tags on the hash u as the run names them. -/
def Seat.needs (u : Dig) : (x : Need G) → Acts G x.Ans
  | .stream _ j out => wish (.flow j (a.ring j) a.proc.rid out a.ring.new)
  | x => old a.ring (OnBytes.needs i (formOf W) a.proc.rid u (faceOf a.proc.memory 0) x)
/-- The tags on the message b of the run f and the hash v. -/
def Seat.tags (f : Face G) (v : Dig) (b : Message G) : Acts G (Party G → Mac) :=
  if i ∈ f.echo then each G.n fun j => old a.ring (want (.tag j v (W.said f i (b.entry j)))) else pure 0
/-- The result of a step: the word, the process, and a share to store. -/
abbrev Result (G : Setup) := Option (Word G × Seat G × Option (Record G))
def Seat.drop : Acts G (Result G) := pure (some (.nothing, { a with proc.live := false }, none))
/-- The hash of the task of a resharing, or of the committee, less two bytes. -/
def contextOf (parts : List Bytes) : Acts G Bytes :=
  if t matches .reshare .. then List.ofFn <$> wish (.context parts t.committee (target t)) else pure ((parts.getD 3 []).drop 2)
/-- The reply to round 1 of a key run, with the ciphertexts for this party. -/
def Seat.greet (nonces : Party G → Dig) (cts : Party G → Ct) (list : Listing G) (own : Bytes) : Acts G (Result G) := do
  let t := a.proc.t
  if list i ≠ (← wish (.cts ⟨only (mates i t) cts, i, t, own⟩)) ∨ nonces i ≠ a.proc.nonce then a.drop else
  let rid ← old a.ring (want (.hash (.rid t ⟨only (everyone t) nonces, a.proc.parts, (placed t (everyone t)).map nonces⟩)))
  let th ← old a.ring (want (.hash (.view rid {} { list with of := only (everyone t) list })))
  let cx ← contextOf t a.proc.parts
  let x : Made := ⟨cx, 0, t.committee, target t⟩
  let a : Seat G := { a with
    proc := { a.proc with rid := rid, first := th, th := th }
    ring.of := fun j => let z := W.sealed (listing t a.about j) j (a.sent j); let n : Made := { x with own := z.2 }
      if j ∈ mates i t then some (if i < j then (n, z.1, cts j) else (n, cts j, z.1)) else a.ring j }
  let y ← (dealt i t).via (a.needs i W th)
  pure (some (match y.1.1 with | .sent b => .deal b [] [] | _ => .nothing, { a with proc.memory := y.2 }, none))
/-- The answer of a key run that ends: one byte if the last echo has passed its tests. -/
def confirmed (m : Memory G) : Word G := if (m.phases 0).any (·.result.isSome) then .octets [1] else .nothing
def Seat.ends (m : Memory G) : Acts G (Result G) := pure (some (confirmed m, { a with proc.live := false }, none))
/-- A later reply of a key run. The party tests its hash, then the sum, then the inner reply, and says nothing if one fails. -/
def Seat.reply (r : Broadcast G) (handed : Bool → Party G → Vals) (tags : Party G → Mac) (sum : Option Mark) (list : Listing G) (own : Bytes) :
    Acts G (Result G) := do
  let p := a.proc; let s := tagging p.t p.depth
  if list i ≠ (← old a.ring (want (.hash (.part handed tags ⟨sum, some p.th, i, own⟩)))) then a.drop else
  if ¬ (← if p.depth = 1 then pure sum.isNone else sum.elim (pure false) fun y => old a.ring (want (.due p.th s y))) then a.drop else
  let th ← old a.ring (want (.hash (.view p.th r { list with of := only s list })))
  let w ← if p.t matches .keygen _ ∧ commits p.memory then wish (.wide p.source th) else pure 0
  let y ← (replied i p.t p.memory a.share p.rid w r handed tags).via (a.needs i W p.th)
  let p := { p with th := th, past := r :: p.past, memory := y.2.1 }
  let .sent b := y.1.1 | a.ends y.2.1
  let last := Departs i p.t ∧ p.depth = 5
  let z ← old a.ring (want (.close .view th (tagging p.t p.depth) last (p.bytes i (formOf W) b 0 (← a.tags i W (faceOf p.memory 0) th b))))
  pure (some (.sealed z, { a with proc := { p with live := ¬ last } },
    y.2.2.map fun x => (x.1, x.2, ⟨fun j => if j ∈ G.members x.1.committee then a.ring j else none, ∅⟩)))
/-- The key of a task. -/
def keyIn : Task G → Option KeyInfo | .batch _ key _ | .reshare _ key _ => some key | .keygen _ => none
/-- An input of OnBytes/Process, or the reply to round 1 of a key run with the bytes of its private part. -/
inductive Given (G : Setup) | layer (x : Input G Unit) | greet (nonces : Party G → Dig) (cts : Party G → Ct) (list : Listing G) (own : Bytes)
def Seat.take (armed : List (Request (types G Unit))) : Given G → Acts G (Result G)
  | .layer x => if a.proc.t matches .batch .. then
      Option.map (fun y => (y.1, { a with proc := y.2 }, none)) <$>
        old a.ring (a.proc.take i (formOf W) ((keyIn a.proc.t).toList.map (i, ·, a.share)) armed x)
    else match x with
      | .reply r handed tags sum list own => if a.proc.live ∧ a.proc.waits then a.reply i W r handed tags sum list own else pure none
      | .drop => if a.proc.live ∧ (a.proc.depth = 0 ∨ a.proc.waits) then a.drop else pure none
      | _ => pure none
  | .greet nonces cts list own => if a.proc.live ∧ a.proc.depth = 0 ∧ ¬ a.proc.t matches .batch .. ∧ W.cts (bare a.proc.t) i own = some cts ∧
      list.row.getD ((placed a.proc.t (everyone a.proc.t)).idxOf i) 0 = list i then a.greet i W nonces cts list own else pure none
/-- A request with three parts, the attempts, the message and a report, stands for the call that signs a key file in four rounds. The report holds the hash of the committee, the name, the key and the version
of the task, and any old name. Each approved message opens a phase here, and Game adds the test of 255 and of the hash. -/
def filed (p : Proc G) : Feed → Input G Unit → Input G Unit
  | .sign k y, x => match decodeParts y, p.t.afterCommit with
    | some [numbers, msg, report], .batch _ key _ =>
      if ∃ old, report = encode [p.parts.getD 3 [], p.parts.getD 5 [], List.ofFn key.rho, pack [(true, 1536)] (ofQ (nth key.t)), p.parts.getD 0 [], old] then
        .fast k ⟨holding G Unit (formOf W).level (keyIn p.t).toList key, p.t.signers, msg, .attempts (numbers.map (·.val))⟩ else x
    | _, _ => x
  | _, x => x
/-- A batch reads as in OnBytes/Process, but for key files. A key run takes replies alone: the inner reply, from round 3 on the sum of tags, and a hash for each party. An old party that has sent its term
makes the outer tests alone, so an inner reply of another form does not end its run. -/
def Seat.reads (y : Feed) : Acts G (Given G) := let p := a.proc
  if p.t matches .batch .. then (.layer <| filed W p y ·) <$> old a.ring (p.reads i (formOf W) ((keyIn p.t).toList.map (i, ·, a.share)) y) else pure <| match y with
  | .reply y => let s := placed p.t (everyone p.t); let m := if p.depth ≤ 1 then 0 else 48
    if y.length < 64 * s.length + m then .layer .drop else
      let n := y.length - 64 * s.length - m; let row := (List.range s.length).map (block 64 (y.drop (n + m)))
      let c := unframe (y.take n); let sum := (y.drop n).take m
      let list : Listing G := ⟨fun j => row.getD (s.idxOf j) 0, c.1, row⟩
      if p.depth = 0 then match W.nonces p.t c.1, W.cts (bare p.t) i c.2 with | some u, some x => .greet u x list c.2 | _, _ => .layer .drop else
      if Departs i p.t ∧ 3 ≤ p.depth then .layer (.reply ((W.common p.t p.depth p.rid 0 c.1).getD {}) 0 0 (some (block 48 sum 0)) list (c.2 ++ sum)) else
      match W.common p.t p.depth p.rid 0 c.1, W.own p.t p.depth i (lastEntry i p.memory) c.2 with
        | some r, some x => .layer (.reply r x.1 x.2 (if m = 0 then none else some (block 48 sum 0)) list (c.2 ++ sum))
        | _, _ => .layer .drop
  | _ => .layer .pass

/-! ## The scheme -/
/-- Start process p on a task with its parts, a draw and the bytes of its committees, copy a process, or feed it. give is a step of the proof, and a run with it wins nothing. -/
inductive Order (G : Setup)
  | start (p : ℕ) (t : Task G) (s : Source) (parts : List Bytes) (about : Bytes × Bytes) | copy (p p' : ℕ) | give (p : ℕ) (x : Given G) | feed (p : ℕ) (y : Feed)
/-- The approved requests, each share that the machine ever stored under the name of its sharing, and its processes. -/
structure Desk (G : Setup) where
  (armed : List (Request (types G Unit)) := []) (named : List (Bytes × Record G) := [])
  (procs : ℕ → Option (Seat G) := fun _ => none)
def Desk.records (d : Desk G) : List (Record G) := d.named.map (·.2)
/-- The word, the ciphertexts of round 1, the session and number of the step as in OnBytes/Process, the public part and the name of a stored share, the name and the
public part on which a new party starts, and the bytes of the committee of a stored share. -/
structure Said (G : Setup) where
  (word : Word G := .nothing) (cts : List Ct := []) (mark : Option (Task G × Dig × ℕ) := none) (stored : Option KeyInfo := none) (name : Bytes := [])
  (trusts : Option (Bytes × KeyInfo) := none) (about : Bytes := [])
/-- The share and the keys that a start reads. The parts must name the task. A party of a batch, and an old party of a resharing, must hold the sharing that they name. -/
def Desk.holds (d : Desk G) (t : Task G) (parts : List Bytes) : Option (Vals × Ring G) := (W.shape parts t.committee (target t)).bind fun x =>
  if x.1 = bare t then match keyIn t with
    | some key => if i ∈ t.parties then (d.named.lookup x.2).bind fun y => if y.1 = key then some (y.2.1, ⟨y.2.2, t.receivers⟩) else none
      else some (0, ⟨fun _ => none, t.receivers⟩)
    | none => some (0, ⟨fun _ => none, ∅⟩)
  else none
/-- The parts hold the hash of the old committee. They have the kind 3 in a resharing alone, and then hold the hash of the new committee. -/
def admits (about : Bytes × Bytes) (parts : List Bytes) : Acts G Bool := do
  let u ← wish (.cohort about.1 t.committee); let v ← wish (.cohort about.2 (target t))
  pure ((parts.getD 3 []).drop 2 = List.ofFn u ∧ if t matches .reshare .. then parts.getD 1 [] = [3] ∧ (parts.getD 6 []).drop 2 = List.ofFn v else parts.getD 1 [] ≠ [3])
/-- Process p takes an input. A share is stored under the hash on which the party then stands. -/
def Desk.give (d : Desk G) (p : ℕ) (x : Given G) : Acts G (Said G × Desk G) := do
  let some a := d.procs p | pure ({}, d)
  let some (w, b, y) ← a.take i W d.armed x | pure ({}, d)
  let n := b.proc.depth
  pure ({ word := w, mark := if n = 0 then none else some (b.proc.t, b.proc.rid, a.proc.age), stored := y.map (·.1), name := y.elim [] fun _ => List.ofFn b.proc.th
          about := y.elim [] fun _ => listing b.proc.t b.about i },
    { d with named := d.named ++ (y.map (List.ofFn b.proc.th, ·)).toList
             procs := update d.procs p (some { b with proc.age := if n = 0 then 0 else a.proc.age + 1 }) })
/-- The public part of the run of process p that answers y. -/
def Desk.face (d : Desk G) (p : ℕ) (y : Feed) : Face G := (d.procs p).elim {} fun a => faceOf a.proc.memory y.slot
/-- View tags and their hashes go by place. Process p has formed the word. -/
def Desk.byPlace (d : Desk G) (p : ℕ) : Word G → Word G
  | .sealed z => (d.procs p).elim (.sealed z) fun a => if a.proc.t matches .reshare .. then
      let s := tagging a.proc.t a.proc.depth; let l := (placed a.proc.t s).filter (· ≠ i); let k := (others s i).idxOf
      .sealed (l.map fun j => z.1.getD (k j) 0, if z.2.1 = [] then [] else l.map fun j => z.2.1.getD (k j) 0, z.2.2) else .sealed z
  | w => w
/-- The step on the input x with the word w has failed in a phase. -/
def Seat.falls : Given G → Word G → Bool | .layer x, w => a.proc.falls i (formOf W) x w | _, _ => false
/-- Process p drops its run. -/
def Desk.erase (d : Desk G) (p : ℕ) : Desk G := { d with procs := update d.procs p ((d.procs p).map ({ · with proc.live := false })) }
def Desk.step (d : Desk G) : Command (types G Unit) ⊕ Order G → Acts G (Said G × Desk G)
  | .inl (.sign r) => pure ({}, { d with armed := r :: d.armed })
  | .inl _ => pure ({}, d)
  | .inr (.start p t s parts about) => match d.holds i W t parts with
    | some y => if d.procs p = none ∧ t.Ok ∧ i ∈ everyone t then do
        if ¬ (← admits t about parts) then pure ({}, d) else
        let u ← wish (.old y.2 (.nonce s)); let l := placed t (mates i t); let c ← l.mapM fun j => wish (.send s ⟨bare t, parts, W.keyIn (listing t about j) j⟩ j)
        pure ({ word := .nonce u, cts := (l.zip c).map fun x => (W.sealed (listing t about x.1) x.1 x.2).1
                trusts := if i ∈ t.parties then none else (W.shape parts t.committee (target t)).bind fun x => (keyIn t).map (x.2, ·) }, { d with
          procs := update d.procs p (some ⟨{ t := t, source := s, nonce := u, parts := parts }, y.2, y.1, fun j => ((l.zip c).lookup j).getD 0, about⟩) })
      else pure ({}, d)
    | none => pure ({}, d)
  | .inr (.copy p p') => pure ({}, if d.procs p' = none then { d with procs := update d.procs p' (d.procs p) } else d)
  | .inr (.give p x) => d.give i W p x
  | .inr (.feed p y) => do
    let x ← (d.procs p).elim (pure (.layer .pass)) fun a => a.reads i W y
    let z ← d.give i W p x
    pure ({ z.1 with word := printed i (formOf W) (z.2.face p y) (z.2.byPlace i p z.1.word) }, if (d.procs p).any (·.falls i W x z.1.word) then z.2.erase p else z.2)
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
  | .step i _ _ ⟨_, _, some (_, x, n), _, _, _, _⟩ _ => if i = j ∧ x = rid then some n else none
  | _ => none
/-- Party j is honest, and its steps under rid lie on one line. -/
def Good (j : Party G) (rid : Dig) : Prop := ¬ w.Corrupt j ∧ (ages w j rid).Nodup
/-- An honest party stepped under rid, on the task t. -/
def Ran (t : Task G) (rid : Dig) : Prop := ∃ i run x y n notes, .step i run x y notes ∈ w.events ∧ y.mark = some (t, rid, n)
/-- Each session has a good party: a signer of a batch, or any party of a key run. -/
def Budget : Prop := ∀ t rid, Ran w t rid → ∃ g ∈ (if t matches .batch .. then t.signers else everyone t), Good w g rid
/-- The caps count identifiers, so they bind copies too. -/
def Caps : Prop := {rid | ∃ ρ, Ran w (.keygen ρ) rid}.ncard ≤ G.maxKeys ∧ {rid | ∃ S key ρ, Ran w (.reshare S key ρ) rid}.ncard ≤ G.maxReshares
/-- Each input came as bytes. -/
def Fed : Prop := ∀ i run p x y notes, .step i run (.inr (.give p x)) y notes ∉ w.events
/-- Each new party started on a public part that an honest party had stored under that name. -/
def Trusted : Prop := ∀ l i run x y notes l', w.events = l ++ .step i run x y notes :: l' → ∀ z ∈ y.trusts,
  ∃ j run' x' y' notes', .step j run' x' y' notes' ∈ l' ∧ y'.stored = some z.2 ∧ y'.name = z.1
/-- The caps hold, in a run on bytes with trusted starts. -/
def Capped : Prop := Caps w ∧ Fed w ∧ Trusted w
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
end MoulinHelped.Sealed.OnBytes.ChosenMoves
