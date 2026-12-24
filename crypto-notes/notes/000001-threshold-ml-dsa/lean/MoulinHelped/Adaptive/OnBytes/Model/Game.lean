import MoulinHelped.Adaptive.OnBytes.Model.Wire
/-! # The game on bytes with falls

The game is the wire and the vault over the parties' steps, over the safe, over ML-KEM with the PRF under its secrets. The adversary gets the host keys,
controls the coordinator, lets hosts fall, writes all tasks, replies and requests as bytes, and calls H, ExpandA, the hash, G and the PRF.

What is ideal: these five functions are independent random oracles, which a reduction may program. ML-KEM is any scheme whose functions call none of
them. The randomness source gives uniform bytes, and the seed of a host's ML-KEM key is uniform.

What restricts the adversary. The shape of each committee (T, f, N and hosts) is fixed before the game. A fall that passes the bound f in any committee
is refused. Standing hosts serve other committees through one move alone. A host keeps one key. A receiver starts only on a key that some party stored
while it stood. A fall comes between two steps. The limits of the game with falls over ideal channels and of the static game on bytes hold here too.

Each flag below has one value in the game (seeded set, ideal unset). The other values are the steps of the reduction. The game's
answers do not depend on tried, shown, opened, items, the private tables of the ring and of the safe, or the sets that a disclosure or a fall states. -/
open Moulin
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common (Layer Game Nothing Gains Sends)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β H O Q : Type} {R : Q → Type}

/-! ## The steps -/
/-- The tests on a reply, where the wire has said which tags fail. -/
def _root_.MoulinHelped.Adaptive.Run.heard [Bad] (a : Run G H O Q R β) (r : Broadcast G) (p : Private G) : Option (Response G ⊕ PartySteps G O Q R β) :=
  a.take (univ.toList.flatMap fun j => [(j, a.transcript, fun _ => r.list j), (j, a.transcript, fun _ => p.received false j)]) (fun _ => False) r p
/-- A reply before the commit point, with dithers and wide masks taken from the call. -/
def replyEarly [Bad] (c : ℕ) (r : Broadcast G) (p : Private G) (d : ℕ → Pair) (v : Vals) (w : World G) (s : State G) : X (Response G × GameState G) := do
  let some a := w.runs[c]? | pure (.quiet, w, s)
  let some (.inr y) := a.heard r p |
    pure (((a.heard r p).bind (·.getLeft?)).getD .quiet, { w with runs := w.runs.set c { a with wait := none } }, s)
  let n := a.transcript.past.length
  let own := (⟨if n = 0 then p.named else a.own.1.named, a.transcript.task.receives n a.own.1.received p.received, ∅⟩, if n = 1 then d else a.own.2)
  (fun r => (r.1.1, r.1.2, r.2)) <$> (w.settle (mode { realHooks with wideMask := fun _ => pure v } fun _ _ _ => pure 0) c
    { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, wait := none, own := own } y).run s
/-- A reply after the commit point. -/
def replyLate [Bad] (c : ℕ) (r : Broadcast G) (p : Private G) (s : State G) : X (Response G × State G) := do
  let some a := s.runs[c]? | pure (.quiet, s)
  let some y := a.heard r p | pure (.quiet, s)
  let s := { s with runs := s.runs.set c { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } }
  y.elim (fun x => pure (x, s)) (State.settle realHooks c · s)
/-- What the steps hold of party j. -/
def held (z : Stand G) (j : Party G) : Held G := let y := z.history j
  { rows := y.rows, online := y.online, stored := y.stored, pads := y.pads, dither := fun e => (z.w.runs[e]?.filter (·.party = j)).elim 0 (·.own.2)
    wide := fun e => (z.s.runs[e]?.filter (·.party = j)).elim 0 (·.own.2 .wideMask) }
/-- On bytes the steps draw no pad, since the layer of secrets gives all of it. -/
def _root_.MoulinHelped.Adaptive.State.bare (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) : X (Vals × State G) :=
  pure (if f.holds (State.last s a) then s.formed a f ((f.body (additiveShares a.transcript.task a.party a.own.2)).sum + x) else (0, s))
/-- The hooks of the game with that rule for pads. -/
def bared [Bad] : Hooks G X := { realHooks with pad := State.bare }
/-- A step of four rounds on run c under the pad x: the opening of a session, or a reply. -/
def fastStep (c : ℕ) (y : List ℕ × Bytes ⊕ Broadcast G) (x : Vals) (z : Stand G) : X (Response G × Stand G) := letI := Bad.of z.fallen
  y.elim (fun y => (fun r => (r.1.1, { z with s := r.2, opened := z.opened ++ r.1.2 })) <$> State.openFour bared c y.1 y.2 x z.s)
    fun r => (fun r => (r.1, { z with s := r.2 })) <$> State.answer bared (.fastNext c r x) z.s
/-- The parties' steps, at the places that have fallen. -/
def StepCall.answer : (x : StepCall G) → Stand G → X (x.Reply × Stand G)
  | .move x, z => z.answer (.move x)
  | .reply c r p d v, z => letI := Bad.of z.fallen; (fun r => (r.1, { z with w := r.2.1, s := r.2.2 })) <$> replyEarly c r p d v z.w z.s
  | .next c r p, z => letI := Bad.of z.fallen; (fun r => (r.1, { z with s := r.2 })) <$> replyLate c r p z.s
  | .fall j, z => pure (if z.May j then (held z j, z.without j) else ({}, z))
  | .fastSign c ts msg x, z => fastStep c (.inl (ts, msg)) x z
  | .fastNext c r x, z => fastStep c (.inr r) x z
  | .sends c y, z => (fun r => (r.1 matches .sent _, z)) <$> fastStep c y 0 z
/-- The steps with the verdict last, above the safe. -/
def core (last : α → Stand G → X Bool) : Layer (Party G → Bytes) (Beneath G) α (Party G → Bytes) (SecretCall.Reply (G := G)) Bool where
  σ := Stand G
  Z := Ora
  V := Ora.Ans
  ν := Ora.law
  first pk := pure (pk, .init)
  host | .inl x, z => (x.answer z).via fun y => .ask (.inr y) .ret | .inr x, z => .ask (.inl x) fun y => .ret (y, z)
  last a z := (last a z).via fun y => .ask (.inr y) .ret

/-! ## ML-KEM, with the PRF under its secrets -/
variable (k : Kit G)
/-- The PRF at the label of pair keys under a key in the open, Encaps from host g to host h (on given coins, or on its own), the PRF under the secret
of encapsulation number n, the PRF under the secret that host h gets from a ciphertext, and the fall of a host. -/
inductive RingCall (G : Setup)
  | ask (key y : Bytes) | enc (g h : Party G) (coins : Option Coins) | mine (n : ℕ) (y : Bytes) | theirs (h : Party G) (ct y : Bytes) | fall (h : Party G)
/-- A stream, a ciphertext with its number, or the seed of a host's key with the coins of the encapsulations that it sent. -/
abbrev RingCall.Reply : RingCall G → Type | enc .. => Option (Bytes × ℕ) | fall _ => Dig × (ℕ → Bytes) | _ => Stream
/-- An encapsulation between two hosts that stand. -/
structure Capsule (G : Setup) where (sender host : Party G) (ct key coins : Bytes)
/-- The seeds of the host keys, the encapsulations, the hosts that have fallen, and the numbers of the encapsulations with a fallen end, in the order of
the falls. tried lists the ciphertexts on which Decaps ran, which only the reduction reads. -/
structure Ring (G : Setup) where
  (seeds : Party G → Dig) (made : List (Capsule G) := []) (down : List (Party G) := []) (shown : List ℕ := []) (tried : List (Party G × Bytes) := [])
/-- A point of the PRF under a key, or of a private table for an encapsulation. -/
abbrev PairPoint := (Bytes ⊕ ℕ) × Bytes
/-- The two ciphertexts at the end of the input of a pair key. -/
def tails (z : Bytes) : List Bytes := [z.rtake 1568, (z.rdrop 1571).rtake 1568]
namespace Ring
variable (ideal : Bool) (s : Ring G)
/-- Host g may encapsulate to the key of host h. -/
def May (g h : Party G) : Prop :=
  (g, h) ∈ k.pairs ∧ k.host h = h ∧ g ∉ s.down ∧ h ∉ s.down ∧ s.made.countP (fun c => c.sender = g ∧ c.host = h) < k.r
/-- The point that a call under a key in the open reads. With ideal set, the secret of an encapsulation with a fallen end leads to its table, on inputs
that hold its ciphertext. -/
def point (key y : Bytes) : PairPoint :=
  (((s.shown.find? fun n => ideal ∧ ∃ c ∈ s.made[n]?, c.key = key ∧ c.ct ∈ tails y).map .inr).getD (.inl key), y)
/-- The point that a call under the secret of encapsulation n reads. With ideal set it lies in the table of n while both ends stand. -/
def under (n : ℕ) (y : Bytes) : PairPoint := if ideal ∧ n ∉ s.shown then (.inr n, y) else s.point ideal (s.made[n]?.elim [] (·.key)) y
/-- Encaps to the public key pk: the ciphertext, the secret and the coins. -/
def encaps (pk : Bytes) (coins : Option Coins) : Prog Q R (Bytes × Bytes × Bytes) :=
  (fun m => let y := k.K.enc pk m; (y.1, List.ofFn y.2, List.ofFn m)) <$> coins.elim (sample (unif _)) pure
/-- Decaps at host h. -/
def decaps (h : Party G) (ct : Bytes) : Bytes := List.ofFn (k.K.dec (k.K.gen (s.seeds h)).2 ct)
/-- The answers, from the values of points, Encaps and Decaps. With ideal set, Decaps is not run on a ciphertext that Encaps made. -/
def step (cell : PairPoint → Prog Q R Stream) (enc : Party G → Party G → Option Coins → Prog Q R (Bytes × Bytes × Bytes))
    (dec : Party G → Bytes → Prog Q R Bytes) : (x : RingCall G) → Prog Q R (x.Reply × Ring G)
  | .ask key y => (·, s) <$> cell (s.point ideal key y)
  | .enc g h c => if s.May k g h then
      (fun y => (some (y.1, s.made.length), { s with made := s.made ++ [⟨g, h, y.1, y.2.1, y.2.2⟩] })) <$> enc g h c else pure (none, s)
  | .mine n y => (·, s) <$> cell (s.under ideal n y)
  | .theirs h ct y => match s.made.findIdx? fun c => ideal ∧ c.host = h ∧ c.ct = ct with
    | some n => (·, s) <$> cell (s.under ideal n y)
    | none => dec h ct >>= fun key => (·, { s with tried := s.tried ++ [(h, ct)] }) <$> cell (s.point ideal key y)
  | .fall h => pure ((s.seeds h, fun n => (s.made[n]?.filter (·.sender = h)).elim [] (·.coins)), { s with
      down := s.down ++ [h]
      shown := s.shown ++ (List.range s.made.length).filter fun n => n ∉ s.shown ∧ ∃ c ∈ s.made[n]?, c.sender = h ∨ c.host = h })
/-- The same on the hosts' own keys. -/
def answer (x : RingCall G) (s : Ring G) : Prog PairPoint (fun _ => Stream) (x.Reply × Ring G) :=
  s.step k ideal call (fun _ h => encaps k (k.K.gen (s.seeds h)).1) (fun h ct => pure (s.decaps k h ct)) x
/-- Draws the host keys and publishes their public parts. -/
def first : Prog Q R ((Party G → Bytes) × Ring G) := (fun x => (fun h => (k.K.gen (x h)).1, { seeds := x })) <$> sample (unif _)
end Ring
/-- ML-KEM at all hosts as a game. With ideal set a win counts only if no two encapsulations gave one ciphertext, and none gave a ciphertext
on which Decaps had run. -/
def ring (ideal : Bool) : Game (Party G → Bytes) (RingCall.Reply (G := G)) Bool :=
  .on (V := fun _ : PairPoint => Stream) (fun _ => unif _) (Ring.first k) (Ring.answer k ideal)
    fun b s => pure (b && (!ideal || decide ((s.made.map (·.ct)).Nodup ∧ ∀ c ∈ s.made, (c.host, c.ct) ∉ s.tried)))

/-! ## The safe -/
/-- A call of the randomness source: the host that made it, the hedge with the counter, its 64 bytes once they are drawn, and what was read from its
stream, as bytes or as the number of a secret. The game itself keeps no items. -/
structure Source (G : Setup) where (owner : Option (Party G)) (hedge : Bytes × ℕ) (coin : Option Bytes := none) (items : List (ℕ ⊕ Bytes) := [])
/-- The input of G for a call of the source, after the 64 bytes. -/
def Source.rest (x : Source G) : List Bytes := [x.hedge.1, le 8 x.hedge.2]
/-- The input of G for a call of the source. -/
def Source.input (x : Source G) (coin : Bytes) : List Bytes := coin :: x.rest
/-- The stream u with the bytes b at its start. -/
def headed (u : Stream) (b : Bytes) : Stream := fun p => b.getD p (u p)
/-- The entries of l whose owner in o is h. -/
def ownedBy (l : List β) (o : List (Option (Party G))) (h : Party G) : List β := (l.zip o).filterMap fun x => if x.2 = some h then some x.1 else none
/-- The bytes of the calls of the source that host h made. -/
def coinsOf (l : List (Source G)) (h : Party G) : List (Bytes × Bytes × ℕ) := (l.filter (·.owner = some h)).map fun x => (x.coin.getD [], x.hedge)
/-- The secrets of the protocol: the source, KEM secrets (the number of an encapsulation, or bytes), pair keys, run keys and seeds, with their owners.
opened stays empty in the game. -/
structure Safe (G : Setup) where
  (hedge : Bytes × ℕ := ([], 0)) (owner : Option (Party G) := none) (u : Stream := 0) (pos : ℕ := 2 ^ 25) (sources : List (Source G) := [])
  (kems : List (ℕ ⊕ Bytes) := []) (pairs names : List Bytes := []) (pairsOf namesOf : List (Option (Party G)) := [])
  (opened : List (Bytes × ℕ × Bytes × Bytes) := [])
/-- The code of the safe, which calls ML-KEM, the three functions and, in the reduction, a private table for each call of the source. -/
abbrev Sf (G : Setup) := Prog (RingCall G ⊕ Fun ⊕ ℕ × Bytes) (Two RingCall.Reply (Two Fun.Ans fun _ => Stream))
namespace Safe
variable (seeded : Bool) (s : Safe G)
/-- A call of ML-KEM. -/
def ringed (x : RingCall G) : Sf G x.Reply := .ask (.inl x) .ret
/-- A call of the hash, G or the PRF. -/
def pub (f : Fun) : Sf G f.Ans := .ask (.inr (.inl f)) .ret
/-- G under the label w, on the encoded parts. -/
def gAt (w : String) (parts : List Bytes) : Sf G Stream := pub (.g (label w) (encode parts))
/-- The PRF under a key and the label w, on the encoded parts. -/
def prfAt (key : Bytes) (w : String) (parts : List Bytes) : Sf G Stream := pub (.prf key (label w) (encode parts))
/-- A call in the open. The PRF at the label of pair keys lies with ML-KEM. -/
def ask : (f : Fun) → Sf G f.Ans
  | .prf key w y => if w = label "pair" then ringed (.ask key y) else pub (.prf key w y)
  | .g w y => match s.opened.find? fun x => w = label "source" ∧ encode [x.1] <+: y with
    | some x => let t := y.drop (encode [x.1]).length
      .ask (.inr (.inr (x.2.1, t))) fun u => .ret (if t = x.2.2.1 then headed u x.2.2.2 else u)
    | none => pub (.g w y)
  | f => pub f
/-- A fresh stream from 64 uniform bytes, the hedge and a counter. With seeded unset the bytes are drawn when the host falls. -/
def source : Sf G (Safe G) := let x : Source G := ⟨s.owner, s.hedge, none, []⟩
  let s' (x : Source G) := { s with hedge := (s.hedge.1, s.hedge.2 + 1), pos := 0, sources := s.sources ++ [x] }
  if seeded then do let c ← fresh 64; let u ← gAt "source" (x.input c); pure { s' { x with coin := some c } with u := u } else pure (s' x)
/-- A new call of the source if the stream has fewer than n bytes left. No step of the wire reads past the end of a stream. -/
def room (n : ℕ) : Sf G (Safe G) := if 2 ^ 25 < s.pos + n then s.source seeded else pure s
/-- Notes that n bytes of the stream stand for the item x. -/
def note (n : ℕ) (x : ℕ ⊕ Bytes) : Safe G :=
  { s with pos := s.pos + n, sources := s.sources.modify (s.sources.length - 1) fun y => { y with items := y.items ++ [x] } }
/-- The next n bytes of the source's stream, or uniform bytes if seeded is unset. -/
def next (n : ℕ) : Sf G (Bytes × Safe G) := do
  let s ← s.room seeded n
  if seeded then pure (s.u.read s.pos n, { s with pos := s.pos + n }) else (fun x => (x, s.note n (.inr x))) <$> fresh n
/-- All draws of a stream in one modulus. -/
def drawn (h : Bool) (u : Sf G Stream) : Sf G (Drawn × Safe G) := (fun u => (fun i => u.draw (modulus h) i, s)) <$> u
/-- Draws the bytes of call number n of the source if they are not drawn yet, and fixes the start of its stream. The game never does so. -/
def reveal (coins : ℕ → Bytes) (s : Safe G) (n : ℕ) : Sf G (Safe G) := (s.sources[n]?.filter (·.coin = none)).elim (pure s) fun x =>
  (fun c => { s with sources := s.sources.set n { x with coin := some c }
                     opened := s.opened ++ [(c, n, encode x.rest, x.items.flatMap (·.elim coins id))] }) <$> fresh 64
/-- The safe's answer to each call. -/
def answer : (x : SecretCall G) → Sf G (x.Reply × Safe G)
  | .ask f => (·, s) <$> s.ask f
  | .hash y => (List.ofFn ·, s) <$> pub (.hash y)
  | .hedge y n => pure ((), { s with hedge := (y, n) })
  | .source h => ((), ·) <$> source seeded { s with owner := some h }
  | .nonce => s.next seeded 64
  | .seed => (fun (x, s) => (s.names.length, { s with names := s.names ++ [x], namesOf := s.namesOf ++ [s.owner] })) <$> s.next seeded 64
  | .enc (.inr key) => (fun (c, s) => let y := k.K.enc key (c.getD · 0)
      (some (y.1, s.kems.length), { s with kems := s.kems ++ [.inr (List.ofFn y.2)] })) <$> s.next seeded 32
  | .enc (.inl h) => s.owner.elim (pure (none, s)) fun g => do
    let keep (x : Bytes × ℕ) (s : Safe G) := (some (x.1, s.kems.length), { s with kems := s.kems ++ [.inl x.2] })
    if seeded then
      let (c, s) ← s.next true 32
      (·.elim (none, s) (keep · s)) <$> ringed (.enc g h (some (c.getD · 0)))
    else
      let some x ← ringed (.enc g h none) | (fun y => (none, y.2)) <$> s.next false 32
      (fun s => keep x (s.note 32 (.inl x.2))) <$> s.room false 32
  | .pair h ct n x y => do
    let u ← (s.kems.getD n (.inr [])).elim (fun c => ringed (.mine c (encode x))) fun b => ringed (.ask b (encode x))
    let v ← ringed (.theirs h ct (encode y))
    pure (s.pairs.length, { s with pairs := s.pairs ++ [xor64 u v], pairsOf := s.pairsOf ++ [some h] })
  | .outside h ct y => (·.read 0 64, s) <$> ringed (.theirs h ct (encode y))
  | .run n y => (fun u => (s.names.length, { s with names := s.names ++ [u.read 0 64], namesOf := s.namesOf ++ [s.pairsOf.getD n none] })) <$>
      prfAt (s.pairs.getD n []) "run" y
  | .tag n y => (·.read 0 32, s) <$> prfAt (s.pairs.getD n []) "echo" y
  | .check n y τ => (fun u => (decide (τ = u.read 0 32), s)) <$> prfAt (s.pairs.getD n []) "echo" y
  | .commitHash n key y => (·.read 0 192, s) <$> gAt (if key then "key" else "seed") (s.names.getD n [] :: y)
  | .onlinePad n y h => s.drawn h (prfAt (s.pairs.getD n []) "pad" (y ++ [le 8 (modulus h)]))
  | .draws n x => x.input.elim (pure (0, s)) fun y => s.drawn x.2.1 (gAt y.1 (s.names.getD n [] :: y.2))
  | .dither n y r => (fun v => (ditherOf r (nth v), s)) <$> each 8 fun j => gAt "dither" (s.names.getD n [] :: y ++ [le 2 j])
  | .wide n => (MoulinHelped.wideOf ·, s) <$> each 4 fun j => gAt "draw" [s.names.getD n [], text "wide", le 2 j]
  | .disclose n _ => pure (s.names.getD n [], s)
  | .refused n (.inl x) => x.input.elim (pure ([], s)) fun y => (·.refused (modulus x.2.1), s) <$> gAt y.1 (s.names.getD n [] :: y.2)
  | .refused n (.inr (y, h)) => (·.refused (modulus h), s) <$> prfAt (s.pairs.getD n []) "pad" (y ++ [le 8 (modulus h)])
  | .fall h .. => do
    let (seed, coins) ← ringed (.fall h)
    let s ← ((List.range s.sources.length).filter fun n => ∃ x ∈ s.sources[n]?, x.owner = some h).foldlM (reveal coins) s
    pure (⟨seed, coinsOf s.sources h, ownedBy s.pairs s.pairsOf h, ownedBy s.names s.namesOf h⟩, { s with pos := 2 ^ 25 })
end Safe
/-- The safe above ML-KEM. With seeded set it is the protocol. With seeded unset, fresh bytes are uniform, ML-KEM draws its own coins, and G is
programmed at a fall to agree with them. -/
def safe (seeded : Bool) : Layer (Party G → Bytes) (SecretCall.Reply (G := G)) Bool (Party G → Bytes) (RingCall.Reply (G := G)) Bool where
  σ := Safe G
  Z := Fun ⊕ ℕ × Bytes
  V := Two Fun.Ans fun _ => Stream
  ν := laws Fun.law fun _ => unif _
  first pk := pure (pk, {})
  host x s := s.answer k seeded x
  last b _ := pure b

/-- What the wire, the vault and the steps make of the adversary. -/
def above (last : α → Stand G → X Bool) := (wire k α).comp ((vault false _ α).comp (core last))
/-- The game on bytes with falls. -/
def onBytes (last : α → Stand G → X Bool) : Game (Party G → Bytes) (ByteMove.Reply (G := G)) α := (above k last).comp ((safe k true).comp (ring k false))
/-- An adversary on bytes, which gets the host keys. -/
abbrev ByteAdversary (G : Setup) (α : Type) := (Party G → Bytes) → Prog (ByteMove G) ByteMove.Reply α
end MoulinHelped.Adaptive.OnBytes
