import MoulinMajority.Sealed.Witness
import MoulinMajority.Model.Coordinator
/-! # An honest coordinator under the sealed layer

The coordinator is a program that plays the game of `Sealed/Layer`. For each batch it starts one process at each honest party, which
stands for the end of a channel, and gives it each reply once. It asks the cheaters for the words of corrupt parties. The cheaters
see all that it sends and gets. They supply the draws, say which parties miss each deadline, and pick the key, the number of
attempts, each request and each search. While they answer they play the game themselves: they approve requests, run other
sessions, and copy any process, those of the coordinator included. They give no input to a process of the coordinator.

It follows item 5 of section 15 and section 9 of specs/moulin-majority.md. A sealed round opens only on the tags of all its parties. A
message counts if its zero bytes come out. Else its sender gets its tags, or in a last message the hashes of the expected tags
decide. After a failed test before the commit point it sends End, opens the disclosures, tests seeds and run keys against their
hashes, and replays. Public tests, the audit, the choice of sets and the findings after the commit point are those of
`Model/Coordinator`.

Ideal or left out, beside the list of `Sealed/Layer`. The coordinator draws the audited candidates and rows uniformly, so the second
salt is absent. It follows the steps of the least signer, forms no signature, and keeps whole messages where the code keeps hashes.
Deadlines and lifetimes are absent: the cheaters name who is late, and a refused start or request counts as late. Where a last message
and another one both stay shut, the last ones alone are judged, as in the code. Retired machines, expiry of approvals and the deposit of
helped Moulin are outside. Deals and messages of online phases are tested for their kind alone, so values past the end of a field count as false values. An opened
message of one byte is a false form here, where the code reads a complaint. A late complaint on a last reply is lost. The cheaters say
whether a phase signed. Batch number b has at most n - b phases, so n caps the batches, and the phases of each batch. -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Sessions (types holding Mac pairOf answered)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type}

/-- A sum of tags under which the coordinator opened the message of party i among s, or a tag from j for i in that sum. -/
inductive Read (G : Setup) | sum (l : Label) (v : Dig) (s : Finset (Party G)) (i : Party G) (y : Mark) | tag (l : Label) (v : Dig) (j i : Party G) (y : Mark)
/-- The rounds so far, the nonces, the identifier, the transcript hash, the first salt and its number, and the hashes of seeds and run keys. -/
structure Record (G : Setup) where
  (log : RoundLog G := {}) (nonces : Party G → Dig := 0) (rid th salt : Dig := 0) (no : ℕ := 0) (seeds keys : Party G → List Bind := fun _ => [])
/-- What stands when the first salt is drawn: the task, the processes, the record and the deals. -/
structure Shot (G : Setup) where (t : Task G) (c : Party G → ℕ) (h : Record G) (b : Party G → Message G)
/-- A batch whose disclosures passed all tests before the replay: the task, the record, and the seeds and run keys. -/
structure Shown (G : Setup) where (t : Task G) (h : Record G) (seed : Party G → Fin 64 → Dig) (key : Party G → Party G → Dig)
/-- The processes of the coordinator, the parties that missed a deadline or refused, and logs that no step reads: sums and tags for
honest parties, the number of salts, and disclosures. -/
structure Held (G : Setup) where
  (procs : List (Party G × ℕ) := []) (missed : Finset (Party G) := ∅) (read : List (Read G) := [])
  (salts : ℕ := 0) (shown : List (Shown G) := [])
/-- What the cheaters see: the task, the input for each party, and the words of honest parties. salt is set when a salt is due. -/
structure Seen (G : Setup) (V : Type) where
  (task : Option (Task G) := none) (given : Party G → Option (Input G V) := fun _ => none) (said : Party G → Word G := fun _ => .nothing)
  (salt : Option (Shot G) := none)
/-- What they answer: the words of corrupt parties, the parties that miss the deadline, the numbers and draws of new processes, and
their choices. A fresh draw replaces the field salt. -/
structure Answer (G : Setup) where
  (said : Party G → Word G) (mute : Finset (Party G)) (proc : Party G → ℕ) (source : Party G → Source) (key : KeyInfo) (attempts : ℕ)
  (request : Option (List ℕ × Bytes)) (signed : Bool) (search : Search G) (salt : Dig)
/-- How the coordinator reads the bytes of an inner message. It gives none on a false form. -/
abbrev Reader (G : Setup) := Task G → Party G → List (Broadcast G) → Bytes → Option (Inner G)
variable (D : Form G V)
abbrev Coordinator := StateT (Held G) (Prog (Threshold.Move (layered D) ⊕ Held G × Seen G V) (Two Threshold.Move.Reply fun _ => Answer G))
variable {D}
def move (x : Threshold.Move (layered D)) : Coordinator D x.Reply := fun s => (·, s) <$> call (Sum.inl x)
def askCorrupt (v : Seen G V) : Coordinator D (Answer G) := fun s => (·, s) <$> call (Sum.inr (s, v))
def drawn (p : PMF β) : Coordinator D β := fun s => (·, s) <$> sample p
def point (x : Point G) : Coordinator D x.Ans := move (.oracle (.inr x))
def oracles (p : X β) : Coordinator D β := fun s => (·, s) <$> p.via fun z => call (Sum.inl (.oracle (.inl z)))
/-- The dither of party j at place k, from its seed. -/
def expand (u rid salt : Dig) (j : Party G) (k : Fin 64) : Coordinator D Pair := ditherAt j <$> point (.dither u rid salt j k)
def tell (j : Party G) (x : Order G V) : Coordinator D (Word G) := (·.elim .nothing (·.1.1)) <$> move (.step j 0 (.inr x))
/-- Gives each honest party of s its order and gathers the words of s. The cheaters see the orders first and name the parties that get
nothing, and then those whose words are late. If opens is set, a party that refuses counts as one that missed. -/
def gather (s : Finset (Party G)) (v : Seen G V) (opens : Bool) (x : Party G → Order G V) : Coordinator D (Party G → Word G) := do
  let lost := (← askCorrupt v).mute
  let y ← each G.n fun j => if j ∈ (s \ G.corrupt) \ lost then tell j (x j) else pure .nothing
  let a ← askCorrupt { v with said := y }
  modify fun h => { h with missed := h.missed ∪ lost ∪ a.mute ∪ {j ∈ s | opens ∧ y j matches .nothing} }
  pure fun j => if j ∈ a.mute then .nothing else if j ∈ G.corrupt then a.said j else y j
/-- The inputs x for the processes c. -/
def give (s : Finset (Party G)) (opens : Bool) (c : Party G → ℕ) (x : Party G → Input G V) : Coordinator D (Party G → Word G) :=
  gather s { given := fun j => if j ∈ s then some (x j) else none } opens fun j => .give (c j) (x j)
/-- Silent parties of s, pairs from complaints that name another party of S, and parties whose word has a false form. -/
def sorted (s S : Finset (Party G)) (w : Party G → Word G) (due : Party G → Word G → Prop) : Finding G := let l := s.sort (· ≤ ·)
  { silent := l.filter (w · matches .nothing)
    disputes := l.filterMap fun j => match w j with | .complaint i => if i ∈ S.erase j then some {j, i} else none | _ => none
    blamed := l.filter fun j => ¬ (due j (w j) ∨ w j matches .nothing ∨ ∃ i ∈ S.erase j, w j = .complaint i) }
def Word.closed : Word G → Closed | .sealed y => y | _ => ([], [], [])
/-- The tag from j for i in the words w of the parties s. -/
def markIn (s : Finset (Party G)) (w : Party G → Word G) (j i : Party G) : Mark := (((others s j).zip (Word.closed (w j)).1).lookup i).getD 0
/-- Opens the sealed words of s on the hash v, where last marks the messages that get no reply. It gives a finding, or the bytes and
the sum of tags of each party. -/
def unwrapped (l : Label) (v : Dig) (s S : Finset (Party G)) (last : Party G → Prop) (c : Party G → ℕ) (w : Party G → Word G) :
    Coordinator D (Finding G ⊕ (Party G → Bytes × Mark)) := do
  let y := sorted s S w fun j x => ∃ z, x = .sealed z ∧ z.1.length = (others s j).length ∧
    z.2.1.length = (if last j then (others s j).length else 0) ∧ 48 ≤ z.2.2.length
  if y.Nonempty then return .inl y
  let sum (i : Party G) := total ((others s i).map (markIn s w · i))
  modify fun h => { h with read := (honest s).flatMap (fun i => .sum l v s i (sum i) :: (others s i).map fun j => .tag l v j i (markIn s w j i)) ++ h.read }
  let m ← each G.n fun i => if i ∈ s then (under · (Word.closed (w i)).2.2) <$> point (.cover l (sum i) v i) else pure []
  let shut := {i ∈ s | (m i).take 48 ≠ List.replicate 48 0}
  let misses ← each G.n fun i => if i ∈ shut ∧ last i then ((others s i).zip (Word.closed (w i)).2.1).filterMapM fun x =>
    (fun u => if u = x.2 then none else some x.1) <$> point (.markHash v x.1 i (markIn s w x.1 i)) else pure []
  let ends := ({i ∈ shut | last i}).sort (· ≤ ·)
  if ends ≠ [] then return .inl { blamed := ends.filter (misses · = []), disputes := ends.flatMap fun i => (misses i).map ({i, ·}) }
  if shut = ∅ then return .inr fun i => ((m i).drop 48, sum i)
  pure (.inl (sorted shut S (← give shut false c fun i => .handed (markIn s w · i)) fun _ _ => False))

variable (dec : Reader G) (t : Task G) (h : Record G)
/-- The common parts from round 2 on, newest first. -/
def Record.past : List (Broadcast G) := (h.log.rounds.tail.map (·.2.broadcast)).reverse
/-- The messages of a sealed round among s, with dithers for their seeds, the seeds, the tags and the sums. -/
def Record.opened (s : Finset (Party G)) (last : Party G → Prop) (c : Party G → ℕ) (w : Party G → Word G) :
    Coordinator D (Finding G ⊕ (Party G → Inner G × Option Mark)) := do
  let y ← unwrapped .view h.th s t.parties last c w
  let .inr m := y | pure (.inl (y.getLeft?.getD {}))
  let x (j : Party G) := dec t j h.past (m j).1
  let names := (s.sort (· ≤ ·)).filter (x · = none)
  if names ≠ [] then return .inl { blamed := names }
  .inr <$> each G.n fun j => do
    let z := if j ∈ s then (x j).getD ({}, fun _ => none, 0) else ({}, fun _ => none, 0)
    let d ← each 64 fun k => (z.2.1 k).elim (pure none) fun u => some <$> expand u h.rid h.salt j k
    pure (({ z.1 with seeds := fun k => if e : k < 64 then d ⟨k, e⟩ else none }, z.2), some (m j).2)
/-- The reply for the messages b, with the further fields r. -/
def replyTo (spread : Bool) (b : Party G → Message G) (r : Broadcast G) : View G where
  broadcast := { r with sum := ∑ j ∈ if t.slots = 0 then t.dealers.toFinset else t.parties, (b j).sum,
                        list := fun j => if j ∈ t.parties ∧ ¬ spread then (b j).entry j else 0 }
  priv j := ⟨fun _ => none, fun k i => if spread then codeword t.f (b i).toCoordinator (G.point j) else (b i).deal k j, ∅⟩
/-- Adds the sums and the list of hashes to the reply v, and moves the transcript hash on. -/
def Record.wrap (s : Finset (Party G)) (m : Party G → Inner G × Option Mark) (v : View G) : Coordinator D (Record G × (Party G → Input G V)) := do
  let list ← each G.n fun j => if j ∈ s then point (.hash (.part (v.priv j).received (fun i => (m i).1.2.2 j) (m j).2)) else pure 0
  let th ← point (.hash (.view h.th v.broadcast list))
  pure ({ h with th := th, log.rounds := h.log.rounds ++ [(fun j => (m j).1.1, v)] },
    fun j => .reply v.broadcast (v.priv j).received (fun i => (m i).1.2.2 j) (m j).2 list)
/-- Value number k of 64 bytes. -/
def piece (m : Bytes) (k : ℕ) : Dig := fun n => m.getD (64 * k + n) 0
/-- End. The coordinator blames a false form or a broken hash, pairs parties whose run keys differ, and else replays all parties and
blames those whose messages deviate first. -/
def Record.disclose (c : Party G → ℕ) : Coordinator D (Finding G) := do
  let y ← unwrapped .failed h.rid t.parties t.parties (fun _ => True) c (← give t.parties false c fun _ => .stop)
  let .inr m := y | pure (y.getLeft?.getD {})
  let short := t.sortedParties.filter fun i => (m i).1.length ≠ 64 * ((places t i).length + (partners t i).length)
  if short ≠ [] then return { blamed := short }
  let seed (i : Party G) (k : Fin 64) := piece (m i).1 ((places t i).idxOf k)
  let key (i j : Party G) := piece (m i).1 ((places t i).length + (partners t i).idxOf j)
  let bound ← each G.n fun i => if i ∈ t.parties then do
      pure (decide ((← (places t i).mapM fun k => point (.bindSeed (seed i k) (h.nonces i) i k)) = h.seeds i ∧
        (← (partners t i).mapM fun j => point (.bindKey (key i j) h.rid (pairOf i j))) = h.keys i))
    else pure true
  let names := t.sortedParties.filter (!bound ·)
  let pairs := (t.sortedParties.product t.sortedParties).filterMap fun (i, j) =>
    if i < j ∧ j ∈ partners t i ∧ key i j ≠ key j i then some {i, j} else none
  if names ≠ [] ∨ pairs ≠ [] then return { blamed := names, disputes := pairs }
  modify fun s => { s with shown := ⟨t, h, seed, key⟩ :: s.shown }
  let o ← each G.n fun i => if i ∈ t.parties then do
      let u ← each G.n fun j => if j ∈ partners t i then do pure (← point (.streams (key i j) i j), ← point (.streams (key i j) j i)) else pure 0
      let d ← each 64 fun k => if k ∈ places t i then expand (seed i k) h.rid h.salt i k else pure 0
      pure (⟨u, h.log.rounds.zipIdx.foldl (fun x y => t.receives y.2 x (y.1.2.priv i).received) 0, nth d⟩ : PartyState G)
    else pure ⟨0, 0, 0⟩
  let differs (i : Party G) := (List.zipWith (fun s y => s.body (o i) ≠ y.1 i)
    (replayed (t.plan.party t i) (h.log.rounds.map (·.2.broadcast))) h.log.rounds).tail.findIdx id
  pure { blamed := t.sortedParties.filter fun i => differs i + 1 < h.log.rounds.length ∧ ∀ j ∈ t.parties, differs i ≤ differs j }
/-- The words of round 2: the deals, with the hashes of seeds and run keys. -/
def Record.dealt (w : Party G → Word G) : Finding G ⊕ Record G × (Party G → Inner G × Option Mark) :=
  let y := sorted t.parties t.parties w fun j x => ∃ b u v, x = .deal b u v ∧ u.length = (places t j).length ∧ v.length = (partners t j).length
  if y.Nonempty then .inl y else
    .inr ({ h with seeds := fun j => match w j with | .deal _ u _ => u | _ => [], keys := fun j => match w j with | .deal _ _ v => v | _ => [] },
      fun j => ((match w j with | .deal b .. => if j ∈ t.parties then b else {} | _ => {}, fun _ => none, 0), none))
/-- The rounding parties with an audited seed that is missing or misses its hash. -/
def Record.unbound (audited : Finset ℕ) (m : Party G → Inner G × Option Mark) : Coordinator D (List (Party G)) := do
  let ok ← each G.n fun i => if i ∈ t.rounders then each 64 fun k => if k.1 ∈ audited then ((m i).1.2.1 k).elim (pure false) fun u =>
    (fun y => decide ((h.seeds i)[(places t i).idxOf k]? = some y)) <$> point (.bindSeed u (h.nonces i) i k) else pure true else pure fun _ => true
  pure (t.sortedParties.filter fun i => ∃ k, ok i k = false)
/-- The first salt. -/
def salted (x : Shot G) : Coordinator D (Record G) := do
  let no := (← get).salts; let x := { x with h.no := no }
  let a ← askCorrupt { salt := some x }
  modify fun s => { s with salts := no + 1 }
  pure { x.h with salt := a.salt }
/-- From the reply to round 1 up to the commit point. x holds the inputs that wait to be given. -/
def early (key : KeyInfo) (c : Party G → ℕ) : PreCommit G (PrepResult G) → Record G → (Party G → Input G V) →
    Coordinator D (Finding G ⊕ PrepResult G × Record G × (Party G → Input G V))
  | .send s k, h, x => do
    let n := h.log.rounds.length; let among := taggers t n; let old := h.log.rounds.getLast?.elim {} (·.2.broadcast)
    let w ← give among false c x
    let y ← if n = 1 then (Record.dealt t h w).elim (pure ∘ .inl) fun z => (.inr ⟨·, z.2⟩) <$> salted ⟨t, c, z.1, fun j => (z.2 j).1.1⟩
      else (·.map id (h, ·)) <$> h.opened dec t among (fun j => j ∉ t.signers ∧ s.step matches .commit) c w
    let .inr (h, m) := y | pure (.inl (y.getLeft?.getD {}))
    let b (j : Party G) := (m j).1.1
    let r : Broadcast G ← if t.slots ≠ 0 ∧ n = 6 then (fun A => { word := h.log.word t A }) <$> oracles (call (Ora.a key.rho))
      else if t.slots ≠ 0 ∧ 3 ≤ n then pure { word := if n = 10 then h.log.clear t b else 0 } else match n with
      | 1 => pure { sid := h.salt }
      | 2 => drawn do
        let u ← given (unif (Finset (Fin 64))) fun u => #u = t.audits ∧ ∀ c ∈ u, c.val < t.candidates
        let g ← unif (Fin 40 → Fin 90112 → Bool)
        pure { audited := u.image (·.val), rows := fun i n => g (.ofNat 40 i) (.ofNat 90112 n) }
      | 3 => (fun A => { word := ofQ fun k => nth (imageOf A (after (2816 * candidateOf t old (k / 1536)) (h.log.roundingSum t))) (k % 1536) }) <$>
          oracles (call (Ora.a key.rho))
      | _ => pure {}
    let v := replyTo t false b r
    let v := if t.slots = 0 then v else { v with priv := fun j => { v.priv j with received := fun d _ => h.log.gives t (n + 1) b d j } }
    let names ← if n = 3 then h.unbound t old.audited m else pure []
    if names ≠ [] then return .inl { blamed := names }
    let (h', x') ← h.wrap among m v
    if n = 3 ∧ ¬ (h.log.audit t old b).2 ∨ n = 2 ∧ ¬ h.log.SquaresOk t b then .inl <$> h'.disclose t c else early key c (k v.broadcast v.broadcast.list) h' x'
  | .done κ, h, x => pure (.inr (κ, h, x))
  | _, h, _ => .inl <$> h.disclose t c

/-- After the commit point, among the signers: the load under the layer (phase is none), or an online phase in the clear. Blame comes
from complaints, false forms, wrong codeword symbols and points that do not fit. -/
def late (i : Party G) (c : Party G → ℕ) (phase : Option ℕ) : PostCommit G β → Record G → (Party G → Input G V) → (opens : Bool) → Option Vals →
    Coordinator D (Finding G ⊕ Option β × Record G)
  | .ask z k, h, x, opens, due => do late i c phase (k (← oracles (answered z))) h x opens due
  | .send s k, h, x, opens, due => do
    let u := t.afterCommit; let w ← give t.signers opens c x
    let y ← if phase = none then h.opened dec t t.signers (fun _ => False) c w else
      let y := sorted t.signers t.parties w fun _ x => x matches .clear ..
      pure (if y.Nonempty then .inl y else .inr fun j => if j ∈ t.signers then (((w j).body, fun _ => none, (w j).tags), none) else (({}, fun _ => none, 0), none))
    let .inr m := y | pure (.inl (y.getLeft?.getD {}))
    let b (j : Party G) := (m j).1.1
    let points (j : Party G) := if s.spread ∨ s.echo = ∅ then (b j).toCoordinator else (b j).entry j
    let names := u.sortedParties.filter fun j => ∃ d ∈ due, points j ≠ codeword u.f d (G.point j)
    if names ≠ [] then return .inl { blamed := names }
    let some f := if s.lists ∨ s.echo = ∅ then fit G.point u.parties u.f points else some 0 | return .inl { misfit := points }
    if s.echo = ∅ then return .inr (none, h)
    let v := replyTo u s.spread b {}; let l (j : Party G) := if s.spread then (v.priv j).received false else v.broadcast.list
    let (h, x) ← phase.elim (h.wrap t.signers m v) fun k => pure (h, fun j => .online k (l j) fun e => (m e).1.2.2 j)
    late i c phase (k v.broadcast (l i)) h x false (if s.spread then f 0 else none)
  | p, h, x, _, _ => do
    let y := sorted t.signers t.parties (← give t.signers false c x) fun _ _ => True
    pure (if y.disputes ≠ [] then .inl { disputes := y.disputes } else .inr (match p with | .done b => b | _ => none, h))
/-- At most n online phases on a ready batch. It gives the finding of the phase that fails, and whether one signed. -/
def phases (pub : List KeyInfo) (i : Party G) (c : Party G → ℕ) (h : Record G) : ℕ → ReadyBatch → Bool → Coordinator D (Option (Finding G) × Bool)
  | 0, _, signed => pure (none, signed)
  | n + 1, p, signed => do
    let a ← askCorrupt {}
    let some (ts, m) := a.request.filter fun y => y.1 ≠ [] ∧ y.1.Pairwise (· < ·) ∧ ∀ τ ∈ y.1, p.image τ ≠ none | pure (none, signed)
    let r : Request (types G V) := ⟨holding G V D.level pub p.key, t.signers, m, .attempts ts⟩
    match ← late dec t i c (some n) (signing t.afterCommit i p ts m) h (fun _ => .sign n r) true none with
    | .inl y => pure (y, signed)
    | .inr _ => phases pub i c h n { p with image := fun τ => if τ ∈ ts then none else p.image τ } (signed ∨ (← askCorrupt {}).signed)
/-- One batch with its phases. Round 1 starts the processes. -/
def batch (pub : List KeyInfo) (S : List (Party G)) (i : Party G) (key : KeyInfo) (K : Size) (n : ℕ) : Coordinator D (Option (Finding G) × Bool) := do
  let t : Task G := .batch S.toFinset key K
  let a ← askCorrupt { task := some t }; let c := a.proc
  modify fun h => { h with procs := h.procs ++ S.map fun j => (j, c j) }
  let w ← gather t.parties { task := some t } true fun j => .start (c j) t (a.source j)
  let y := sorted t.parties t.parties w fun _ x => x matches .nonce _
  if y.Nonempty then return (y, false)
  let nonces := only t.parties fun j => match w j with | .nonce u => u | _ => 0
  let e ← point (.hash (.part 0 0 none)); let list := only t.parties fun _ => e
  let rid ← point (.hash (.rid t nonces)); let th ← point (.hash (.view rid {} list))
  let p := match t.plan.party t i with | .send _ k => k {} 0 | p => p
  let y ← early dec t key c p { log := { rounds := [(fun _ => {}, {})] }, nonces := nonces, rid := rid, th := th } fun _ => .first nonces list
  let .inr (κ, h, x) := y | pure (y.getLeft?, false)
  let word := h.log.rounds[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.broadcast.word)
  match ← late dec t i c none (openMaskedKey t.afterCommit i key word κ.revealed) h x false none with
  | .inr (some p, h) => phases dec t pub i c h n p false
  | y => pure (y.getLeft?, false)
/-- At most n batches under one selector. It gives the selector and each failed set with its finding. -/
def lifetime (pub : List KeyInfo) (key : KeyInfo) (K : ℕ) : ℕ → Selector G → Coordinator D (Selector G × List (List (Party G) × Finding G))
  | 0, p => pure (p, [])
  | n + 1, p => do
    let (p, some (i :: W)) := p.pick key.committee (← askCorrupt {}).search | pure (p, [])
    let (S, k, w) := p.widen key.committee (i :: W)
    let (y, signed) ← batch dec pub S i key ⟨if p.failed then 4 else K, k, w⟩ n
    let p := if signed then { p with failed := false } else p
    let (p', l) ← lifetime pub key K n (y.elim p (p.note key.committee (i :: W)))
    pure (p', (y.map fun y => (if y.misfit.isSome then i :: W else S, y)).toList ++ l)

/-- The move gives an input to a process of the coordinator. -/
def Held.Holds (s : Held G) : Threshold.Move (layered D) → Prop | .step j _ (.inr (.give p _)) => (j, p) ∈ s.procs | _ => False
/-- The cheaters get the public value and the states of corrupt machines, and answer with a state of their own. -/
structure Cheaters (D : Form G V) where
  (σ : Type) (first : Start D → σ) (act : Held G × Seen G V → σ → Prog (Threshold.Move (layered D)) Threshold.Move.Reply (Answer G × σ))
  (apart : ∀ x s, Law.Calls (fun z => decide (x.1.Holds z)) (act x s) 0)
/-- The coordinator with the cheaters for at most n batches, where each salt is the answer to a call. It also gives the logs. -/
def Cheaters.opened (B : Cheaters D) (n : ℕ) (z : Start D) :
    Prog (Threshold.Move (layered D) ⊕ Shot G) (Two Threshold.Move.Reply fun _ => Dig) (RunSummary G × Held G) :=
  let p : Coordinator D _ := do
    let a ← askCorrupt {}; pure (a.key, ← lifetime dec z.1.1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {})
  (fun y => ((y.1.1.1, y.1.1.2.1, y.1.1.2.2, y.1.2.missed), y.1.2)) <$> (p.run {}).serve (fun
    | .inl x, s => .ask (.inl x) fun y => .ret (y, s)
    | .inr x, s => do
      let y ← (B.act x s).via fun m => .ask (.inl m) .ret
      x.2.salt.elim (pure y) fun u => .ask (.inr u) fun v => .ret ({ y.1 with salt := v }, y.2)) (B.first z)
/-- The same as an adversary of the game, with uniform salts and the log of sums and tags. -/
def Cheaters.joined (B : Cheaters D) (n : ℕ) : Threshold.Adversary (layered D) (RunSummary G × List (Read G)) := fun z =>
  (fun y => (y.1, y.2.read)) <$> (B.opened dec n z).via fun | .inl x => call x | .inr _ => sample (unif Dig)
end MoulinMajority.Sealed.Identify
