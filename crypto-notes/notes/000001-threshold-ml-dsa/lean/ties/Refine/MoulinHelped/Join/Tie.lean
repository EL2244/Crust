import Refine.MoulinHelped.Join.FedSpec
import Refine.MoulinHelped.Join.FrameSpec
import Refine.MoulinHelped.Join.LinkedSpec
import Refine.MoulinHelped.Join.Shape
import Refine.MoulinHelped.Join.SoundCore
import Refine.MoulinHelped.Statement.Party
open MoulinHelped
/-! # The relation between the code's world, the relay and the game on bytes -/
noncomputable section
namespace Refine.Helped
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Common Aeneas.Std moulin_majority
variable {G : Setup} {σ δ : Type} (k : Kit G) (X : Tables)

/-- What each state of the game on bytes has, whatever the attacker does through the relay. -/
structure Well (s : OnState G) : Prop where
  (apart : Apart s) (names : NamesIn s) (bare : CoreBare s) (sound : Cored.Sound X s.1.2.2) (barred : s.1.1.barred = [])
  (wirePk : s.1.1.pk = fun j => (k.K.gen (s.2.2.1 j)).1) (safePk : s.2.1.pk = fun j => (k.K.gen (s.2.2.1 j)).1)
abbrev WireRec (G : Setup) := Party G × Bytes × KeyInfo × (Party G → ℕ)
abbrev CoreRec (G : Setup) := Party G × KeyInfo × MoulinMajority.Vals
/-- The session makes a share or a batch, and has not stored it. -/
def Stands.Making : Stands → Prop | .key _ | .move _ | .batch _ => True | _ => False
variable (w : World G) (s : OnState G)
/-- The stored share z is the record y of the wire and the record v of the steps. -/
structure Stores (z : Owned G) (y : WireRec G) (v : CoreRec G) : Prop where
  party : y.1 = z.party ∧ v.1 = z.party ∧ v.2.1 = y.2.2.1 ∧ z.party ∉ G.corrupt
  reads : ∃ data c x, (v.2.1.committee, data, c) ∈ w.committees ∧ ShareIs X z.share z.party v.2.1 data x ∧ x.share = v.2.2 ∧ x.view = y.2.1 ∧
    ∀ i ∈ (G.members v.2.1.committee).erase z.party, s.2.1.pairs.getD (y.2.2.2 i) [] = x.keys (G.point i) ∧ y.2.2.2 i < s.2.1.pairs.length
  origin : ∃ I ∈ (s.1.2.2.1.committed.filter (·.1.1 matches .keygen _))[v.2.1.keyNo]?, List.ofFn I.1.2.2 = z.origin
  root : ∃ v' ∈ s.1.2.2.2.stored.reverse[z.root]?, v'.2.1.keyNo = v.2.1.keyNo
  made : ∃ I ∈ s.1.2.2.1.committed[v.2.1.runNo]?, (∃ e ∈ w.sessions, e.party = z.party ∧ e.id = some (List.ofFn I.1.2.2)) ∧
    ∀ e ∈ w.sessions, e.party = z.party → e.id = some (List.ofFn I.1.2.2) → ¬ e.stands.Making
  madeBy : ∃ I ∈ s.1.2.2.1.committed[v.2.1.runNo]?, List.ofFn I.1.2.2 = z.made
/-- The share z is stored, with the key as its record's public part. -/
def KeyOf (z : Owned G) (key : KeyInfo) : Prop := ∃ y v, (z, y, v) ∈ w.shares.zip (s.1.1.stored.zip s.1.2.2.2.stored) ∧ v.2.1 = key
/-- The task of session e is that of link l. -/
def TaskTie (e : Session G) (l : Link G) : Prop := decodeParts e.task = some l.parts ∧ match e.base with
  | none => l.task = .keygen (G.committee e.party) ∧ part e.task 1 = [1]
  | some z => ∃ key, KeyOf w s z key ∧ ((∃ S ρ, l.task = .reshare S key ρ ∧ part e.task 1 = [3]) ∨ ∃ S K, let t : MoulinHelped.Task G := .batch S key K
      (l.task = t ∨ l.task = t.afterCommit ∧ 3 ≤ l.n) ∧ t.Ok ∧ ¬ Keying e.task ∧ (t.signers = World.keepers e ∧ t.holders = holdersOf e.party e.task) ∧ ((part e.task 2).headD 0).val = K.attempts ∧
        (part e.task 1 = [4] ↔ K.slots ≠ 0))
/-- The link of a session that can still move: its task, its identifier and its count of replies. -/
structure LinkTie (e : Session G) (r : Seen G) (l : Link G) : Prop where
  (party : l.party = e.party) (task : TaskTie w s e l) (first : l.n = 0 → e.id = none) (id : 1 ≤ l.n → e.id = some l.sid)
  (online : r.online ↔ l.attempts ≠ 0) (replies : r.online = false → l.n = r.replies ∨ 3 ≤ l.n ∧ 3 ≤ r.replies)
  (late : l.attempts ≠ 0 → 3 ≤ l.n ∧ ¬ Keying e.task) (member : l.party ∈ l.task.parties ∪ l.task.receivers)
/-- The digest d opens an online phase on this request. -/
def OpensOn (d : Transcript G) (request : Bytes) : Prop := ∃ r ∈ d.past.head?, r.request.1 ≠ [] ∧
  request = encode [List.ofFn (d.reply 1).sid, counted r.request.1, r.request.2, [if r.fast then 1 else 2]]
/-- The digest d lies in the phase that this request opened. -/
def Rooted (d : Transcript G) (request : Bytes) : Prop :=
  ∃ rs d₀, d.past = rs ++ d₀.past ∧ (∀ x ∈ rs, x.request.1 = []) ∧ OpensOn (G := G) d₀ request
def RootAt (c : ℕ) (request : Bytes) : Prop := ∀ l e a, s.1.1.links[c]? = some l → l.fast = true → l.runBelow = .inr e →
  s.1.2.2.2.runs[e]? = some a → Rooted a.transcript request
/-- Link c follows the stage of session e, unless the relay has dropped it. -/
def Tracks (ready : δ → Option (OutputShares × ReadyBatch × Bytes)) (c : ℕ) (e : Session G) (r : Seen G) : Stage G (Last δ) → Prop
  | .waits f | .confirms f => r.dropped = false ∧ ∃ p l, f = p.prog ∧ Joined X.K ready s c p ∧ Unkept c s ∧ s.1.1.links[c]? = some l ∧ LinkTie w s e r l ∧
      RootAt s c r.request
  | .ended => r.dropped = true ∨ ShutAt c s.1.1 ∧ Unkept c s
def Stage.Open : Stage G δ → Prop | .confirms _ => False | _ => True
/-- The readings of an erased batch, and of long and short phases. -/
structure Phases (G : Setup) where
  (erased : moulin_helped.deposit.Ready → Prop) (long : Here G → OutputShares → ReadyBatch → moulin_helped.deposit.Long → Stage G (Last Bool) → Prop)
  («short» : Here G → OutputShares → ReadyBatch → moulin_helped.short.Short → Stage G (Last Bool) → Prop)
variable (Ready : moulin_helped.deposit.Ready → Here G → OutputShares → ReadyBatch → Prop) (Signs : Phases G)
/-- The claims on a session that makes a share for party j, and what each stored share reads as. -/
def Makes {τ : Type} (j : Party G) (At : σ → Stage G (Last Unit) → Prop) (share : τ → Option committee.Share)
    (round : σ → Slice U8 → Array U8 64#usize → Result (core.result.Result (moulin_majority.Step τ) Abort × σ))
    (confirm : σ → Slice U8 → Result (core.result.Result Unit Abort)) : Prop :=
  ∃ keeps ends, Rounds X (w.seeds (k.host j)) At keeps ends round ∧ Confirming X (w.seeds (k.host j)) At confirm ∧
    (∀ y x, keeps y x → ∃ s' ∈ share y, ∃ data c, (G.committee j, data, c) ∈ w.committees ∧ ∀ key : KeyInfo, key.committee = G.committee j →
      key.rho = x.rho → key.t = x.T → ShareIs X s' j key data x) ∧ ∀ y m b H, ends y m b H → share y = none ∧ b = .last m
/-- Where an online phase may end with no message, and its count of replies. -/
def Seen.calm (r : Seen G) : ℕ → Bytes → Prop := if part r.request 3 = [1] then fun _ _ => True else r.Fits
def Seen.rounds (r : Seen G) : ℕ := if part r.request 3 = [1] then 3 else 5
/-- An online phase on the batch at place b. The relay drops it when the batch is erased. -/
def PhaseTie (At : Here G → OutputShares → ReadyBatch → σ → Stage G (Last Bool) → Prop) (c : ℕ) (e : Session G) (r : Seen G) (b : ℕ) (st : σ) : Prop :=
  ¬ Keying e.task ∧ e.id ≠ none ∧ ∃ e' ∈ w.sessions[b]?, ∃ bt, e'.stands = .ready bt ∧ (r.dropped = true ∧ Signs.erased bt ∨
    ∃ H keep p p' f, At H keep p st (.waits f) ∧ Ready bt H keep p' ∧ p'.key = p.key ∧ p'.A = p.A ∧ p'.maskedKey = p.maskedKey ∧
      Tracks X w s (fun _ => none) c e r (.waits f) ∧ Runs X r.calm (r.rounds - r.replies) r.replies f)
/-- The batch of session e has lost the attempts of each request on it. -/
def Lost (e : Session G) (p : ReadyBatch) : Prop := ∀ x ∈ w.signed, x.1.party = e.party → e.id = some (part x.2 0) →
  ∀ τ ∈ (part x.2 1).tail.map (·.val), p.image τ = none
/-- The state of session number c, against link c. -/
def StandTie (c : ℕ) (e : Session G) (r : Seen G) : Prop := letI := X.ext
  let last {σ : Type} (At : σ → Stage G (Last Unit) → Prop) (st : σ) (n : ℕ) := ∃ f, At st (.confirms f) ∧
    Tracks X w s (fun _ => none) c e r (.confirms f) ∧ ∃ v ∈ s.1.2.2.2.stored.reverse[n]?, v.1 = e.party ∧ Reporting c s v.2.1
  match e.stands with
  | .key st => e.base = none ∧ ∃ At g, Makes k X w e.party At some moulin_helped.keygen.KeyGen.round moulin_helped.keygen.KeyGen.confirm ∧ At st g ∧ g.Open ∧
      Tracks X w s (fun _ => none) c e r g
  | .move st => e.base ≠ none ∧ Keying e.task ∧ ∃ At g, Makes k X w e.party At id (fun s y _ => moulin_helped.reshare.Reshare.round s y) moulin_helped.reshare.Reshare.confirm ∧
      At st g ∧ g.Open ∧ Tracks X w s (fun _ => none) c e r g
  | .confirmKey st n => Keying e.task ∧ ∃ At, Confirming X (w.seeds (k.host e.party)) At moulin_helped.keygen.KeyGen.confirm ∧ last At st n
  | .confirmMove st n => Keying e.task ∧ ∃ At, Confirming X (w.seeds (k.host e.party)) At moulin_helped.reshare.Reshare.confirm ∧ last At st n
  | .batch st => ¬ Keying e.task ∧ r.online = false ∧ ∃ At g, At st g ∧ g.Open ∧ Tracks X w s some c e r g ∧
      Rounds X none At (fun _ _ => False)
        (fun b m e H => match e with | .last z => b = none ∧ m = z | .done (keep, p, z) => m = z ∧ ∃ b' ∈ b, Ready b' H keep p)
        (fun s y _ => moulin_helped.deposit.Prepare.round s y) ∧
      (∀ s f l, At s (.waits f) → Given none 3 [] l → WP.spec (moulin_helped.deposit.Prepare.disclose s) fun r =>
        match next X (f none) l with
        | .done (.error .shown) l' => l'.left = some (r.map (bytes ·.val)) ∧ r.isSome | .done (.error .over) _ => r = none | _ => False) ∧
      ∀ s, At s .ended → WP.spec (moulin_helped.deposit.Prepare.disclose s) (· = none)
  | .ready b => ¬ Keying e.task ∧ e.id ≠ none ∧ (r.dropped = true ∧ Signs.erased b ∨ r.dropped = false ∧ ∃ H keep p l, Ready b H keep p ∧
      EndedL s c H keep (some p) ∧ ShutAt c s.1.1 ∧ s.1.1.links[c]? = some l ∧ LinkTie w s e r l ∧ e.party ∈ l.task.parties ∧ 3 ≤ l.n ∧ Lost w e p)
  | .signs b st => PhaseTie X w s Ready Signs Signs.long c e r b st
  | .briefs b st => PhaseTie X w s Ready Signs Signs.short c e r b st
  | .ended => r.dropped = true ∨ ShutAt c s.1.1 ∧ Unkept c s
/-- What the relay's record says of the kind of session. -/
def Placed (c : ℕ) (e : Session G) (r : Seen G) : Prop := match e.stands with
  | .signs b _ | .briefs b _ => r.online = true ∧ r.root = b
  | .ended => r.online = true → r.dropped = true
  | _ => r.online = false ∧ r.root = c
/-- The online phase y of the steps is the one that the request e started. -/
def Started (e : Session G × Bytes) (y : ℕ × Transcript G × Bytes × Bytes) : Prop :=
  y.2.2.1 = part e.2 2 ∧ y.2.1.task.signers = World.keepers e.1 ∧ OpensOn y.2.1 e.2 ∧
    ((∃ e' ∈ w.sessions, e'.party = e.1.party ∧ e'.id = some (part e.2 0)) ∧
      ∀ e' ∈ w.sessions, e'.party = e.1.party → e'.id = some (part e.2 0) → ¬ e'.stands.Making) ∧ ∃ z ∈ e.1.base, ∃ key, KeyOf w s z key ∧ y.1 = key.keyNo ∧
    y.2.2.2 = Tables.valueOf X.ora (digest MoulinHelped.hash (key.pk (X.ora (.a key.rho))) y.2.2.1)
/-- The kinds of sessions, one ready batch for each party and identifier, one phase for each party and request, and a request
behind each first message of a short phase. -/
structure Extra (w : World G) (t : List (Seen G)) (s : OnState G) : Prop where
  placed : ∀ (c : ℕ) e r, w.sessions[c]? = some e → t[c]? = some r → Placed c e r
  sole : ∀ (c c' : ℕ) e e' b b', w.sessions[c]? = some e → w.sessions[c']? = some e' → e.stands = .ready b → e'.stands = .ready b' →
    e'.party = e.party → e'.id = e.id → c' = c
  asked : ∀ (c c' : ℕ) r r', t[c]? = some r → t[c']? = some r' → r.online = true → r'.online = true → r'.party = r.party →
    r'.request = r.request → c' = c
  logged : ∀ r ∈ t, r.online = true → ∃ x ∈ w.signed, x.1.party = r.party ∧ x.2 = r.request
  marks : ∀ y ∈ s.1.2.2.2.fast.marks, (∀ r ∈ y.1.2.past.head?, r.request.1 = []) ∨ ∃ x ∈ w.signed, x.1.party = y.1.1 ∧ OpensOn y.1.2 x.2
/-- The tie after n messages. -/
structure Tied (n : ℕ) (w : World G) (t : Count × List (Seen G)) (s : OnState G) : Prop where
  (well : Well k X s) (whole : w.broke = false) (seeds : s.2.2.1 = w.seeds) (count : t.1 = w.count)
  committees : s.1.1.committees = w.committees.map fun x => (x.1, x.2.1, List.ofFn (X.hashOf "cohort" [x.2.1]))
  (once : (w.committees.map (·.1)).Nodup)
  formed : ∀ x ∈ w.committees, CommitteeIs (G := G) x.2.2 x.1 x.2.1 ∧ ∀ j ∈ G.members x.1, j ∉ G.corrupt → keyIn x.2.1 j = (k.K.gen (w.seeds (k.host j))).1
  (links : s.1.1.links.length = w.sessions.length) (seen : t.2.length = w.sessions.length)
  sessions : ∀ c e r, w.sessions[c]? = some e → t.2[c]? = some r →
    r.party = e.party ∧ r.task = e.task ∧ r.id = e.id ∧ e.party ∉ G.corrupt ∧ StandTie k X w s Ready Signs c e r
  distinct : ∀ (c c' : ℕ) e e', w.sessions[c]? = some e → w.sessions[c']? = some e' → e.stands.Making → e'.party = e.party →
    e'.id = e.id → e.id ≠ none → c' = c
  (lengths : s.1.1.stored.length = w.shares.length ∧ s.1.2.2.2.stored.length = w.shares.length)
  stores : ∀ x ∈ w.shares.zip (s.1.1.stored.zip s.1.2.2.2.stored), Stores X w s x.1 x.2.1 x.2.2
  single : s.1.2.2.2.stored.Pairwise fun a b => a.1 = b.1 → a.2.1 ≠ b.2.1
  started : List.Forall₂ (Started X w s) w.signed s.1.2.2.2.sessions
  tags : ∀ τ ∈ s.1.2.2.2.tags, Cored.Dull τ ∨ ∃ e ∈ w.signed, e.1.party = τ.1 ∧ OpensOn τ.2.1 e.2
  reported : ∀ i ∈ w.reported, ∃ v ∈ s.1.2.2.2.stored.reverse[i]?, (v.1, v.2.1) ∈ s.1.2.2.2.reports
  runs : s.1.2.2.1.runs.length ≤ n
  led : s.1.2.2.1.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = 0) ≤ w.count.led
  (rings : s.2.2.2.length ≤ 256 * w.count.keying) (met : s.1.2.2.2.attemptsSpent ≤ 256 * n) (extra : Extra w t.2 s)
open Aeneas Aeneas.Std.WP moulin_core in
/-- The claim on a batch, for a given reading of ready batches. -/
def BatchBody : Prop := letI := X.ext
  ∀ share j key y x, ShareIs X share j key y x →
  let parts (S K) := taskParts X y [] x.view (.batch S key K : MoulinHelped.Task G)
  let Takes (S K) (task : Slice U8) := (Task.batch S key K : MoulinHelped.Task G).Ok ∧ j ∈ S ∧ bytes task.val = encode (parts S K)
  (∃ At : moulin_helped.deposit.Prepare → Stage G (Last (OutputShares × ReadyBatch × Bytes)) → Prop,
    (∀ S K task seed l, Takes S K task → Given none 2 [seed] l → moulin_helped.deposit.Prepare.start share task seed ⦃
      Starts At (opening X (batchRun X.K { share := x.share, keys := fun i => x.keys (G.point i) } key) j (.batch S key K) (parts S K)
        l) ⦄) ∧
    Rounds X none At (fun _ _ => False)
      (fun b m e H => match e with | .last z => b = none ∧ m = z | .done (keep, p, z) => m = z ∧ ∃ b' ∈ b, Ready b' H keep p)
      (fun s y _ => moulin_helped.deposit.Prepare.round s y) ∧
    (∀ s k l, At s (.waits k) → Given none 3 [] l → moulin_helped.deposit.Prepare.disclose s ⦃ r =>
      match next X (k none) l with
      | .done (.error .shown) l' => l'.left = some (r.map (bytes ·.val)) ∧ r.isSome | .done (.error .over) _ => r = none | _ => False ⦄) ∧
    ∀ s, At s .ended → moulin_helped.deposit.Prepare.disclose s ⦃ r => r = none ⦄) ∧
  ∀ task seed, (∀ S K, ¬ Takes S K task) → moulin_helped.deposit.Prepare.start share task seed ⦃ r => r = .Err .Task ⦄
/-- What each step of the tie takes. -/
structure Env (M : ℕ) : Prop where
  (bits : System.Platform.numBits = 64) (ok : k.Ok) (laid : Laid G) (sized : Sized k.K) (kem : X.K = k.K) (reach : Reach G M)
  (keygen : KeyGenClaim X G) (reshare : ReshareClaim X G) (online : Online X Ready Signs.erased Signs.long Signs.short) (batch : BatchBody X Ready) (storage : Storage X G)
/-- The move x shows the same reply on both sides and keeps the tie. -/
def Kept' (n : ℕ) (w : World G) (t : Count × List (Seen G)) (s : OnState G) (ch : Pick) (u : Fin 2 → Fin 64 → Fin 256) (x : Call G) : Prop :=
  let y := relayAt k X ch x t s ⟨List.ofFn u, 0⟩
  (World.move k X u x w).1 = y.1.1 ∧ Tied k X Ready Signs (if x.isOra then n else n + 1) (World.move k X u x w).2 y.1.2 y.2.1
end Refine.Helped
