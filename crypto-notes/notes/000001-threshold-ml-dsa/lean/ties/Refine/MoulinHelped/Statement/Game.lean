import Refine.MoulinHelped.Statement.Round
import Refine.MoulinHelped.Statement.Values
import Rust.MoulinHelped.Funs
import MoulinHelped.Proof.Game.Real
open Common Common.ExpandA Moulin.Proof.Box MoulinMajority MoulinHelped
/-! # The game on the code

The attacker holds the coordinator and the corrupt parties, which are fixed before the game and number at most f in each
committee (the test of the setup in Laid). It makes the public calls of the code at honest parties.
The oracles are drawn whole, each call gets fresh seeds, and parties approve each session, and signers each message. The attacker
sees each message and each complaint, and a failed protocol step as an empty message. A call that does not return is a win.
The relay turns this attacker into an attacker of the game on bytes.

The world keeps these duties of the caller. A committee is authentic: each honest party's place holds its own key, and no
corrupt place holds an honest host's key. A new party of a resharing gets the public part of a share that an honest party
stored. The caller shows the aborts Task, OutOfTurn, Malformed, OwnEntryChanged, FalseTag and Missing as silence, and each
other failed step as an empty message. The specification asks for silence there too, and no theorem takes the step to such a caller. It drops a
session whose identifier repeats one of the same party, which, on a reply that holds the party's own nonce, needs a collision of fresh nonces or of Hash. It never copies or restores
a state, and its hosts serve no committee outside the game. Strings of 2^60 bytes or more are refused. Key generation and
resharing keep within the game's caps on keys, counted at the least honest party of the committee, and on ciphertexts, at 256 for each start at one party. A
start at an honest party within these limits counts even if it opens no session. A ready batch serves six-round phases and, at a signer, four-round
phases, as the request's last byte says. The game starts six rounds by the call of the
party's role in the task. This is no duty, since the other call is refused (OneRole in Statement/Read). A failed step of a phase erases the batch, and a failed verdict keeps it.

M counts moves, each a call at one party. Reach asks for one run and 256 attempts of room for each move, so the terms for
each run are paid for each move. A cap of 2^64 attempts covers 2^56 moves, and Figured, with its cap of 2^60, is void above
2^52. A phase takes four moves for each signer, or six for each holder, beside its batch. By the measured rounds of four-round
phases, 2^56 moves are about 2^51 signatures at 3 of 5 and 2^47 at 67 of 100. There the term for runs alone is 2^-113 or more. The relay never makes the game's moves outside and refused, or a hedge with bytes. So the bounds here do not
pay for what the code shows of the words that a draw refuses. -/
noncomputable section
namespace Refine.Helped
open Rust hiding le
open Classical Finset Function Shared.Games Moulin.Proof Common MeasureTheory Aeneas.Std moulin_majority
open Moulin.Proof.Box (Ora)
open Common (Layer Nothing Sends Gains)
open scoped ENNReal
variable {G : Setup} {α β : Type} (k : Kit G)

/-! ## Tables -/
abbrev Point := Ora ⊕ Fun
abbrev Point.Ans : Point → Type | .inl z => z.Ans | .inr f => f.Ans
abbrev Drawn := (z : Point) → z.Ans
def Point.dist : (z : Point) → PMF z.Ans | .inl z => z.law | .inr f => f.law
instance (z : Point) : MeasurableSpace z.Ans := ⊤
def Drawn.dist : Measure Drawn := Measure.infinitePi fun z => (Point.dist z).toMeasure
/-- The bytes of the tables that the game on bytes does not draw. The claims hold for each choice of them. -/
structure Rest where
  (hx : Bytes → ℕ → Fin 256) (ux : Spot → Full) (x128 : Bytes → ℕ → Fin 256) (more : Fun → ℕ → Fin 256)
def Tables.of (r : Rest) (d : Drawn) : Tables := ⟨fun f => d (.inr f), fun z => d (.inl z), k.K, r.hx, r.ux, r.x128, r.more⟩

/-! ## Moves, and what all can see of them -/
/-- committee registers the bytes of committee ρ, start gives party j a task, reply and stop move session c, and sign asks
the ready batch c for an online phase of the kind that the request names. -/
inductive Call (G : Setup)
  | ora (z : Ora) | fn (f : Fun) | committee (ρ : ℕ) (y : Bytes) | start (j : Party G) (task : Bytes) | reply (c : ℕ) (y : Bytes)
  | stop (c : ℕ) | sign (c : ℕ) (request : Bytes)
abbrev Call.Reply : Call G → Type | .ora z => z.Ans | .fn f => f.Ans | _ => Option Bytes
def Call.isOra : Call G → Bool | .ora _ | .fn _ => true | _ => false
abbrev Adversary (G : Setup) (α : Type) := (Party G → Bytes) → Prog (Call G) Call.Reply α
/-- Part n of an encoded string. The parts of a task are the version, the kind, the count of attempts, the hash of the
committee, the set S, the name of the sharing (empty in key generation, whose task ends there), and then the hash of the new committee, or the signers and in a packed batch the
packing, and the hash of the key. -/
def part (y : Bytes) (n : ℕ) : Bytes := ((decodeParts y).getD []).getD n []
def Keying (task : Bytes) : Prop := part task 1 = [1] ∨ part task 1 = [3]
/-- A start of key generation at the least honest party of its committee. -/
def Leads (j : Party G) (task : Bytes) : Prop := part task 1 = [1] ∧ (G.members (G.committee j) \ G.corrupt).min = some j
/-- The starts of key generation and resharing so far, and those that count a key. Each start is charged 256 ciphertexts against the cap k.m, also if the code
refuses it, where the game on bytes counts those that it makes to honest hosts. -/
structure Count where (keying led : ℕ := 0)
def Count.Admits (n : Count) (j : Party G) (task : Bytes) : Prop :=
  j ∉ G.corrupt ∧ task.length < 2 ^ 60 ∧ (Keying task → 256 * (n.keying + 1) ≤ k.m) ∧ (Leads j task → n.led < G.maxKeys)
def Count.after (n : Count) (j : Party G) (task : Bytes) : Count :=
  ⟨n.keying + if Keying task then 1 else 0, n.led + if Leads j task then 1 else 0⟩
/-- The input of the hash that gives the session identifier: the parts of the task and the nonces of the first reply. -/
def sessionInput (task y : Bytes) : Bytes := let common := (unframe y).1
  encode (label "rid" :: (decodeParts task).getD [] ++ (List.range (common.length / 64)).map fun i => (common.drop (64 * i)).take 64)

/-! ## The code's world -/
/-- A stored share, with the session that generated its key, the place of its first ancestor among the shares, and the
session that made it. -/
structure Owned (G : Setup) where (party : Party G) (share : committee.Share) (origin : Bytes) (root : ℕ) (made : Bytes)
/-- The state of a session. confirm calls wait for the last echo on the share at place n, counted from the oldest. -/
inductive Stands
  | key (s : moulin_helped.keygen.KeyGen) | move (s : moulin_helped.reshare.Reshare) | batch (s : moulin_helped.deposit.Prepare)
  | confirmKey (s : moulin_helped.keygen.KeyGen) (n : ℕ) | confirmMove (s : moulin_helped.reshare.Reshare) (n : ℕ)
  | ready (b : moulin_helped.deposit.Ready) | signs (c : ℕ) (s : moulin_helped.deposit.Long) | briefs (c : ℕ) (s : moulin_helped.short.Short) | ended
/-- A session: its party, its task, the share that it started on, and its identifier once the first reply has come. -/
structure Session (G : Setup) where
  (party : Party G) (task : Bytes) (base : Option (Owned G)) (stands : Stands) (id : Option Bytes := none)
/-- Shares stand newest first. signed lists the batch and the request of each online phase, and reported the places of
the shares whose last echo passed. -/
structure World (G : Setup) where
  (seeds : Party G → Dig) (committees : List (ℕ × Bytes × committee.Committee) := []) (sessions : List (Session G) := [])
  (shares : List (Owned G) := []) (signed : List (Session G × Bytes) := []) (reported : List ℕ := []) (count : Count := {})
  (broke : Bool := false)
def slice (y : Bytes) : Slice U8 := .from ((unbytes y).take Usize.max) (by rw [List.length_take]; exact Nat.min_le_left ..)
/-- What the attacker sees of an abort. -/
def heard : Abort → Option Bytes
  | .Complaint i => some [_root_.Rust.byte i] | .Task | .OutOfTurn | .Malformed | .OwnEntryChanged | .FalseTag | .Missing => none | _ => some []
namespace World
variable (X : Tables) (w : World G)
/-- The world goes on with the value of a call, or breaks if the call does not return. -/
def after (r : Result β) (f : β → Option Bytes × World G) : Option Bytes × World G :=
  if h : ∃ x, r = .ok x then f h.choose else (none, { w with broke := true })
def put (c : ℕ) (e : Session G) (s : Stands) : World G := { w with sessions := w.sessions.set c { e with stands := s } }
def named (y : Bytes) := w.committees.find? fun x => List.ofFn (X.hashOf "cohort" [x.2.1]) = y
/-- The test of a committee is that of the game on bytes. -/
def register (ρ : ℕ) (y : Bytes) : Option Bytes × World G :=
  if Formed (G.threshold ρ) #(G.members ρ) (G.f ρ) y ∧ (∀ x ∈ w.committees, x.1 ≠ ρ ∧ x.2.1 ≠ y) ∧ (G.members ρ).Nonempty ∧
      ∀ j ∈ G.members ρ, let own (i : Party G) := (k.K.gen (w.seeds (k.host i))).1
        if j ∈ G.corrupt then ∀ i, keyIn y j ≠ own i else keyIn y j = own j then
    w.after (moulin_helped.committee.read (slice y)) fun
      | some c => (some [], { w with committees := (ρ, y, c) :: w.committees }) | none => (none, w)
  else (none, w)
/-- The first call. The caller finds the committee and the share that the task names. -/
def start (j : Party G) (task : Bytes) (u : Fin 2 → Array U8 64#usize) : Option Bytes × World G := letI := X.ext
  let kem := arr 64#usize (w.seeds (k.host j)); let seeds := Array.make 2#usize [u 0, u 1]
  let opens {σ : Type} (base : Option (Owned G)) (f : σ → Stands) (r : Result (core.result.Result (σ × alloc.vec.Vec U8) Abort)) :=
    w.after r fun | .Ok (s, m) => (some (bytes m.val), { w with sessions := w.sessions ++ [⟨j, task, base, f s, none⟩] }) | .Err a => (heard a, w)
  match w.named X (part task 3) with
  | none => (none, w)
  | some (ρ, _, c) =>
    let held := w.shares.find? fun x => bytes x.share.public.name.val = part task 5 ∧ G.committee x.party = ρ ∧ (G.committee j = ρ → x.party = j)
    if part task 1 = [1] then if G.committee j = ρ then opens none .key (moulin_helped.keygen.KeyGen.start c kem (slice task) seeds) else (none, w)
    else match held, w.named X (part task 6) with
      | none, _ => (none, w)
      | some x, to' => if part task 1 ≠ [3] then
          if G.committee j = ρ then opens held .batch (moulin_helped.deposit.Prepare.start x.share (slice task) (u 0)) else (none, w)
        else match to' with
          | none => (none, w)
          | some (ρ', _, c') => if ρ' = ρ then (none, w) else
            if G.committee j = ρ then opens held .move (moulin_helped.reshare.Reshare.give x.share c' kem (slice task) seeds)
            else if G.committee j = ρ' then opens held .move (moulin_helped.reshare.Reshare.take x.share.public c' kem (slice task) seeds)
            else (none, w)
/-- A new share from the session id. Key generation starts a line of shares, and resharing goes on with one. -/
def store (e : Session G) (id : Bytes) (s : committee.Share) : World G :=
  { w with shares := ⟨e.party, s, e.base.elim id (·.origin), e.base.elim w.shares.length (·.root), id⟩ :: w.shares }
/-- The call that takes a reply in the session e, number c, with the identifier id. -/
def round (c : ℕ) (e : Session G) (id y : Bytes) (u : Array U8 64#usize) : Option Bytes × World G := letI := X.ext
  let rounds {σ τ : Type} (f : σ → Stands) (done : σ → τ → World G) (r : Result (core.result.Result (moulin_majority.Step τ) Abort × σ)) :=
    w.after r fun | (.Ok (.Send m), s) => (some (bytes m.val), w.put c e (f s)) | (.Ok (.Done x m), s) => (some (bytes m.val), done s x)
                  | (.Err a, s) => (heard a, w.put c e (f s))
  -- A round of a phase also gives the ready batch of session b back, erased after a failed step.
  let waves {σ τ : Type} (f : σ → Stands) (e' : Session G) (r : Result (core.result.Result (moulin_majority.Step τ) Abort × σ × moulin_helped.deposit.Ready)) :=
    w.after r fun (x, s, b') => let b := match e.stands with | .signs b _ | .briefs b _ => b | _ => c
      let w' := { w with sessions := w.sessions.set b { e' with stands := .ready b' } }
      match x with
      | .Ok (.Send m) => (some (bytes m.val), w'.put c e (f s)) | .Ok (.Done _ m) => (some (bytes m.val), w'.put c e .ended)
      | .Err a => (heard a, w'.put c e (f s))
  let confirms (n : ℕ) (r : Result (core.result.Result Unit Abort)) := w.after r fun
    | .Ok _ => (some [], { w.put c e .ended with reported := n :: w.reported }) | .Err a => (heard a, w.put c e .ended)
  match e.stands with
  | .key s => rounds .key (fun s x => (w.store e id x).put c e (.confirmKey s w.shares.length)) (moulin_helped.keygen.KeyGen.round s (slice y) u)
  | .move s => rounds .move (fun s x => x.elim (w.put c e (.move s)) fun x => (w.store e id x).put c e (.confirmMove s w.shares.length))
      (moulin_helped.reshare.Reshare.round s (slice y))
  | .batch s => rounds .batch (fun s b => w.put c e (b.elim (.batch s) .ready))
      (moulin_helped.deposit.Prepare.round s (slice y))
  | .confirmKey s n => confirms n (moulin_helped.keygen.KeyGen.confirm s (slice y))
  | .confirmMove s n => confirms n (moulin_helped.reshare.Reshare.confirm s (slice y))
  | .signs b s => match w.sessions[b]? with
    | some e'@{ stands := .ready b', .. } => waves (fun s => .signs b s) e' (moulin_helped.deposit.Long.round s b' (slice y))
    | _ => (none, w)
  | .briefs b s => match w.sessions[b]? with
    | some e'@{ stands := .ready b', .. } => waves (fun s => .briefs b s) e' (moulin_helped.short.Short.round s b' (slice y))
    | _ => (none, w)
  | _ => (none, w)
/-- The first reply fixes the identifier. The caller drops a session whose identifier repeats one of the same party. -/
def reply (c : ℕ) (y : Bytes) (u : Array U8 64#usize) : Option Bytes × World G :=
  match w.sessions[c]? with
  | none => (none, w)
  | some e => let id := e.id.getD (List.ofFn (X.call (.hash (sessionInput e.task y))))
    if e.id = none ∧ ∃ e' ∈ w.sessions, e'.party = e.party ∧ e'.id = some id then (none, w.put c e .ended) else
    let r := w.round X c e id y u
    (r.1, if r.1.isSome then { r.2 with sessions := r.2.sessions.modify c ({ · with id := some id }) } else r.2)
/-- The request to end a session. A batch may disclose, a ready batch stays, and any other session is dropped. -/
def stop (c : ℕ) : Option Bytes × World G := letI := X.ext
  match w.sessions[c]? with
  | none => (none, w)
  | some e => match e.stands with
    | .batch s => w.after (moulin_helped.deposit.Prepare.disclose s) fun m =>
        (m.map (bytes ·.val), w.put c e .ended)
    | .ready _ => (none, w)
    | _ => (none, w.put c e .ended)
/-- The signers of a batch, which its task names. -/
def keepers (e : Session G) : Finset (Party G) :=
  (G.members (G.committee e.party)).filter fun i => (part e.task 6).tail.contains (.ofNat 256 (G.point i))
/-- An online phase: four rounds where the request names kind 1, and else six, which the caller starts by the call of its role. -/
def sign (c : ℕ) (request : Bytes) : Option Bytes × World G := letI := X.ext
  let opens {σ : Type} (e : Session G) (f : σ → Stands) (r : Result (core.result.Result (σ × alloc.vec.Vec U8) Abort × moulin_helped.deposit.Ready)) :=
    w.after r fun
    | (.Ok (s, m), b') => (some (bytes m.val), { w.put c e (.ready b') with
        sessions := (w.put c e (.ready b')).sessions ++ [{ e with stands := f s }], signed := (e, request) :: w.signed })
    | (.Err a, b') => (heard a, w.put c e (.ready b'))
  match w.sessions[c]? with
  | some e@{ stands := .ready b, .. } => if part request 3 = [1]
      then opens e (.briefs c) (moulin_helped.deposit.Ready.sign_short b (slice request) (slice (part request 2)))
      else opens e (.signs c) ((if decide (e.party ∈ keepers e) then moulin_helped.deposit.Ready.sign_long else moulin_helped.deposit.Ready.help_long)
        b (slice request) (slice (part request 2)))
  | _ => (none, w)
def move (u : Fin 2 → Fin 64 → Fin 256) : (x : Call G) → World G → x.Reply × World G
  | .ora z, w => (X.ora z, w)
  | .fn f, w => (X.call f, w)
  | .committee ρ y, w => w.register k ρ y
  | .start j task, w => if w.count.Admits k j task then
      { w with count := w.count.after j task }.start k X j task fun i => arr _ (u i) else (none, w)
  | .reply c y, w => if y.length < 2 ^ 60 then w.reply X c y (arr _ (u 0)) else (none, w)
  | .stop c, w => w.stop X c
  | .sign c request, w => if request.length < 2 ^ 60 then w.sign X c request else (none, w)

/-! ## Wins -/
/-- The share x reads as the points v of the key. -/
def Reads (x : Owned G) (key : KeyInfo) (v : Vals) : Prop := ∃ y s, ShareIs X x.share x.party key y s ∧ s.share = v
/-- The verifier accepts under the key of a stored share, and no online phase on a key of the same origin, started by
each honest signer of its batch, has this message (or this mu). A start counts by its party and request, so at two tasks with one
identifier a start as a helper counts too. Or the attacker names the key, or the points of a stored share. -/
def Won (onMu : Bool) : Win → Prop
  | .forged no m σ => ∃ x ∈ w.shares[no]?, ∃ key v, Reads X x key v ∧ let pk (key : KeyInfo) := key.pk (X.ora (.a key.rho))
      let mu (key : KeyInfo) (m : Bytes) := Common.fixed X.ora (digest MoulinHelped.hash (pk key) m)
      Common.fixed X.ora (verify MoulinHelped.hash (pk key) m σ) = PMF.pure True ∧ ∀ e ∈ w.signed, ∀ z ∈ e.1.base, z.origin = x.origin →
        (∀ j ∈ keepers e.1 \ G.corrupt, ∃ e' ∈ w.signed, e'.1.party = j ∧ e'.2 = e.2) →
        if onMu then ∀ key' v', Reads X z key' v' → mu key' (part e.2 2) ≠ mu key m else part e.2 2 ≠ m
  | .key no s => ∃ x ∈ w.shares[no]?, ∃ key v, Reads X x key v ∧ Finds (X.ora (.a key.rho)) key.t s
  | .shareModP no p => ∃ x ∈ w.shares[no]?, ∃ key v, Reads X x key v ∧ p = both fun i => (v i).1
  | .shareModQ no p => ∃ x ∈ w.shares[no]?, ∃ key v, Reads X x key v ∧ ∀ i, p i = (v i).2
/-- For some line of shares, which starts at one party's first share, no one key fits all its reported shares. A key fits
a share if it lies in range, passes the key test and has the image t, and if the share and those that its session made at
the other honest parties of the committee lie on polynomials of degree f through the key, with tags that hold under the
shared tag key. -/
def Broken (_ : Unit) : Prop := ∃ root, ¬ ∃ s : Pair, ∀ n ∈ w.reported, ∀ x ∈ w.shares.reverse[n]?, x.root = root →
  ∃ key v, Reads X x key v ∧ let r := (G.params key.committee).row
    InRange s ∧ Passes r s ∧ Common.image (X.ora (.a key.rho)) s = key.t ∧ ∃ c, cut (2944, 1280) (c 0) = keyAndGram r s ∧
      byCoef (369, 81) (fun b => shareBlock (c 0) b * tagKey (c 0) - tagAt (c 0) b) = 0 ∧ v = curve (G.f key.committee) c (G.point x.party) ∧
      ∀ j ∈ G.members key.committee \ G.corrupt, ∃ z ∈ w.shares, z.party = j ∧ z.made = x.made ∧ Reads X z key (curve (G.f key.committee) c (G.point j))
end World

/-! ## The chance of a win -/
def distOn {Q σ : Type} {R : Q → Type} (ans : (x : Q) → σ → PMF (R x × σ)) : Prog Q R α → σ → PMF (α × σ)
  | .ret a, s => PMF.pure (a, s)
  | .draw p f, s => p.bind fun b => distOn ans (f b) s
  | .ask x f, s => (ans x s).bind fun r => distOn ans (f r.1) r.2
def play (X : Tables) (A : Adversary G α) : PMF (α × World G) := (PMF.uniformOfFintype (Party G → Dig)).bind fun s =>
  distOn (fun x w => (PMF.uniformOfFintype (Fin 2 → Fin 64 → Fin 256)).map fun u => World.move k X u x w)
    (A fun j => (k.K.gen (s j)).1) { seeds := s }
/-- The mean over the tables, taken from above, so that it needs no premise on measurability. -/
def upper (f : Drawn → ℝ≥0∞) : ℝ := (⨅ (u) (_ : Measurable u) (_ : f ≤ u), ∫⁻ d, u d ∂Drawn.dist).toReal
def chance (r : Rest) (win : Tables → World G → α → Prop) (A : Adversary G α) : ℝ :=
  upper fun d => (play k (Tables.of k r d) A).toOuterMeasure {e | e.2.broke ∨ win (Tables.of k r d) e.2 e.1}

/-! ## The relay -/
/-- What the relay keeps of a session: its party and task, the place of the session that started it or its batch, the count
of replies, its identifier, the request of a phase, and whether the relay has dropped it. -/
structure Seen (G : Setup) where
  (party : Party G) (task : Bytes) (online : Bool) (root : ℕ) (replies : ℕ := 0) (id : Option Bytes := none) (request : Bytes := [])
  (dropped : Bool := false)
/-- The holders of a batch: the set that its task names, or in a packed batch the signers and then the first others. -/
def holdersOf (j : Party G) (task : Bytes) : Finset (Party G) :=
  let named (n : ℕ) := (G.members (G.committee j)).filter fun i => (part task n).tail.contains (.ofNat 256 (G.point i))
  if part task 1 = [4] then named 6 ∪ (((named 4 \ named 6).sort (· ≤ ·)).take (((part task 7).getD 1 0).val - #(named 6))).toFinset
  else named 4
/-- The entries that reply n of a six-round phase lists, for n = 3 mod q and for n = 5 mod P, lie on curves of degree f. -/
def Seen.Fits (e : Seen G) (n : ℕ) (common : Bytes) : Prop := let S := holdersOf e.party e.task
  (n = 3 ∨ n = 5) ∧ ∃ count, let x : Form := [(n = 3, count)]; common.length = #S * x.size ∧
    (fit G.point S (G.f (G.committee e.party)) fun j => MoulinHelped.unpack x ((common.drop (x.size * (S.sort (· ≤ ·)).idxOf j)).take x.size)).isSome
/-- The relay's record after the phase e, number c, has answered m. The phase ends with its last message, or with no attempt
left. Any other end is a failed step, which erases the batch. -/
def Seen.answered (e : Seen G) (c : ℕ) (common : Bytes) (m : Option Bytes) (l : List (Seen G)) : List (Seen G) :=
  let n := e.replies + 1; let brief := part e.request 3 = [1]
  if m.any (1 < ·.length) then l.set c { e with replies := n, dropped := n = if brief then 3 else 5 }
  else if m = some [] ∧ (brief ∨ e.Fits n common) then l.set c { e with dropped := true }
  else l.map fun r => if r.root = e.root then { r with dropped := true } else r
/-- The relay passes each call on, except those that the world or the code refuses at once (an empty committee, a corrupt party, a cap, a length, a reply to no
session, a repeated identifier, a message that starts with 255) and those on a session that it dropped. It sets the count of the seeds, cuts a reply in two,
drops the byte that the game
shows on a false tag in key generation and resharing, drops a batch whose audit draw finds no byte, drops a phase that has
ended, and drops an erased batch with its phases. -/
def relayed : (x : Call G) → Count × List (Seen G) → Prog (ByteMove G) ByteMove.Reply (x.Reply × Count × List (Seen G))
  | .ora z, s => (·, s) <$> call (ByteMove.ora z)
  | .fn f, s => (·, s) <$> call (ByteMove.fn f)
  | .committee ρ y, s => if (G.members ρ).Nonempty then (·, s) <$> call (ByteMove.committee ρ y) else pure (none, s)
  | .start j task, (n, l) => if n.Admits k j task then do
      let _ ← call (ByteMove.hedge (G := G) [] (if Keying task then 0 else 2)); let m ← call (ByteMove.start j task)
      pure (m, n.after j task, if m.isSome then l ++ [{ party := j, task := task, online := false, root := l.length }] else l)
    else pure (none, n, l)
  | .reply c y, (n, l) => match l[c]? with
    | some e => if y.length < 2 ^ 60 ∧ ¬ e.dropped then do
        let id ← e.id.elim (List.ofFn <$> call (ByteMove.fn (G := G) (.hash (sessionInput e.task y)))) pure
        if e.id = none ∧ ∃ e' ∈ l, e'.party = e.party ∧ e'.id = some id then return (none, n, l.set c { e with dropped := true })
        let common := (unframe y).1; let attempts := ((part e.task 2).headD 0).val
        let audits := if part e.task 1 = [4] then max 4 (attempts / 4) else attempts
        let stream : Prog (ByteMove G) ByteMove.Reply MoulinHelped.Stream := call (ByteMove.fn (.g (label "audit") (encode [id, common.drop (common.length - 64)])))
        let served ← (if e.replies = 2 ∧ ¬ e.online ∧ ¬ Keying e.task then
          (fun a => decide (Served a audits (attempts + audits) 0)) <$> stream else pure true)
        let _ ← call (ByteMove.hedge (G := G) [] 3); let m ← call (ByteMove.reply (G := G) c common (unframe y).2)
        let one := m.any (·.length = 1)
        let shown := if Keying e.task ∧ one then none else if ¬ served ∧ ¬ one then m.map fun _ => [] else m
        pure (shown, n, if e.online then e.answered c common m l else
          if shown.isSome then l.set c { e with replies := e.replies + 1, id := id, dropped := !served } else l)
      else pure (none, n, l)
    | none => pure (none, n, l)
  | .stop c, (n, l) => if l[c]?.any (·.dropped) then pure (none, n, l) else
      (·, n, l.modify c fun e => { e with dropped := e.online }) <$> call (ByteMove.abort (G := G) c)
  | .sign c request, (n, l) => if request.length < 2 ^ 60 ∧ ¬ l[c]?.any (·.dropped) ∧ (part request 2).take 1 ≠ [255] then do
      let _ ← call (ByteMove.hedge (G := G) [] 3); let m ← call (ByteMove.sign (G := G) c request)
      pure (m, n, if m.isSome then l ++ (l[c]?.map ({ · with online := true, replies := 0, request := request })).toList else l)
    else pure (none, n, l)
def relay (α : Type) : Layer (Party G → Bytes) (Call.Reply (G := G)) α (Party G → Bytes) (ByteMove.Reply (G := G)) α where
  σ := Count × List (Seen G)
  Z := Empty
  V := Nothing
  ν _ := pure ()
  first pk := pure (pk, {}, [])
  host x s := (relayed k x s).via fun y => call (Sum.inl y)
  last a _ := pure a

/-! ## The claims -/
/-- With M moves no other cap of the game binds. -/
def Reach (G : Setup) (M : ℕ) : Prop := M ≤ G.maxRuns ∧ M ≤ G.maxBatches ∧ M ≤ G.maxReshares ∧ 256 * M ≤ G.maxAttempts
/-- A win on the code is no likelier than the event last in the game on bytes. -/
def Carried (win : Tables → World G → α → Prop) (last : α → State G → Box.X Bool) : Prop :=
  ∀ (r : Rest) (A : Adversary G α) M, Reach G M → Sends Call.isOra A M → chance k r win A ≤ (onBytes k last).chance ((relay k α).run A)
def Transfer : Prop := System.Platform.numBits = 64 → ∀ (G : Setup) (k : Kit G), k.Ok → Laid G → Sized k.K →
  (∀ b, Carried k (fun X w => w.Won X b) (adversaryWins b)) ∧ Carried k (fun X w => w.Broken X) inconsistent
/-- The claim holds against each attacker with at most M moves: by its gains, with n calls of the oracles, or quantum.
The relay adds at most 2 M calls. -/
def Facing (claim : Gains → ℕ → Adversary G α → Prop) : Prop :=
  (∀ A (v : Gains) M, Reach G M → v.Bounds Call.isOra A → Sends Call.isOra A M → claim (v.under id (2 * M)) M A) ∧
  (∀ A n M, Reach G M → (∀ i, Law.Calls Call.isOra (A i) n) → Sends Call.isOra A M → claim (Gains.counted (n + 2 * M)) M A) ∧
  ∀ (A : Quantum.Attacker (Party G → Bytes) (Call G) Call.Reply α) n d h M, Reach G M → A.Caps Call.isOra 1 n d h →
    Sends Call.isOra A.shadow M → claim ((Gains.quantum n d h).under id (2 * M)) M A.shadow
/-- A win on the code is no likelier than the win of the relay's attacker, which is close to x plus the terms of ML-KEM. -/
def Within (r : Rest) (win : Tables → World G → α → Prop) (last : α → State G → Box.X Bool) (v : Gains) (M : ℕ)
    (A : Adversary G α) (x : ℝ) : Prop := let B := (relay k α).run A
  chance k r win A ≤ (onBytes k last).chance B ∧ Close (k := k) last v (2 * M) B x
/-- The same with the figure of the game on bytes, where x is the price of quantum calls. -/
def Figured (r : Rest) (M : ℕ) (A : Adversary G Win) (x : ℝ) : Prop := let B := (relay k Win).run A
  (∀ b, chance k r (fun X w => w.Won X b) A ≤ (onBytes k (adversaryWins b)).chance B) ∧ Sends ByteMove.isOra B (2 * M) ∧ ConcreteAt k B (2 * M) x
/-- The bounds of the game on bytes hold on the code: unforgeability and secrecy, key consistency, and the figure. -/
def Bounded : Prop := System.Platform.numBits = 64 → ∀ (G : Setup) (k : Kit G) (r : Rest), k.Ok → Laid G → Sized k.K →
  (∀ a : ℝ, 1 < a → a ≤ 2 ^ 16 → Facing fun v M A =>
    let u := ((v.under (2 * ·) (2 ^ 3 * (2 * M + 2))).under id 0).under (max · 1) 0; let N := 2 ^ 30 * (2 * M + 2) + 2
    let x := checkError G + samplerFactor G * Reduction.bound G.caps Chain.law21 a (u.under id (1024 * N)) (32 * N)
      ((simulator G).run (MoulinHelped.reduced (k := k) ((relay k Win).run A)))
    Within k r (fun X w => w.Won X true) (adversaryWins true) v M A x ∧
      Within k r (fun X w => w.Won X false) (adversaryWins false) v M A (x + u.collide 1 (1024 * N) (1 / 2 ^ 512))) ∧
  (Facing fun v M A => Within k r (fun X w => w.Broken X) inconsistent v M A (checkError G + G.maxKeys / 2 ^ 146)) ∧
  ∀ M, Reach G M →
    (∀ (A : Quantum.Attacker (Party G → Bytes) (Call G) Call.Reply Win) (n d h : ℕ), A.Caps Call.isOra 1 n d h → n ≤ 2 ^ 180 →
      d ≤ 2 ^ 32 → h + 2 * M ≤ 2 ^ 180 → Sends Call.isOra A.shadow M → Figured k r M A.shadow (1 / 2 ^ 19)) ∧
    ∀ A n, (∀ i, Law.Calls Call.isOra (A i) n) → n + 2 * M ≤ 2 ^ 180 → Sends Call.isOra A M → Figured k r M A 0
end Refine.Helped
