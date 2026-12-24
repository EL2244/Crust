import Block.Statement.Messages
import Common.Channels.Statement.Board
/-! # Unaided Moulin with one block in a session, as a threshold signature scheme

This is the protocol after the final check of preprocessing, as a scheme of the game `Common.Threshold`, for any kit of
`MoulinTracked.Signer`. Each party is a machine that takes part in key generation, resharing, blocks and online attempts. The adversary is
the network and the coordinator, and it corrupts fewer than `T` parties of each committee before the game. It differs from
`MoulinUnaided.Statement.Scheme` in the block, its coin and the one parameter set. All blocks have the kit's set, whatever the number of signers.
The specification fixes the set by the key set of the committee, which a key keeps: key set 5 serves up to 40 signers, and 6 up to 128.

*Ideal.*
* Preprocessing is the resource of `Prep`.
* The coin is a trusted uniform draw. Once an honest party that stores a share of the key has joined a session, the resource
  draws the session's coin for the first caller that asks, shows it to all, and only then lets the adversary name the shares of
  that session's block. Each drawn coin counts against the cap on blocks, whether or not its block is named, made or used.
* Channels are the board of `Common.Channels`: it shows the sum of the honest messages once all honest parties of `S` have sent
  under one view, and it shows a check value only after the corrupt part is fixed.

*More than the protocol gives the adversary.* It sees a coin once one honest party has joined, where the protocol waits for
all honest parties of `S`, and it names the task of the session, with its signers, after it has seen the coin. The party that
joined need not be a signer, and signers load a block that they did not join. All attempts of a block are live, where the
protocol voids some. The adversary reads a sum as soon as it is complete, it runs each attempt on its own, and it knows all
shares of the honest parties other than `i₀`. A party does not look for its own entry in a list, and it waits where a check
fails, so that more runs go on.

*Less.*
* The resource refuses a coin past the cap on blocks. No party keeps this cap, the coordinator can fill it with spoiled
  sessions, and nothing is claimed past it.
* A session that no honest party has joined gets no coin, since a toss among corrupt parties alone serves no honest party.
* The resource names one key generation, and a request names one attempt.
* The resource refuses a session on a committee with `T` corrupt parties or more. No claim covers a key that moves to such a
  committee, but runs in which such a committee deals false shares to honest parties are not modelled.
* Restarts, erasure, copied runs and sources that repeat (under which a piece of the coin can open early), long-term keys, the
  hashes that bind derived values, the byte of the key set, the key file and the centred row are left out. -/
noncomputable section
namespace Block
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row)
variable [kit : Kit]

/-! ## Replies and places -/
/-- The replies of the coordinator. `committed` and `go` end the two rounds of a check, `listed` ends the last check with the
receivers' lists, and `view` brings a new party the replies that the old parties got. `last` brings an honest coordinator
the public part of the nonce and the sums of rounds 1 and 4. -/
inductive In
  | sums (D : Auth) (a : Vec 5 Fp) (db : Fin 21 → Fp) | seed (sd : LateSeed) | opened (Xi : Fin 21 → Fp) (b : F) (t : Vec 6 Fp)
  | loaded (D : Auth) (dw : Slot → Fin 768 → Fp) | committed | go | listed (l : Fin 128 → Fin 21 → Fq)
  | W (W' : Fin 768 → Fp) | v (v' : Fp) | sum (σ' : F) | view (L : List In)
  | last (pub : Vec 5 Fp × Vec 6 Fp) (W' : Fin 768 → Fp) (Z : Vec 5 Fp)
/-- A place: the session with its task, the attempt with its message, and the replies so far, newest first. -/
structure Place where (sid : ℕ) (task : Task) (attempt : Option (Slot × Bytes)) (view : List In)
/-- Each check has its own commitments, and the new parties of a resharing watch the checks. -/
abbrev rounds : Rounds ℕ :=
  { Pl := Place, Cx := ℕ × ℕ, V := Val, D := F, ctx p := (p.sid, p.view.length),
    watchers p := p.task.receivers.elim ∅ (·.parties), N := 256 }
def Place.at (p : Place) : rounds.At := (p, p.task.S)

/-! ## Preprocessing as a resource -/
/-- The adversary names a session. An honest party fetches its part, once as a party of `S` and once as a new party. An honest
party joins a session that will make a block, and anyone asks for the coin of a session. -/
inductive Ask | name (sid : ℕ) (t : Task) (N : Named) | fetch (sid : ℕ) (t : Task) (new : Bool) | join (sid : ℕ) | coin (sid : ℕ)
abbrev Ask.Ans : Ask → Type | name .. | join _ => Unit | fetch .. => Option Fetched | coin _ => Option kit.Pub
/-- The committee has a valid size and fewer than `T` corrupt parties. -/
def Fit (bad : ℕ → Prop) (c : Committee τ) : Prop := 2 ≤ c.T ∧ c.T ≤ #c.parties ∧ #c.parties ≤ 128 ∧ #(c.parties.filter bad) < c.T
def Task.Fit (bad : ℕ → Prop) : Task → Prop
  | .keygen c => Block.Fit bad c
  | .reshare _ h S c => Block.Fit bad h.com ∧ S ⊆ h.com.parties ∧ h.com.T ≤ #S ∧ Block.Fit bad c
  | .batch _ h S _ => Block.Fit bad h.com ∧ S ⊆ h.com.parties ∧ h.com.T ≤ #S
/-- The named sessions with their counts by kind, what was drawn and fetched, the joined sessions and the coins by session. -/
structure Prep where
  (named : ℕ → Option (Task × Named)) (count : ℕ × ℕ × ℕ) (drawn : ℕ → Option (ℕ → Fetched)) (fetched : Set (ℕ × ℕ × Bool))
  (joined : Set ℕ) (coins : List (ℕ × kit.Pub))
def Prep.empty : Prep := ⟨fun _ => none, 0, fun _ => none, ∅, ∅, []⟩
def Prep.join (b : Prep) (sid : ℕ) : Prep := { b with joined := insert sid b.joined }
/-- A coin may be drawn for a joined session that has none, within the cap on blocks. -/
def Prep.Tosses (b : Prep) (Q : Caps) (sid : ℕ) : Prop := sid ∈ b.joined ∧ b.coins.lookup sid = none ∧ b.coins.length < Q.blocks
def Prep.toss (b : Prep) (sid : ℕ) (k : kit.Pub) : Prep := { b with coins := b.coins ++ [(sid, k)] }
/-- A batch holds the coin that was drawn for its session. -/
def Prep.Tossed (b : Prep) (sid : ℕ) : Task → Prop | .batch _ _ _ k => b.coins.lookup sid = some k | _ => True
/-- A batch is named only after its coin, so the cap on named batches follows from the cap on coins. -/
def Prep.name (b : Prep) (Q : Caps) (bad : ℕ → Prop) (sid : ℕ) (t : Task) (N : Named) : Prep :=
  let n := b.count + match t with | .keygen _ => (1, 0, 0) | .reshare .. => (0, 1, 0) | .batch .. => (0, 0, 1)
  if b.named sid = none ∧ t.Fit bad ∧ n ≤ (1, Q.resharings, Q.blocks) ∧ b.Tossed sid t then
    { b with named := update b.named sid (t, N), count := n } else b
/-- The named values, if honest party `i` may fetch. -/
def Prep.may (b : Prep) (bad : ℕ → Prop) (i sid : ℕ) (t : Task) (new : Bool) : Option Named := (b.named sid).bind fun x =>
  if x.1 = t ∧ ¬ bad i ∧ (i, sid, new) ∉ b.fetched ∧ (if new then ∃ c ∈ t.receivers, i ∈ c.parties else i ∈ t.S) then some x.2 else none
def Prep.give (b : Prep) (i sid : ℕ) (new : Bool) (f : ℕ → Fetched) : Prep :=
  { b with drawn := update b.drawn sid f, fetched := insert (i, sid, new) b.fetched }
/-- The answers, where `draw` gives what the honest parties of a session get, when the first of them asks, and `toss` gives a coin. -/
def Prep.answer {O σ : Type} {R : O → Type} (Q : Caps) (bad : ℕ → Prop) (draw : ℕ → Task → Named → σ → Prog O R ((ℕ → Fetched) × σ))
    (toss : ℕ → Prog O R kit.Pub) : Option ℕ → (x : Ask) → Prep × σ → Prog O R (x.Ans × Prep × σ)
  | _, .name sid t N, (b, s) => pure ((), b.name Q bad sid t N, s)
  | some i, .fetch sid t new, (b, s) => (b.may bad i sid t new).elim (pure (none, b, s)) fun N => do
      let (f, s) ← (b.drawn sid).elim (draw sid t N s) fun f => pure (f, s)
      pure (some (f i), b.give i sid new f, s)
  | none, .fetch .., z => pure (none, z)
  | c, .join sid, (b, s) => pure ((), if ∃ i ∈ c, ¬ bad i then b.join sid else b, s)
  | _, .coin sid, (b, s) => if b.Tosses Q sid then (fun k => (some k, b.toss sid k, s)) <$> toss sid
    else pure (b.coins.lookup sid, b, s)

/-! ## A party -/
/-- A stored share: the holding, and the public sums that turn the dealt points into shares. -/
structure Stored where (hold : Holding τ) (new : Bool) (D : Auth) (dq : Vec 5 ℤ)
/-- A loaded batch: its task and run, the share that it read, and the returned sums `D` and `dw`. -/
structure Loaded where (task : Task) (run old : ℕ) (hold : Holding τ) (D : Auth) (dw : Slot → Fin 768 → Fp)
/-- A run in the session `sid`, with the replies so far. -/
inductive Run
  | keying (sid : ℕ) (t : Task) (L : List In) | joining (sid : ℕ) (t : Task) (h : Holding τ) (listed : Bool)
  | batch (sid : ℕ) (t : Task) (old : ℕ) (h : Holding τ) (L : List In)
  | online (sid : ℕ) (a : Slot) (msg : Bytes) (c : Option Pick) (L : List In)
  | gathering (key : Key) (msg : Bytes)
/-- `got` holds what the party fetched, and all else is public. -/
structure Machine where
  (got : ℕ → Bool → Fetched) (stored : ℕ → Option Stored) (loaded : ℕ → Option Loaded) (spent : Set (ℕ × Slot)) (runs : ℕ → Option Run)
instance : Inhabited Fetched := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩
def Machine.init : Machine := ⟨default, fun _ => none, fun _ => none, ∅, fun _ => none⟩
abbrev Party := Prog ((Oracle ⊕ Ask) ⊕ Act rounds Val F) (Two (Two Oracle.Answer Ask.Ans) (Act.Ans rounds))
def ora (z : Oracle) : Party z.Answer := .ask (.inl (.inl z)) .ret
def act (x : Act rounds Val F) : Party x.Ans := .ask (.inr x) .ret
def Task.old : Task → Option ℕ | .reshare o .. | .batch o .. => some o | .keygen _ => none
/-- The weight of party `i` on the stored share that the task reads. -/
def Task.weight (K : Type) [_root_.Field K] (i : ℕ) : Task → K
  | .reshare _ h S _ | .batch _ h S _ => lagrange K h.com.parties S i
  | .keygen _ => 0
/-- The least party of `S` adds public constants. -/
def Task.first (t : Task) (i : ℕ) : Bool := ∀ j ∈ t.S, i ≤ j
/-- The padded share of a nonce without the public part, and its lift. -/
def Fetched.nonce (me : Fetched) (first : Bool) (a : Slot) : Vec 5 Fp × Vec 6 Fp :=
  (fun j => (me.batch.2.2 a).2.1 (.inl (.inl j)), fun j => (me.batch.2.2 a).2.1 (.inl (.inr j))) - (if first then me.pub a else 0) +
    me.pads.1 a
def Fetched.lifted (me : Fetched) (first : Bool) (a : Slot) : Vec 5 Fq × Vec 6 Fq :=
  (liftVec kit.size.lift₁ (me.nonce first a).1 (me.dithers a).1, liftVec kit.size.lift₂ (me.nonce first a).2 (me.dithers a).2)
def Fetched.attempt (me : Fetched) (first : Bool) (A : Mat) (a : Slot) : Attempt :=
  ⟨(me.batch.2.2 a).1, (me.batch.2.2 a).2.1, (me.batch.2.2 a).2.2, (me.lifted first a).1, pubDigits A (me.pub a)⟩
/-- The public part `⟨cw_l, s₁(d)⟩ - db_l` of `Ξ_l`. -/
def shift (g : Weights) (D : Auth) (db : Fin 21 → Fp) (l : Fin 21) : Fp := ∑ k, cw g l k * D.1.s1 k - db l
/-- The listed points, with `Ξ_l - ⟨cw_l, dq⟩` at 0, lie on polynomials of degree below the threshold. -/
def Conforms (c : Committee τ) (g : Weights) (Xi : Fin 21 → Fp) (dq : Vec 5 ℤ) (l : Fin 128 → Fin 21 → Fq) : Prop := ∀ j, ∃ f : Polynomial Fq,
  f.degree < c.T ∧ f.eval 0 = ((Xi j).valMinAbs - weigh g dq j : ℤ) ∧ ∀ i ∈ c.parties, f.eval (rank c.parties i : Fq) = l (.ofNat _ (rank c.parties i - 1)) j

namespace Machine
variable (i n : ℕ) (m : Machine)
/-- The shares `sh_i` and `sq_i` that the session `o` wrote. -/
def sh (o : ℕ) : Auth := (m.stored o).elim 0 fun x => (m.got o x.new).dealt.1 + x.D
def sq (o : ℕ) : Vec 5 Fq := (m.stored o).elim 0 fun x => (m.got o x.new).dealt.2.1 + modq x.dq
def set (r : Option Run) : Machine := { m with runs := update m.runs n r }
def fetch (sid : ℕ) (t : Task) (new : Bool) : Party (Option Machine) := .ask (.inl (.inr (.fetch sid t new))) fun r =>
  .ret (r.map fun f => { m with got := update m.got sid (update (m.got sid) new f) })
def enter (sid : ℕ) : Party Unit := .ask (.inl (.inr (.join sid))) .ret
/-- A step shows the values that a receiver lists, with their session and seed. -/
abbrev Result := Party ((Option (ℕ × LateSeed × (Fin 21 → Fq)) × List (Note τ)) × Machine)
def quiet : Result := pure ((none, []), m)
/-- Goes on with `k` if the board answers yes, and waits if not. -/
def given (x : Party Prop) (k : Result) : Result := do if ← x then k else m.quiet
def store (sid : ℕ) (x : Stored) : Machine := { m.set n none with stored := update m.stored sid x }

/-- A party of `S` in key generation or resharing, on the view `L` that the reply makes. An old party of a resharing ends once it
learns that the last check passed, which on real messages is what lets the new parties learn it. -/
def keying (sid : ℕ) (t : Task) (L : List In) : Result :=
  let me := m.got sid false; let gen : Bool := t matches .keygen _
  let at' (L : List In) := Place.at ⟨sid, t, none, L⟩; let next := m.set n (Run.keying sid t L)
  match L with
  | [] => do act (.send (at' L) (me.keying.first gen me.wide (t.weight Fp i • m.sh (t.old.getD 0)))); next.quiet
  | [.sums ..] => do act (.send (at' L) me.keying.seed); next.quiet
  | [.seed sd, .sums D _ _] => do act (.commit (at' L) (me.keying.seedCheck gen sd D)); next.quiet
  | .committed :: L => m.given (act (.release (at' L))) next.quiet
  | [.go, .committed, .seed sd, .sums D a db] => m.given (act (.passes (at' [.seed sd, .sums D a db]))) do
    let g ← ora (.weights (label sid) sd)
    act (.send (at' L) (me.keying.opened gen g (← ora (.expandA sd.rho)) +
      if t.first i then Field.opened.of (fun ι => group (shift g (if gen then 0 else D) db) ι, 0) else 0))
    pure ((if gen then some (sid, sd, listing g me.dealt.2) else none, []), next)
  | [.opened Xi b t', .go, _, .seed sd, .sums D _ db] => do
    let g ← ora (.weights (label sid) sd)
    act (.commit (at' L) (me.keying.openedCheck gen g (← ora (.expandA sd.rho)) (Xi - shift g (if gen then 0 else D) db) b t'))
    next.quiet
  | [.listed l, .committed, .opened Xi b t', x, y, .seed sd, .sums D a db] => match t with
    | .keygen c => m.given (act (.passes (at' [.opened Xi b t', x, y, .seed sd, .sums D a db]))) do
      if Accepted b t' ∧ Conforms c (← ora (.weights (label sid) sd)) Xi (dqOf 0 a) l then
        pure ((none, [.key (keyOf sd t')]), m.store n sid ⟨⟨keyOf sd t', c⟩, false, 0, dqOf 0 a⟩)
      else m.quiet
    | _ => m.given (act (.passes (at' [.opened Xi b t', x, y, .seed sd, .sums D a db]))) (m.set n none).quiet
  | _ => m.quiet
/-- A new party of a resharing lists once the first check of the old parties passes, and stores once the last does. -/
def join (sid : ℕ) (t : Task) (h : Holding τ) : Bool → List In → Result
  | false, [.seed sd, x] => m.given (act (.passes (Place.at ⟨sid, t, none, [.seed sd, x]⟩))) do
    let some m ← m.fetch sid t true | m.quiet
    pure ((some (sid, sd, listing (← ora (.weights (label sid) sd)) (m.got sid true).dealt.2), []), m.set n (Run.joining sid t h true))
  | true, [.listed l, .opened Xi b t', x, y, .seed sd, .sums D a db] =>
    m.given (act (.passes (Place.at ⟨sid, t, none, [.opened Xi b t', x, y, .seed sd, .sums D a db]⟩))) do
      if Conforms h.com (← ora (.weights (label sid) sd)) Xi (dqOf D a) l then
        pure ((none, [.key h.key]), m.store n sid ⟨h, true, D, dqOf D a⟩)
      else m.quiet
  | _, _ => m.quiet
/-- A party of a batch. -/
def batch (sid : ℕ) (t : Task) (old : ℕ) (h : Holding τ) (L : List In) : Result :=
  let me := m.got sid false; let at' (L : List In) := Place.at ⟨sid, t, none, L⟩; let next := m.set n (Run.batch sid t old h L)
  match L with
  | [] => do
    let A ← ora (.expandA h.key.1)
    act (.send (at' L) (me.batch.first (t.weight Fp i • m.sh old) fun a => packed A (me.lifted (t.first i) a))); next.quiet
  | [.loaded D _] => do act (.commit (at' L) (me.batch.check D)); next.quiet
  | [.committed, x] => m.given (act (.release (at' [x]))) next.quiet
  | [.go, _, .loaded D dw] => m.given (act (.passes (at' [.loaded D dw])))
      (quiet { m.set n none with loaded := update m.loaded sid (some ⟨t, n, old, h, D, dw⟩) })
  | _ => m.quiet
/-- The four rounds of an attempt, whose view goes on from that of its batch. The party notes its release at
round 1, since the message counts as signed from then on. -/
def online (sid : ℕ) (a : Slot) (msg : Bytes) (c : Option Pick) (L : List In) : Result := (m.loaded sid).elim m.quiet fun b => do
  let A ← ora (.expandA b.hold.key.1)
  let first := b.task.first i; let x := (m.got sid false).attempt first A a
  let send (y : Val) := act (.send (Place.at ⟨sid, b.task, (a, msg), L ++ [.loaded b.D b.dw]⟩) y)
  let next (c : Option Pick) := (m.set n (Run.online sid a msg c L)).quiet
  match L, c with
  | [], _ =>
    act (.follow b.run); send (Field.W.of (x.openW first (b.dw a)))
    pure ((none, [.release []]), m.set n (Run.online sid a msg none L))
  | [.W W'], _ =>
    let mu ← digest (ora <| .hash ·) ⟨b.hold.key.1, A, b.hold.key.2⟩ msg
    match ← x.openV first (ora <| .hash ·) row b.D.1 A mu W' with
    | some (p, v) => send (Field.v.of v); next p
    | none => (m.set n none).quiet
  | [.v v', .W W'], some p => send (Field.masked.of (x.openCheck row b.D.1 p.c (b.dw a) W' v')); next p
  | [.sum σ', .v _, .W _], some p =>
    send (Field.z.of (x.respond p.c (b.task.weight Fq i • m.sq b.old + (m.got sid false).pads.2) σ'))
    (m.set n none).quiet
  | _, _ => m.quiet
/-- An honest coordinator's last step, on public values. -/
def gather (key : Key) (msg : Bytes) (pub : Vec 5 Fp × Vec 6 Fp) (W' : Fin 768 → Fp) (Z : Vec 5 Fp) : Result := do
  let A ← ora (.expandA key.1); let pk : PK := ⟨key.1, A, key.2⟩
  let some p ← pick (ora <| .hash ·) A (← digest (ora <| .hash ·) pk msg) (unpack W' + pubDigits A pub) | m.quiet
  let σ ← assemble (ora <| .hash ·) pk msg p W' (pubDigits A pub) (liftVec kit.size.lift₁ pub.1 0) Z
  pure ((none, σ.toList.map .signature), m.set n none)

/-- A command starts a run if the party holds what the task reads. A party that joins a session says so by a token, which the notion of forgery does not read. -/
def start : Command τ → Result
  | .keygen c (.keygen sid) => do
    let some m ← m.fetch sid (.keygen c) false | m.quiet
    m.keying i n sid (.keygen c) []
  | .reshare h c (.reshare sid old S true) => (m.set n (Run.joining sid (.reshare old h S c) ⟨h.key, c⟩ false)).quiet
  | .reshare h c (.reshare sid old S false) =>
    if ∃ x ∈ m.stored old, x.hold = h then do
      let some m ← m.fetch sid (.reshare old h S c) false | m.quiet
      m.keying i n sid (.reshare old h S c) []
    else m.quiet
  | .other (.coin sid old) => if (m.stored old).isSome then do enter sid; pure ((none, [.token ()]), m) else m.quiet
  | .other (.batch sid old S k) => (m.stored old).elim m.quiet fun x => do
    let some m ← m.fetch sid (.batch old x.hold S k) false | m.quiet
    m.batch i n sid (.batch old x.hold S k) old x.hold []
  | .sign ⟨h, S, msg, .attempt sid a⟩ =>
    if (∃ b ∈ m.loaded sid, b.hold = h ∧ b.task.S = S) ∧ (sid, a) ∉ m.spent then
      online i n { m with spent := insert (sid, a) m.spent } sid a msg none []
    else m.quiet
  | .coordinate r => (m.set n (Run.gathering r.share.key r.msg)).quiet
  | _ => m.quiet
def step : Command τ ⊕ In → Result
  | .inl c => m.start i n c
  | .inr x => match m.runs n, x with
    | some (.keying sid t L), x => m.keying i n sid t (x :: L)
    | some (.joining sid t h listed), .view L => m.join n sid t h listed L
    | some (.batch sid t old h L), x => m.batch i n sid t old h (x :: L)
    | some (.online sid a msg c L), x => m.online i n sid a msg c (x :: L)
    | some (.gathering key msg), .last pub W' Z => m.gather n key msg pub W' Z
    | _, _ => m.quiet
end Machine

/-! ## The scheme -/
/-- The resource holds the key from the start. -/
@[reducible] def protocol (Q : Caps) : Protocol τ Oracle Oracle.Answer rounds where
  In := In
  Out := Option (ℕ × LateSeed × (Fin 21 → Fq))
  State := Machine
  Shared := Prep × Pair
  Ask := Ask
  Ans := Ask.Ans
  setup := do pure ((), fun _ => .init, .empty, ← sample Stock.key)
  card _ i := i
  coins := .pure ()
  step i n x _ m := m.step i n x
  ideal bad := Prep.answer Q bad (fun _ t N s => do pure (deliver bad t N (← sample (totals s t)) (← sample Extra.law), s))
    fun _ => sample (unif kit.Pub)
  verify _ key msg sig := do accepts (call <| Oracle.hash ·) 55 ⟨key.1, ← call (Oracle.expandA key.1), key.2⟩ msg sig
abbrev scheme (Q : Caps) : Scheme τ Oracle Oracle.Answer := (protocol Q).onBoard
/-- The attempts that the commands `started` name. -/
def attempts (started : Command τ → Prop) : Set (ℕ × Slot) := {x | ∃ h S msg, started (.sign ⟨h, S, msg, .attempt x.1 x.2⟩)}
/-- Static corruption of fewer than `T` parties of each committee, and requests for at most `Q.attempts` attempts. -/
def capped {O : Type} {R : O → Type} (S : Scheme τ O R) (Q : Caps) : Model S :=
  { Model.static fun c => c.T - 1 with
    allows w _ _ x := (attempts fun c => x = .inl c ∨ ∃ i n, w.Started i n c).encard ≤ Q.attempts }
def model (Q : Caps) : Model (scheme Q) := capped _ Q
end Block
