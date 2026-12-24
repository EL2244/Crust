import MoulinUnaided.Statement.Simulator
/-! # Unaided Moulin after the final check, under adaptive corruption

Committees generate a key, reshare it, load batches and sign. The adversary corrupts parties at any time, and the claims
cover a key whose committees each keep fewer than `T` corrupt parties.

*Ideal.* One resource holds both the preprocessing and the board. A key session starts once the honest parties of its set `S` have agreed, and a batch once its
key is kept. The adversary names the shares of all
parties, as the simulator of the engine leaves them. A *virtual party* holds the difference to fresh true values, and its
message joins each sum. Honest parties get wide masks and dithers of their own, and uniform pads whose sum is named, but
that it also carries the virtual party's share of the nonces. A receiver gets a named point plus its point of a
fresh sharing. The board shows the sum of the messages over the parties of `S` that are honest now,
once each of them has sent at one place, so a corruption can close a place. For a check, the
adversary names the corrupt part `σ` for each honest party apart, once all honest parties have committed. That party then
counts the shares of all parties that were honest at this time.

*Memory.* The resource keeps each party's values and its record of what it agreed to, sent and passed. It forms the party's
messages by `message`, and it refuses a message unless the party is in the session, has not sent in this round and has made the step before. It erases nothing, and a corrupt party reads
all of its values. So a corruption shows the whole past, which is a function of these values and of public data.

*More than the protocol gives.* All lists show, and all receivers may store, once one honest party has passed the check
before. The two tests on dealt points are left out. Public constants of key sessions are left to the coordinator. The adversary picks the parameter set of a
batch. A party signs any bytes, and takes another `W` where it finds no pick.

*Other than the protocol.* Wide masks are exact discrete Gaussians, where the protocol sums table draws, and no claim here
prices that step. A request names
one attempt, so a request on several attempts is several requests.

*Left out.* The polynomials of single dealers, which are uniform given their sum while one dealer is honest. Key generations
beyond the first, each of which costs a union bound. Real channels, pads, commitments and the engine are outside this file.
No claim realizes this board under corruption during the game: `Common.Channels` fixes the corrupt parties at the start,
and the proof in proofs/adaptive-moulin-unaided.md needs the PRF as a programmable oracle and pays its losses there. The
coordinator is the adversary, so the command to coordinate does nothing. -/
noncomputable section
namespace MoulinUnaided.Adaptive
open Common Common.Threshold Moulin Finset Classical Function
open IdealSigner (Oracle)

/-! ## Draws -/
/-- Uniform values at the parties of `H` with the sum `s`, and 0 elsewhere. -/
def split {G : Type} [AddCommGroup G] [Fintype G] (H : Finset ℕ) (s : G) : PMF (ℕ → G) :=
  if h : H.Nonempty then
    haveI : Nonempty {f : H → G // ∑ i, f i = s} := ⟨⟨Pi.single ⟨_, h.choose_spec⟩ s, by simp⟩⟩
    (fun f j => if c : j ∈ H then f.1 ⟨j, c⟩ else 0) <$> unif {f : H → G // ∑ i, f i = s}
  else pure 0
/-- Independent draws at the parties of `H`, and 0 elsewhere. -/
def spread {X : Type} [Zero X] (H : Finset ℕ) (p : PMF X) : PMF (ℕ → X) :=
  (fun v j => if c : j ∈ H then v (H.equivFin ⟨j, c⟩) else 0) <$> each #H fun _ => p
/-- The dithers of one party for a batch, and its wide masks for a key session. -/
def dithers (k : Size) : PMF (Fin 8 → Fin 4 → Pair) := each 8 fun _ => each 4 fun _ => k.dither
def wides : PMF (Wide ℤ) := do pure (← IdealSigner.wide _, ← IdealSigner.wide _)
def Wide.cast (w : Wide ℤ) : Wide Fq := (modq w.1, fun l => w.2 l)

/-! ## What a party holds and sends -/
/-- A stored share: of `K` modulo `P`, and of `s₁` modulo `q`. -/
abbrev Point := Auth × Vec 5 Fq
/-- A key generation, or a resharing of the shares that the session `old` wrote: the computing set, the receivers, the
shares and wide masks of the computing parties, the receivers' points, and the share of the virtual party. -/
structure Keyed where
  (old : Option ℕ) (S : Finset ℕ) (c : Committee τ) (share : ℕ → KeyingShare) (wide : ℕ → Wide ℤ) (dealt : ℕ → Dealt)
  (rest : KeyingShare)
/-- A party's values in a batch. -/
structure Part where (share : BatchShare) (pads : Pads) (dithers : Fin 8 → Fin 4 → Pair)
/-- A batch on the shares of `old`: its set, its parameters, `A`, the public digits of the nonces, the parties' values and
the share of the virtual party. -/
structure Session where (old : ℕ) (S : Finset ℕ) (k : Size) (A : Mat) (pub : Slot → Digits) (part : ℕ → Part) (rest : BatchShare)
/-- The replies of a key session up to its seed, less the sum `db`, and a request on a loaded batch. -/
structure Seeded where (sid : ℕ) (D : Auth) (a : Vec 5 Fp) (sd : LateSeed)
structure Req where (sid : ℕ) (D : Auth) (dw : Slot → Fin 768 → Fp) (a : Slot) (msg : Bytes)
/-- A round with the replies so far, less `db`, the receivers' lists and the replies at a check, and with the values that a party reads from the oracles for it. -/
inductive Place
  | first (sid : ℕ) | seed (sid : ℕ) (D : Auth) (a : Vec 5 Fp) | seedCheck (r : Seeded) | opened (r : Seeded) (g : Weights) (A : Mat)
  | lastCheck (r : Seeded) (g : Weights) (A : Mat) (X : Fin 21 → Fp) (b : F) (t : Vec 6 Fp)
  | load (sid : ℕ) | check (sid : ℕ) (D : Auth) (dw : Slot → Fin 768 → Fp)
  | one (r : Req) | two (r : Req) (W : Fin 768 → Fp) (p : Pick) | three (r : Req) (W : Fin 768 → Fp) (p : Pick) (v : Fp)
  | four (r : Req) (W : Fin 768 → Fp) (p : Pick) (v : Fp) (σ : F)
/-- A session is named by its kind (`true` for a key session) and its number. -/
abbrev Name := Bool × ℕ
abbrev Ctx := Name × Option Slot × ℕ
/-- The session, the attempt and the round. A party sends once in each. -/
def Place.ctx : Place → Ctx
  | first s => ((true, s), none, 0) | seed s .. => ((true, s), none, 1) | seedCheck r => ((true, r.sid), none, 2)
  | opened r .. => ((true, r.sid), none, 3) | lastCheck r .. => ((true, r.sid), none, 4)
  | load s => ((false, s), none, 0) | check s .. => ((false, s), none, 1) | one r => ((false, r.sid), r.a, 1)
  | two r .. => ((false, r.sid), r.a, 2) | three r .. => ((false, r.sid), r.a, 3) | four r .. => ((false, r.sid), r.a, 4)
abbrev Place.name (p : Place) : Name := p.ctx.1
def Place.isCheck : Place → Bool | seedCheck _ | lastCheck .. | check .. => true | _ => false
/-- The message of party `j` in a key session, for its weighted stored share `held`. -/
def Keyed.message (x : Keyed) (held : Auth) (j : ℕ) : Place → Val
  | .first _ => (x.share j).first x.old.isNone (x.wide j) held
  | .seed .. => (x.share j).seed
  | .seedCheck r => Field.masked.of ((x.share j).seedCheck x.old.isNone r.sd r.D)
  | .opened _ g A => (x.share j).opened x.old.isNone g A
  | .lastCheck _ g A X b t => Field.masked.of ((x.share j).openedCheck x.old.isNone g A X b t)
  | _ => 0
/-- The share of the nonce of an attempt. -/
def nonce (x : BatchShare) (a : Slot) : Vec 5 Fp × Vec 6 Fp :=
  (fun j => (x.2.2 a).2.1 (.inl (.inl j)), fun j => (x.2.2 a).2.1 (.inl (.inr j)))
def lift (k : Size) (x : Vec 5 Fp × Vec 6 Fp) (e : Pair) : Vec 5 Fq × Vec 6 Fq := (liftVec k.lift₁ x.1 e.1, liftVec k.lift₂ x.2 e.2)
/-- The padded shares of the nonces and of `s₁` of party `j` among the parties `ps`, for its stored share `pt`. -/
def Session.padded (x : Session) (ps : Finset ℕ) (pt : Point) (j : ℕ) : Pads :=
  (nonce (x.part j).share, lagrange Fq ps x.S j • pt.2) + (x.part j).pads
/-- The message of party `j` in a batch and its attempts. -/
def Session.message (x : Session) (ps : Finset ℕ) (pt : Point) (j : ℕ) : Place → Val :=
  let me := x.part j; let u := x.padded ps pt j; let first : Bool := ∀ i ∈ x.S, j ≤ i
  let y (a : Slot) := lift x.k (u.1 a) (me.dithers a.1 a.2)
  let att (a : Slot) : Attempt := ⟨(me.share.2.2 a).1, (me.share.2.2 a).2.1, (me.share.2.2 a).2.2, (y a).1, x.pub a⟩
  fun
  | .load _ => me.share.first (lagrange Fp ps x.S j • pt.1) fun a => packed x.A (y a)
  | .check _ D _ => Field.masked.of (me.share.check D)
  | .one r => Field.W.of ((att r.a).openW first (r.dw r.a))
  | .two r _ p => Field.v.of (∑ i, vCoef x.k.row p.c r.D.1 i * (att r.a).test i + if first then vConst x.k.row p.c r.D.1 else 0)
  | .three r W p v => Field.masked.of ((att r.a).openCheck x.k.row r.D.1 p.c (r.dw r.a) W v)
  | .four r _ p _ σ => Field.z.of ((att r.a).respond p.c u.2 σ)
  | _ => 0

/-- The part of a message that is linear in the shares `s` and the weighted stored share `held`. -/
def lin (k : Size) (s : BatchShare) (held : Auth) : Place → Val
  | .load _ => s.first held 0
  | .check _ D _ => Field.masked.of (s.check D)
  | .one r => Field.W.of (s.2.2 r.a).2.2
  | .two r _ p => Field.v.of (∑ i, vCoef k.row p.c r.D.1 i * (s.2.2 r.a).2.1 i)
  | .three r W p v => Field.masked.of ((s.2.2 r.a).1.masked (attemptClaims k.row r.D.1 p.c (W - r.dw r.a) v))
  | .four r _ _ _ σ => Field.z.of ((s.2.2 r.a).1.cover σ)
  | _ => 0
/-- The part of a message of a key session that is linear in the shares `s` and in `held`. -/
def klin (gen : Bool) (s : KeyingShare) (held : Auth) : Place → Val
  | .first _ => s.first gen 0 held
  | .seed .. => s.seed
  | .seedCheck r => Field.masked.of (s.seedCheck gen r.sd r.D)
  | .opened _ g A => s.opened gen g A
  | .lastCheck _ g A X b t => Field.masked.of (s.openedCheck gen g A X b t)
  | _ => 0

/-! ## The board -/
/-- What a party was told for a key session: its number, the old share with its holding, `S` and the receivers. -/
structure Told where (sid : ℕ) (old : Option (ℕ × Holding τ)) (S : Finset ℕ) (c : Committee τ)
/-- The sessions with their counts (key generations, resharings, batches), and the records. `listed` holds the weights and
the corrupt receivers at the first pass of a seed check, and `kept` the key with the sums that turn points into shares. -/
structure Board where
  (keyed : ℕ → Option Keyed) (batch : ℕ → Option Session) (count : ℕ × ℕ × ℕ)
  (listed : ℕ → Option (Weights × Finset ℕ)) (kept : ℕ → Option (Key × Auth × Vec 5 ℤ))
  (agreed : Set (ℕ × Told)) (waits : ℕ → ℕ → Option Told) (stored : Set (ℕ × ℕ))
  (sent : Set (ℕ × Place)) (counted : ℕ → Ctx → Option (F × Finset ℕ)) (passed : Set (ℕ × Place)) (begun : Finset (ℕ × Slot))
def Board.empty : Board :=
  ⟨fun _ => none, fun _ => none, 0, fun _ => none, fun _ => none, ∅, fun _ _ => none, ∅, ∅, fun _ _ => none, ∅, ∅⟩
namespace Board
variable (b : Board) (bad : ℕ → Prop)
/-- The set of a session, and its parties that are honest now. -/
def set : Name → Option (Finset ℕ) | (true, s) => (b.keyed s).map (·.S) | (false, s) => (b.batch s).map (·.S)
def honest (s : Name) : Finset ℕ := ((b.set s).getD ∅).filter (¬ bad ·)
/-- The holding and the stored shares that the key session `o` wrote. -/
def hold (o : ℕ) : Option (Holding τ) := (b.keyed o).bind fun x => (b.kept o).map fun y => ⟨y.1, x.c⟩
def parties (o : ℕ) : Finset ℕ := (b.keyed o).elim ∅ (·.c.parties)
def point (o j : ℕ) : Point := match b.keyed o, b.kept o with
  | some x, some y => ((x.dealt j).1 + y.2.1, (x.dealt j).2.1 + modq y.2.2)
  | _, _ => 0
def message (j : ℕ) (p : Place) : Val := match p.name with
  | (true, s) => (b.keyed s).elim 0 fun x =>
      x.message (x.old.elim 0 fun o => lagrange Fp (b.parties o) x.S j • (b.point o j).1) j p
  | (false, s) => (b.batch s).elim 0 fun x => x.message (b.parties x.old) (b.point x.old j) j p
/-- The message of the virtual party, which joins each sum. -/
def virtual (p : Place) : Val := match p.name with
  | (true, s) => (b.keyed s).elim 0 fun x => klin x.old.isNone x.rest 0 p
  | (false, s) => (b.batch s).elim 0 fun x => lin x.k x.rest 0 p
/-- The step that party `i` must have made before it sends at a place. -/
def Before (i : ℕ) : Place → Prop
  | .first _ => True | .seed s .. => (i, .first s) ∈ b.sent | .seedCheck r => (i, .seed r.sid r.D r.a) ∈ b.sent
  | .opened r .. => (i, .seedCheck r) ∈ b.passed | .lastCheck r g A .. => (i, .opened r g A) ∈ b.sent
  | .load s => ∃ x ∈ b.batch s, (i, x.old) ∈ b.stored | .check s .. => (i, .load s) ∈ b.sent
  | .one r => (i, .check r.sid r.D r.dw) ∈ b.passed | .two r .. => (i, .one r) ∈ b.sent
  | .three r W p _ => (i, .two r W p) ∈ b.sent | .four r W p v _ => (i, .three r W p v) ∈ b.sent
/-- Party `i` may send at `p`: it is in the session, has not sent in this round, and has made the step before. -/
def May (i : ℕ) (p : Place) : Prop := i ∈ b.honest bad p.name ∧ (∀ p', p'.ctx = p.ctx → (i, p') ∉ b.sent) ∧ b.Before i p
/-- All honest parties have sent at `p`. -/
def Full (p : Place) : Prop := (b.set p.name).isSome ∧ ∀ j ∈ b.honest bad p.name, (j, p) ∈ b.sent
/-- The sum at `p` shows. At a check, all honest parties must also have their `σ`. -/
def Closed (p : Place) : Prop := b.Full bad p ∧ (p.isCheck → ∀ j ∈ b.honest bad p.name, (b.counted j p.ctx).isSome)
/-- What party `i` counts at the check `p`. -/
def tally (i : ℕ) (p : Place) : F := (b.counted i p.ctx).elim 0 fun c => c.1 + (∑ j ∈ c.2, b.message j p .masked + b.virtual p .masked)
/-- The attempts on which an honest party has sent round 1, with that of `p`. They stay within the cap. -/
def begins : Place → Finset (ℕ × Slot) | .one r => insert (r.sid, r.a) b.begun | _ => b.begun
def send (Q : Caps) (i : ℕ) (p : Place) : Prop × Board :=
  let ok := b.May bad i p ∧ #(b.begins p) ≤ Q.attempts
  (ok, if ok then { b with sent := insert (i, p) b.sent, begun := b.begins p } else b)
def countAt (i : ℕ) (p : Place) (σ : F) : Board :=
  if i ∈ b.honest bad p.name ∧ p.isCheck ∧ b.Full bad p ∧ b.counted i p.ctx = none then
    { b with counted := update b.counted i (update (b.counted i) p.ctx (σ, b.honest bad p.name)) } else b
/-- The points, with `v` added at 0 to the masks of the lists. It is 0 in the scheme. -/
def _root_.MoulinUnaided.Adaptive.Keyed.raise (x : Keyed) (bad : ℕ → Prop) (v : Fin 21 → Fq) : Keyed :=
  { x with dealt := fun j => x.dealt j + (0, 0, if j ∈ x.c.parties then vanish Fq x.c bad j • v else 0) }
/-- What the first pass of a check opens: the lists under the weights `g`, or the storing of shares. -/
def opens (g : Weights) (v : Fin 21 → Fq) : Place → Board
  | .seedCheck r => if b.listed r.sid = none then
      { b with listed := update b.listed r.sid (g, (b.parties r.sid).filter bad)
               keyed := update b.keyed r.sid ((b.keyed r.sid).map (·.raise bad v)) } else b
  | .lastCheck r _ _ _ bits t => if b.kept r.sid = none then { b with kept := update b.kept r.sid ((b.keyed r.sid).bind fun x =>
      x.old.elim (if Accepted bits t then some (keyOf r.sd t, 0, dqOf 0 r.a) else none) fun o =>
        (b.kept o).map fun y => (y.1, r.D, dqOf r.D r.a)) } else b
  | _ => b
/-- Party `i` passes the check `p`, where `δ` is added to what it counts. -/
def pass (i : ℕ) (p : Place) (δ : F) (g : Weights) (v : Fin 21 → Fq) : Board :=
  if i ∈ b.honest bad p.name ∧ b.tally i p + δ = 0 then opens { b with passed := insert (i, p) b.passed } bad g v p else b
/-- A computing party agrees to a key session if it holds the old share, and a receiver waits for it in its run. -/
def agree (i run : ℕ) (t : Told) (new : Bool) : Board :=
  if bad i then b else if new then { b with waits := update b.waits i (update (b.waits i) run t) }
  else if ∀ o ∈ t.old, (i, o.1) ∈ b.stored ∧ b.hold o.1 = some o.2 then
    { b with agreed := insert (i, t) b.agreed, waits := if t.old = none then update b.waits i (update (b.waits i) run t) else b.waits }
  else b
/-- The session `x` is the one that a party was told. -/
def Fits (t : Told) (x : Keyed) : Prop := x.old = t.old.map (·.1) ∧ x.S = t.S ∧ x.c = t.c ∧ ∀ o ∈ t.old, b.hold o.1 = some o.2
/-- A receiver stores its share, once the session has kept the key. -/
def store (i run : ℕ) : Option Key × Board := match b.waits i run with
  | some t => if ¬ bad i ∧ i ∈ t.c.parties ∧ (∃ x ∈ b.keyed t.sid, b.Fits t x) ∧ (b.kept t.sid).isSome then
      ((b.kept t.sid).map (·.1), { b with stored := insert (i, t.sid) b.stored }) else (none, b)
  | none => (none, b)
/-- The set `S` can act on the shares of `h`. -/
def Acts (h : Holding τ) (S : Finset ℕ) : Prop := S ⊆ h.com.parties ∧ h.com.T ≤ #S
/-- A key session may start: its name is new, its sizes and caps fit, and each honest party of `S` has agreed. The cap
`Q.names` bounds the size of a committee, since a check may meet one list of commitments for each party. -/
def KeyStarts (Q : Caps) (t : Told) : Prop :=
  b.keyed t.sid = none ∧ t.c.T ≤ #t.c.parties ∧ #t.c.parties ≤ min 128 Q.names ∧ (∀ j ∈ t.S, ¬ bad j → (j, t) ∈ b.agreed) ∧
    t.old.elim (t.S = t.c.parties ∧ b.count.1 = 0) fun o => b.hold o.1 = some o.2 ∧ Acts o.2 t.S ∧ b.count.2.1 < Q.resharings
def keyStart (sid : ℕ) (x : Keyed) : Board :=
  { b with keyed := update b.keyed sid x, count := b.count + if x.old = none then (1, 0, 0) else (0, 1, 0) }
def Starts (Q : Caps) (sid : ℕ) (h : Holding τ) (S : Finset ℕ) : Prop := b.batch sid = none ∧ b.count.2.2 < Q.batches ∧ Acts h S
def start (sid : ℕ) (x : Session) : Board := { b with batch := update b.batch sid x, count := b.count + (0, 0, 1) }
end Board
/-- The receivers' points for the values `k` at 0. -/
def points (c : Committee τ) (bad : ℕ → Prop) (N : ℕ → Dealt) (k : Dealt) : PMF (ℕ → Dealt) :=
  (fun ψ j => if j ∈ c.parties then N j + (sharing Fp c bad k.1 ψ.1 j, sharing Fq c bad k.2 ψ.2 j) else 0) <$>
    unif ((Fin 127 → Auth) × (Fin 127 → Wide Fq))
/-- A key session: the named shares `x`, wide masks, and points of `M` and of the wide masks of the dealers `G`. -/
def keyed (t : Told) (bad : ℕ → Prop) (G : Finset ℕ) (x : ℕ → KeyingShare) (rest : KeyingShare) (M : Auth) (N : ℕ → Dealt) :
    PMF Keyed := do
  let w ← spread (t.S.filter (¬ bad ·)) wides
  pure ⟨t.old.map (·.1), t.S, t.c, x, w, ← points t.c bad N (M, ∑ j ∈ G, Wide.cast (w j)), rest⟩
/-- The values of the honest parties `H` in a batch: the named shares `x`, dithers, and pads whose sum is the named one plus
the virtual party's share of the nonces. -/
def parts (H : Finset ℕ) (k : Size) (x : ℕ → BatchShare) (rest : BatchShare) (pads : Pads) : PMF (ℕ → Part) := do
  let u ← split H (pads + (nonce rest, 0)); let e ← spread H (dithers k)
  pure fun j => ⟨x j, u j, e j⟩

/-! ## The resource -/
/-- The adversary starts sessions, with the parties' shares and the sum of all that it names, and reads sums and lists. A corrupt party reads its values. An honest one agrees, stores,
looks up public data, sends, takes its `σ` and tests. -/
inductive Ask
  | keying (t : Told) (shares : (ℕ → KeyingShare) × KeyingShare) (N : ℕ → Dealt)
  | batch (sid old : ℕ) (S : Finset ℕ) (k : Size) (shares : (ℕ → BatchShare) × BatchShare) (pads : Pads)
      (pub : Slot → Vec 5 Fp × Vec 6 Fp)
  | read (p : Place) | list (sid j : ℕ) | mine (sid : ℕ) | agree (run : ℕ) (t : Told) (new : Bool) | store (run : ℕ)
  | info (sid : ℕ) | send (p : Place) | count (p : Place) (σ : F) | test (p : Place) (g : Weights)
abbrev Ask.Ans : Ask → Type
  | read _ => Option Val | list .. => Option (Fin 21 → Fq) | mine _ => Option (KeyingShare × Wide ℤ × Dealt) × Option Part
  | store _ => Option Key | info _ => Option (ℕ × Holding τ × Finset ℕ × Size × (Slot → Digits)) | send _ => Prop | _ => Unit
/-- The steps that touch true values. -/
structure Truth (O : Type) (R : O → Type) (σ : Type) where
  keying : Told → (ℕ → Prop) → (ℕ → KeyingShare) × KeyingShare → (ℕ → Dealt) → σ → Prog O R (Keyed × σ)
  batch : Board → (sid old : ℕ) → Key → (S H : Finset ℕ) → Size → (ℕ → BatchShare) × BatchShare → Pads →
    (Slot → Vec 5 Fp × Vec 6 Fp) → σ → Prog O R (Session × σ)
  /-- What is added to the sum at a closed place, and to the lists of a key session. Both are 0 in the scheme. -/
  patch : Board → (ℕ → Prop) → Place → σ → Prog O R (Val × σ)
  lists : σ → ℕ → Fin 21 → Fq
def answer {O σ : Type} {R : O → Type} (Q : Caps) (t : Truth O R σ) (bad : ℕ → Prop) (caller : Option ℕ) :
    (x : Ask) → Board × σ → Prog O R (x.Ans × Board × σ)
  | .keying y shares N, (b, s) => if b.KeyStarts bad Q y then
      (fun r => ((), b.keyStart y.sid r.1, r.2)) <$> t.keying y bad shares N s else pure ((), b, s)
  | .batch sid old S k shares pads pub, (b, s) => match b.hold old with
    | some h => if b.Starts Q sid h S then
        (fun r => ((), b.start sid r.1, r.2)) <$> t.batch b sid old h.key S (S.filter (¬ bad ·)) k shares pads pub s
      else pure ((), b, s)
    | none => pure ((), b, s)
  | .read p, (b, s) => if b.Closed bad p then
      (fun r => (some (∑ j ∈ b.honest bad p.name, b.message j p + b.virtual p + r.1), b, r.2)) <$> t.patch b bad p s else pure (none, b, s)
  | .list sid j, (b, s) => pure ((b.keyed sid).bind fun x => (b.listed sid).map fun y => listing y.1 (x.dealt j).2, b, s)
  | .mine sid, (b, s) => pure (caller.elim (none, none) fun i => if bad i then
      ((b.keyed sid).map fun x => (x.share i, x.wide i, x.dealt i), (b.batch sid).map (·.part i)) else (none, none), b, s)
  | .agree run y new, (b, s) => pure ((), caller.elim b fun i => b.agree bad i run y new, s)
  | .store run, (b, s) => pure (caller.elim (none, b, s) fun i => ((b.store bad i run).1, (b.store bad i run).2, s))
  | .info sid, (b, s) => pure ((b.batch sid).bind fun x => (b.hold x.old).map fun h => (x.old, h, x.S, x.k, x.pub), b, s)
  | .send p, (b, s) => pure (caller.elim (False, b, s) fun i => ((b.send bad Q i p).1, (b.send bad Q i p).2, s))
  | .count p σ, (b, s) => pure ((), caller.elim b fun i => b.countAt bad i p σ, s)
  | .test p g, (b, s) => if p.isCheck ∧ b.Closed bad p then
      (fun r => ((), caller.elim b fun i => b.pass bad i p (r.1 .masked) g (t.lists r.2 p.name.2), r.2)) <$> t.patch b bad p s
    else pure ((), b, s)

/-! ## A party -/
/-- The rest of a command. A request to sign names the loaded sums. -/
inductive Aux
  | keygen (sid : ℕ) | reshare (sid old : ℕ) (S : Finset ℕ) (new : Bool) | batch (sid old : ℕ) (S : Finset ℕ) (k : Size)
  | attempt (sid : ℕ) (a : Slot) (D : Auth) (dw : Slot → Fin 768 → Fp)
abbrev τ' : Types := { τ with Aux := Aux }
def plain (c : Committee τ') : Committee τ := ⟨c.T, c.parties, c.label⟩
/-- The coordinator's messages: go on to a place, take `σ` for a check, test it, or store. `opened` and `W` lead to the two
places for which the party reads the oracles. -/
inductive In
  | first (sid : ℕ) | seed (sid : ℕ) (D : Auth) (a : Vec 5 Fp) | seedCheck (r : Seeded) | opened (r : Seeded)
  | lastCheck (r : Seeded) (g : Weights) (A : Mat) (X : Fin 21 → Fp) (b : F) (t : Vec 6 Fp)
  | check (sid : ℕ) (D : Auth) (dw : Slot → Fin 768 → Fp) | W (r : Req) (W : Fin 768 → Fp)
  | v (r : Req) (W : Fin 768 → Fp) (p : Pick) (v : Fp) | sum (r : Req) (W : Fin 768 → Fp) (p : Pick) (v : Fp) (σ : F)
  | sigma (p : Place) (σ : F) | go (p : Place) | store
variable {O : Type} {R : O → Type} (ask : (z : Oracle) → Prog O R z.Answer)
/-- The weights that a pass at `p` leads to. -/
def weightsAt : Place → Prog Oracle Oracle.Answer Weights
  | .seedCheck r => call (Oracle.weights (label r.sid) r.sd) | _ => pure default
/-- One step of a party in the run `run`, where `ask` calls the oracles. -/
def step (run : ℕ) (x : Command τ' ⊕ In) : Prog (O ⊕ Ask) (Two R Ask.Ans) (List (Note τ')) :=
  let res (y : Ask) : Prog (O ⊕ Ask) (Two R Ask.Ans) y.Ans := call (R := Two R Ask.Ans) (.inr y)
  let quiet (y : Ask) : Prog (O ⊕ Ask) (Two R Ask.Ans) (List (Note τ')) := (fun _ => []) <$> res y
  match x with
  | .inl (.keygen c (.keygen sid)) => quiet (.agree run ⟨sid, none, c.parties, plain c⟩ false)
  | .inl (.reshare h c (.reshare sid old S new)) => quiet (.agree run ⟨sid, some (old, ⟨h.key, plain h.com⟩), S, plain c⟩ new)
  | .inl (.other (.batch sid old S k)) => do
    if ∃ y ∈ ← res (.info sid), y.1 = old ∧ y.2.2.1 = S ∧ y.2.2.2.1 = k then quiet (.send (.load sid)) else pure []
  | .inl (.sign ⟨h, S, msg, .attempt sid a D dw⟩) => do
    if ∃ y ∈ ← res (.info sid), y.2.1 = ⟨h.key, plain h.com⟩ ∧ y.2.2.1 = S then
      (fun ok => if ok then [.token ()] else []) <$> res (.send (.one ⟨sid, D, dw, a, msg⟩)) else pure []
  | .inl _ => pure []
  | .inr (.first sid) => quiet (.send (.first sid))
  | .inr (.seed sid D a) => quiet (.send (.seed sid D a))
  | .inr (.seedCheck r) => quiet (.send (.seedCheck r))
  | .inr (.opened r) => do
    let y ← onOracles ((do pure (← call (Oracle.weights (label r.sid) r.sd), ← call (Oracle.expandA r.sd.rho))).via ask)
    quiet (.send (.opened r y.1 y.2))
  | .inr (.lastCheck r g A X b t) => quiet (.send (.lastCheck r g A X b t))
  | .inr (.check sid D dw) => quiet (.send (.check sid D dw))
  | .inr (.W r W) => do
    let some y ← res (.info r.sid) | pure []
    let some p ← onOracles ((Core.pickOn call y.2.1.key r.msg (unpack W + y.2.2.2.2 r.a)).via ask) | pure []
    quiet (.send (.two r W p))
  | .inr (.v r W p v) => quiet (.send (.three r W p v))
  | .inr (.sum r W p v σ) => (fun ok => if ok then [.release p.ct] else []) <$> res (.send (.four r W p v σ))
  | .inr (.sigma p σ) => quiet (.count p σ)
  | .inr (.go p) => do quiet (.test p (← onOracles ((weightsAt p).via ask)))
  | .inr .store => (fun k => k.toList.map .key) <$> res (.store run)

/-! ## The scheme -/
/-- The true values are fresh for each session, for the key `s`. The virtual party holds them less all that is named. -/
def truth : Truth Oracle Oracle.Answer Pair where
  keying t bad shares N s := do
    let x ← sample (Keying.law (if t.old.isNone then authOf s <$> unif F else unif Auth))
    pure (← sample (keyed t bad (t.S.filter (¬ bad ·)) shares.1 (x.total s - shares.2) x.M N), s)
  batch _ _ old key S H k shares pads pub s := do
    let x ← sample (Batch.law k); let A ← call (Oracle.expandA key.1)
    pure (⟨old, S, k, A, fun a => pubDigits k A (pub a), ← sample (parts H k shares.1 (x.total k.row - shares.2) pads),
      x.total k.row - shares.2⟩, s)
  patch _ _ _ s := pure (0, s)
  lists _ _ := 0
def scheme (Q : Caps) : Scheme τ' Oracle Oracle.Answer where
  In := In
  Out := Unit
  State := Unit
  Shared := Board × Pair
  Ask := Ask
  Ans := Ask.Ans
  setup := (fun s => ((), fun _ => (), .empty, s)) <$> sample Stock.key
  card _ i := i
  coins := .pure ()
  step _ run x _ _ := (fun n => (((), n), ())) <$> step call run x
  ideal := answer Q truth
  verify _ key msg sig := do accepts (call <| Oracle.hash ·) 55 ⟨key.1, ← call (Oracle.expandA key.1), key.2⟩ msg sig
/-- Adaptive corruption of fewer than `T` parties of each committee. -/
def model (Q : Caps) : Model (scheme Q) := .adaptive fun c => c.T - 1
/-- Party `i` sent round 1 on the request, which it notes by a token. A command that it refused is no approval. -/
def Sent {Q : Caps} (w : Log (scheme Q)) (i : ℕ) (rq : Request τ') : Prop :=
  ∃ run, w.Started i run (.sign rq) ∧ w.Noted i run (.token ())
/-- A valid signature under a protected key wins unless each party of one request that is honest at the end sent round 1 on it, and these reach `T` with the
corrupt parties. This excuses more
than a count at the last round would. -/
def win (Q : Caps) := (model Q).forged 4 fun w => (model Q).New w (Sent w) false 4
/-- The chance of a forgery on classical random oracles, with the parties of `C` corrupt from the start. -/
def forgery (Q : Caps) (C : Finset ℕ) (A : Adversary (scheme Q) (Forgery τ')) : ℝ := (model Q).adv (.random Oracle.law) C (win Q) A
end MoulinUnaided.Adaptive
