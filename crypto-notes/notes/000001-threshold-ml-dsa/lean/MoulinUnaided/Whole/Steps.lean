import Moulin.Model.IdealSigner
import MoulinUnaided.Whole.Mac
/-! # Threshold ML-DSA above the engine: the steps after the final check, and the game

This module defines the game for the steps after the final check of the engine. Runs of key generation, signing
batches and resharing take place on several committees. The ideal preprocessing F_prep, ideal channels and uniform
pads are ideal in it, and the adversary and the parties call the random functions H, ExpandA and G alike. The
adversary controls the coordinator and the corrupt parties of C, which are fixed before the game. Beyond the protocol,
the adversary sees the first share conversion message, the loading message Lift(x) - mw and online round 4 with no
pad. It also sees each honest residue e_j of Lift, each party's digest and the log of tags, and it may shift a party's share of s1
modulo q. -/
open Common Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open Shared.Gauss (Chal Key)
open Common (Game)
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

/-- The name of a stored share: the numbers of the run that wrote it, of its key and of its committee, rho, T, the offset
`d` that resharing adds to each share mod P, and `dq`. The offset `d` is 0 in key generation, where Δ is already in
the share. -/
structure StoredShare where (run of home : ℕ) (rho : Key) (T : Vec 6 Fq) (d : Auth Moulin.Fp) (dq : Vec 5 ℤ)
/-- A run: key generation on committee ρ with a key number and a session identifier, a signing batch by the parties `P`
under a stored share, or resharing by `P` from a stored share to committee ρ with a session identifier. -/
inductive Run (G : Setup)
  | keygen (of ρ : ℕ) (sid : Dig) | batch (P : Finset (Party G)) (key : StoredShare)
  | reshare (P : Finset (Party G)) (key : StoredShare) (ρ : ℕ) (sid : Dig)
/-- The set S of parties of a run: the committee ρ in key generation, and `P` otherwise. -/
def Run.parties : Run G → Finset (Party G) | keygen _ ρ _ => G.on ρ | batch P _ | reshare P .. => P
/-- The number of the committee that the session writes a stored share for or signs under. -/
def Run.home : Run G → ℕ | keygen _ ρ _ | reshare _ _ ρ _ => ρ | batch _ k => k.home
/-- The key number of a run: its own in key generation, and that of the stored share in a batch or resharing. -/
def Run.of : Run G → ℕ | keygen of .. => of | batch _ k | reshare _ k .. => k.of
/-- The parameter row of the committee that the session writes to or signs under. -/
def Run.row (u : Run G) : Moulin.Proof.Row := (G.cls u.home).row
/-- The session identifier sid that the random function for the weights of share conversion reads. The adversary names it in key
generation and resharing. A batch reads none, and it is 0. -/
def Run.sid : Run G → Dig | keygen _ _ x | reshare _ _ _ x => x | batch .. => 0
/-- A map that gives each party 21 values modulo q. Replies and steps use it for the lists yq. -/
abbrev Listed (G : Setup) := Party G → Fin 21 → Fq
/-- A list for the second or third round of Reveal. `val` holds each party's value, and `aux` holds numbers that no step
reads, so that a digest can hold real commitments and openings. -/
structure Listing (G : Setup) where (val : Party G → Moulin.F) (aux : Party G → List ℕ := fun _ => [])
instance : CoeFun (Listing G) fun _ => Party G → Moulin.F := ⟨Listing.val⟩
/-- The common part of a reply from the coordinator: `sums` answers the first message after the final check, `opened`,
`coms` and `opens` answer the three rounds of Reveal, `echo` answers a plain echo, one constructor starts a signing
request, and `two`, `three` and `four` answer online rounds 1 to 3. `shift` is no reply, and names what the streams
with corrupt parties add to a party's share of s1 modulo q. -/
inductive Item (G : Setup)
  | sums (d : Auth Moulin.Fp) (dw : Tn → Fin 768 → Moulin.Fp) (a : Mv Moulin.Fp) | opened (y : Ln → Moulin.F) (yq : Listed G)
  | coms (l : Listing G) | opens (l : Listing G) (yq : Listed G) | echo
  | request (ts : Finset Tn) (m : Bytes) | two (y : Tn → Fin 256 → Moulin.F) | three (y : Tn → Moulin.F) | four (y : Tn → Moulin.F)
  | shift (κ : Vec 5 Fq)
/-- The replies that a party has received so far, newest first. -/
abbrev Seen (G : Setup) := List (Item G)
/-- A party's tag: the party, the run number, the digest, and the check share σ_j when the tag opens a commitment. Tags
are entries of the log that the test of echoes (C4) reads. -/
abbrev Tag (G : Setup) := Party G × ℕ × Seen G × Option Moulin.F
/-- What an honest party shows in one step. `quiet` stands for an echo with no value or with a commitment, a message under
a pad, or no message. The other forms carry the values sent. -/
inductive Msg
  | quiet | lines (v : Ln → Option Moulin.F) (yq : Option (Fin 21 → Fq)) | opening (σ : Moulin.F) | listing (yq : Fin 21 → Fq)
  | digits (v : Tn → Option (Fin 256 → Moulin.F)) | values (v : Tn → Option Moulin.F) | cover (v : Tn → Option (Vec 5 Moulin.Fp))
/-- The message Lift(x) - mw of loading for one attempt. It holds the values sent, e_j and y1_j. -/
structure Third where (sent : Fin 768 → Moulin.Fp) (e : Pair) (y1 : Vec 5 Fq)
/-- A party's first message after the final check. It holds the message L_i sh_i - M of loading, the message Lift(x) - mw
of loading with e_j for each attempt, and the first message of share conversion. A session puts 0 or none in the
fields that it does not send. -/
structure First where (key : Auth Moulin.Fp) (attempts : Tn → Option ((Fin 768 → Moulin.Fp) × Pair)) (move : Mv Moulin.Fp)

/-- The rows of an attempt and its y1_j. -/
structure Ready where (rows : Attempt Moulin.Fp) (y1 : Vec 5 Fq)
/-- What a party keeps for a batch: the matrix A, its share of s1 modulo q, and the attempts that no signing request has
taken. -/
structure Pool where (A : Mat) (ks : Vec 5 Fq) (attempts : Tn → Option Ready)
/-- The step that a party takes once the Reveal or Zero under way passes. In key generation it derives values from the
late seed and then stores its share, in a batch it starts to serve requests, and in resharing it derives the weights
from the late seed and then checks the listed values. -/
inductive Then (G : Setup)
  | rho (dq : Vec 5 ℤ) (db : Fin 21 → Moulin.Fp) (tie : Fin 7 → TieRow) (tee : Image Moulin.Fp)
  | tee (rho : Key) (g : Weights) (dq : Vec 5 ℤ) (yq : Listed G)
  | serve (d : Auth Moulin.Fp) (dw : Tn → Fin 768 → Moulin.Fp) (pool : Pool)
  | weights (d : Auth Moulin.Fp) (dq : Vec 5 ℤ) (db : Fin 21 → Moulin.Fp) (tie : Fin 7 → TieRow)
  | tie (g : Weights) (dq : Vec 5 ℤ)
/-- The stage of a party in a run. The stages wait in turn for the first sums, for the replies to the three rounds of
Reveal, and for the echo of the stored share. A new party in resharing first waits for the echo of the weights, then
lists its values, and then waits for the echo of the resharing. -/
inductive Stage (G : Setup)
  | idle | made (move : Conversion Moulin.Fp) (tee : Image Moulin.Fp) | entered (key : KeyRows) (pool : Pool)
  | resharing (key : KeyRows) (move : Conversion Moulin.Fp) | sums (ls : Lines) (σ0 : Moulin.F) (k : Then G)
  | coms (y : Ln → Moulin.F) (σ : Moulin.F) (k : Then G) | opens (y : Ln → Moulin.F) (coms : Listing G) (k : Then G)
  | stored (key : StoredShare) | serving (d : Auth Moulin.Fp) (dw : Tn → Fin 768 → Moulin.Fp) (pool : Pool)
  | waiting | listed (g : Weights) (d : Auth Moulin.Fp) (dq : Vec 5 ℤ) | done
/-- A party's place in a run: its digest and its stage. -/
structure PartyRun (G : Setup) where (seen : Seen G) (stage : Stage G)
/-- An attempt after the reply to online round 1: the check share over the digit rows, the line of the test row, the other
rows, and y1_j. -/
structure Tested where (σ : Moulin.F) (test : Line) (cell : Row (Fin 120) Moulin.Fp) (cover : Fin 429 → Row Unit Moulin.Fp) (y1 : Vec 5 Fq)
/-- An attempt after the reply to online round 2. Its cover rows carry no masks, since online round 3 has already used the
mask phi of the check value. -/
structure Covered where (cover : Fin 429 → Row Unit Moulin.Fp) (y1 : Vec 5 Fq)
/-- The attempts of a signing request that wait for the reply to online round 1, 2 or 3, or the mark that none are left. -/
inductive Attempts | two (x : Tn → Option Ready) | three (x : Tn → Option Tested) | four (x : Tn → Option Covered) | done
/-- A signing request at one party. `start` is its first digest, the request keeps the challenges, the returned values and
the opened scalars v, and `out2`, `out3` and `out4` hold the messages of online rounds 1 to 3 that have not yet shown. -/
structure Request (G : Setup) where
  (party : Party G) (run : ℕ) (start seen : Seen G) (m mu : Bytes) (A : Mat) (ks : Vec 5 Fq) (d : Auth Moulin.Fp)
  (dw : Tn → Fin 768 → Moulin.Fp) (picks : Tn → Option Chal) (W : Tn → Fin 256 → Moulin.F) (testVal : Tn → Moulin.F) (attempts : Attempts)
  (out2 : Option (Tn → Option (Fin 256 → Moulin.F))) (out3 out4 : Option (Seen G × (Tn → Option Moulin.F)))
/-- What a party holds from dealing: f(i) mod P, with Δ added in key generation, and fq(i) and bq(i) mod q. -/
abbrev Held := Auth Moulin.Fp × Mv Fq
/-- The state of the game. It holds the runs, each party's place in each run, the signing requests, the log of tags, what
parties hold from key generation or resharing, the stored shares and reports, the counters that the caps bound, and
the tosses and fair runs that serve consistency of keys. -/
structure State (G : Setup) where
  (runs : List (Run G)) (place : ℕ → Party G → PartyRun G) (requests : List (Request G)) (tags : List (Tag G))
  (held : ℕ → Party G → Held) (stored reports : List (Party G × StoredShare)) (made batches reshares met : ℕ)
  (tosses : List (ℕ × Points G × Toss)) (fair : List ℕ)
/-- The initial state. It has no runs, signing requests, tags or stored shares, every party is idle, and all counts are
zero. -/
def State.init : State G := ⟨[], fun _ _ => ⟨[], .idle⟩, [], [], 0, [], [], 0, 0, 0, 0, [], []⟩
/-- The share sh_j of a stored share at party `j`: the value modulo P that `j` holds from the session that wrote the
share, plus the share's d. -/
def State.sh (s : State G) (key : StoredShare) (j : Party G) : Auth Moulin.Fp := (s.held key.run j).1 + key.d
/-- The share sq_j of a stored share at party `j`: the value modulo q that `j` holds from the session that wrote the
share, plus dq reduced modulo q. -/
def State.sq (s : State G) (key : StoredShare) (j : Party G) : Vec 5 Fq := (s.held key.run j).2.1 + modq key.dq
/-- The test of echoes (C4), or agreement on a step under a pad: each honest party of `P` has tagged its value of `x` on
the digest `L` in run `r`. -/
def State.Tagged (s : State G) (P : Finset (Party G)) (r : ℕ) (L : Seen G) (x : Party G → Option Moulin.F := fun _ => none) : Prop :=
  ∀ i ∈ P \ G.C, (i, r, L, x i) ∈ s.tags
/-- The random function H, called through its oracle. -/
def hash (y : Bytes) : X Out := call (Ora.h y)
/-- The public key of a stored share: rho, the matrix `A`, and the high part of T. -/
def StoredShare.pk (key : StoredShare) (A : Mat) : PK := ⟨key.rho, A, high key.T⟩

variable (s : State G) (r : ℕ) (j : Party G) (u : Run G)
/-- Sets party `j` of run `r` to `a` and adds no tag. -/
def State.put (a : PartyRun G) : State G := { s with place := update s.place r (update (s.place r) j a) }
/-- Party `j` of run `r` moves to `a` and tags `x` on the digest of `a`. -/
def State.echo (a : PartyRun G) (x : Option Moulin.F := none) : State G := { s.put r j a with tags := (j, r, a.seen, x) :: s.tags }
/-- The values that party `j` sends on the lines `ls` in run `u`, computed from its place in the set S of the run. -/
def Lines.sent (ls : Lines) : Ln → Option Moulin.F := fun x => (ls x).map (·.sent (Least u.parties j))
/-- The test of the own entry (C2) for party `j`, if it holds a share on the committee, and C11. C11 holds if, for each l,
the listed values `yq` of the committee lie on one polynomial of degree below T whose value at zero is the opened
difference in `y` less the weighted `dq`. -/
def State.Moved (g : Weights) (dq : Vec 5 ℤ) (y : Ln → Moulin.F) (yq : Listed G) : Prop :=
  (j ∈ G.on u.home → yq j = listed g (s.held r j).2) ∧ ∀ l, ∃ F : Polynomial Fq, F.degree < G.t u.home ∧
    F.eval 0 = ((tieOf y l).valMinAbs - weigh g dq l : ℤ) ∧ ∀ i ∈ G.on u.home, F.eval (node Fq (some i)) = yq i l
/-- Party `j` moves to the stored stage with digest `L`, tags that digest, and adds `key` to the stored shares. -/
def State.store (L : Seen G) (key : StoredShare) : State G := { s.echo r j ⟨L, .stored key⟩ with stored := (j, key) :: s.stored }
/-- The step that follows C6 on the opened values `y` with the digest `L`, chosen by the continuation. Key generation
reads the late seed and later stores the share after its tests. A batch starts to serve, and resharing reads the late
seed or, after C2 and C11, finishes. -/
def State.after (L : Seen G) (y : Ln → Moulin.F) (yq : Listed G) : Then G → X (Option (Msg × State G))
  | .rho dq db tie tee => do
    let ω := omegaOf y; let A ← call (Ora.a (rhoOf ω)); let g ← call (Ora.tie u.sid ω)
    let ls := teeLines tie tee A g db
    pure (some (.lines (ls.sent j u) (listed g (s.held r j).2), s.put r j ⟨L, .sums ls 0 (.tee (rhoOf ω) g dq 0)⟩))
  | .tee rho g dq yq => pure <| if y (.inr (.inr (.inl ()))) = 1 + Y ∧ (∀ c, (teeOf y c).val < 2 ^ 20 * q) ∧
      s.Moved r j u g dq y yq then some (.quiet, s.store r j L ⟨r, u.of, u.home, rho, reduced (teeOf y), 0, dq⟩) else none
  | .serve d dw pool => pure (some (.quiet, s.put r j ⟨L, .serving d dw pool⟩))
  | .weights d dq db tie => do
    let g ← call (Ora.tie u.sid (omegaOf y)); let ls := tieLines tie g d.v.s.1 db
    pure (some (.lines (ls.sent j u) none, s.echo r j ⟨L, .sums ls 0 (.tie g dq)⟩))
  | .tie g dq => pure <| if s.Moved r j u g dq y yq then some (.quiet, s.echo r j ⟨L, .done⟩) else none
/-- The offset dq: each entry of `a + d1`, lifted to its centred integer modulo P. -/
def shifted (a d1 : Vec 5 Moulin.Fp) : Vec 5 ℤ := fun i => (a i + d1 i).valMinAbs
/-- Stores the list `yq` from the reply to the first round of Reveal in a key generation step that waits to store. Any
other step stays as it is. -/
def Then.took (yq : Listed G) : Then G → Then G | .tee ρ g dq _ => .tee ρ g dq yq | k => k
/-- The start of a request on the stored share `key` for the attempts `ts` and the message `m`. It requires that `ts` is
nonempty, that each attempt in it is unused, and that the attempts of i_0 stay within the cap N. It then computes mu,
removes the attempts from the pool, opens a signing request whose online round 1 message is held back, and tags the
new digest. -/
def State.begin (key : StoredShare) (L : Seen G) (d : Auth Moulin.Fp) (dw : Tn → Fin 768 → Moulin.Fp) (pool : Pool) (ts : Finset Tn) (m : Bytes) :
    X (Option (Msg × State G)) :=
  let met := s.met + if lead u.parties = some j then #ts else 0
  if ts.Nonempty ∧ (∀ i ∈ ts, (pool.attempts i).isSome) ∧ met ≤ G.N then do
    let mu ← digest hash (key.pk pool.A) m
    let x (i : Tn) := if i ∈ ts then pool.attempts i else none; let L' := .request ts m :: L
    let out (i : Tn) := (x i).map fun y g => (digitLine (y.rows.digit g) (dw i) g).sent (Least u.parties j)
    pure (some (.quiet, { s.put r j ⟨L, .serving d dw { pool with attempts := fun i => if i ∈ ts then none else pool.attempts i }⟩ with
      requests := s.requests ++ [⟨j, r, L', L', m, mu, pool.A, pool.ks, d, dw, fun _ => none, 0, 0, .two x, out, none, none⟩]
      tags := (j, r, L', none) :: s.tags, met := met }))
  else pure none
/-- Party `j` of run `r` takes the reply `x` and returns what it shows and its new state. It returns none if a test fails
or the reply does not fit its stage. A shift adds a vector to the party's share of s1 modulo q and enters no digest. -/
def State.step (x : Item G) : X (Option (Msg × State G)) :=
  let L := x :: (s.place r j).seen; let old := (s.place r j).seen
  match x, (s.place r j).stage, u with
  | .sums _ _ a, .made move tee, _ => let ls := omegaLines move.ω
    pure (some (.lines (ls.sent j u) none, s.put r j ⟨L, .sums ls 0 (.rho (shifted a.1 0) a.2 move.tie tee)⟩))
  | .sums d dw _, .entered key pool, _ => pure (some (.quiet, s.echo r j ⟨L, .coms 0 (key.sigma d) (.serve d dw pool)⟩))
  | .sums d _ a, .resharing key move, _ => let ls := omegaLines move.ω
    pure (some (.lines (ls.sent j u) none,
      s.put r j ⟨L, .sums ls (key.sigma d) (.weights d (shifted a.1 d.v.s.1) a.2 move.tie)⟩))
  | .opened y yq, .sums ls σ k, _ => pure (some (.quiet, s.echo r j ⟨L, .coms y (σ + ls.sigma y) (k.took yq)⟩))
  | .coms l, .coms y σ k, _ =>
    pure <| if s.Tagged u.parties r old then some (.opening σ, s.echo r j ⟨L, .opens y l k⟩ σ) else none
  | .opens l yq, .opens y coms k, _ =>
    if s.Tagged u.parties r old (l ·) ∧ (∀ i ∈ u.parties ∩ G.C, l i = coms i) ∧ ∑ i ∈ u.parties, l i = 0 then s.after r j u L y yq k
    else pure none
  | .echo, .stored key, _ => pure <| if s.Tagged (G.on u.home) r old then
      some (.quiet, { s.put r j ⟨L, .done⟩ with reports := (j, key) :: s.reports }) else none
  | .request ts m, .serving d dw pool, .batch _ key => s.begin r j u key old d dw pool ts m
  | .shift κ, .entered key pool, _ => pure (some (.quiet, s.put r j ⟨old, .entered key { pool with ks := pool.ks + κ }⟩))
  | _, _, _ => pure none
/-- The steps of a new party in a resharing on the digest `L` of the set S, which the coordinator relays. On the first
digest it runs the test of echoes (C4) and shows its yq_il. On a later digest that extends its own, it runs C4, the
test of the own entry (C2) and C11, and then stores its share. -/
def State.follow (L : Seen G) : X (Option (Msg × State G)) := match L, (s.place r j).stage, u with
  | [.opens .., .coms _, .opened y _, .sums d _ a], .waiting, _ => if s.Tagged u.parties r L then do
      let g ← call (Ora.tie u.sid (omegaOf y))
      pure (some (.listing (listed g (s.held r j).2), s.put r j ⟨L, .listed g d (shifted a.1 d.v.s.1)⟩))
    else pure none
  | .opens _ yq :: .coms _ :: .opened y _ :: old, .listed g d dq, .reshare _ key ρ _ =>
    pure <| if old = (s.place r j).seen ∧ s.Tagged u.parties r L ∧ s.Moved r j u g dq y yq then
      some (.quiet, s.store r j L { key with run := r, home := ρ, d := d, dq := dq }) else none
  | _, _, _ => pure none

variable (c : ℕ) (a : Request G)
/-- Puts the signing request `b` at place `c` in the list of signing requests. -/
def State.request (b : Request G) : State G := { s with requests := s.requests.set c b }
/-- The party sends a round under a pad. It stores `b` at place `c` and logs a tag on the digest of `b`, as it does for an
echo, but shows nothing. -/
def State.padded (b : Request G) : Option (Msg × State G) :=
  some (.quiet, { s.request c b with tags := (b.party, b.run, b.seen, none) :: s.tags })
/-- The value w~ computed from the values `y` returned in online round 1, plus a term from `A`, the parameter row and the
opened differences. -/
def wTilde (row : Moulin.Proof.Row) (A : Mat) (tie : TestMask → Moulin.Fp) (y : Fin 256 → Moulin.F) : Digits := unpack (flat fun g => Moulin.coords (y g)) + shown row A tie
/-- The response z_j = y1 + c ks modulo q. Each entry's least nonnegative representative is read modulo P. -/
def answered (y1 ks : Vec 5 Fq) (ch : Chal) : Vec 5 Moulin.Fp := fun i => (((y1 + scale ch ks) i).val : ℕ)
/-- The row `x` with its mask set to zero. -/
def Row.unmasked {ι : Type} (x : Row ι Moulin.Fp) : Row ι Moulin.Fp := { x with mask := 0 }
/-- A party's step in signing request `a` on the reply to online round 1, 2 or 3. After round 1 it derives the challenges
and drops attempts that have none. If no attempt is left, the request ends and shows nothing. Otherwise it sends round
2 under a pad. After round 2 it sends round 3 under a pad, and after round 3 it shows round 4 with no pad. -/
def State.turn (x : Item G) : X (Option (Msg × State G)) := let L := x :: a.seen; let least := Least u.parties a.party
  match x, a.attempts with
  | .two y, .two ts => do
    let picks ← each 8 fun b => each 4 fun i => (ts (b, i)).elim (pure none) fun t =>
      Option.map (·.c) <$> pickOffset u.row hash a.A a.mu (wTilde u.row a.A t.rows.test.tie (y (b, i)))
    let next (i : Tn) : Option Tested := (ts i).bind fun t => (uncurry picks i).map fun ch =>
      ⟨∑ g, (digitLine (t.rows.digit g) (a.dw i) g).sigma (y i g), testLine t.rows.test u.row ch a.d.v, t.rows.cell,
        t.rows.cover, t.y1⟩
    let b := { a with seen := L, picks := uncurry picks, W := y }
    pure <| if ∀ i, next i = none then some (.quiet, s.request c { b with attempts := .done })
      else s.padded c { b with attempts := .three next, out3 := (L, fun i => (next i).map (·.test.sent least)) }
  | .three y, .three ts => pure <| s.padded c { a with
      seen := L, testVal := y, attempts := .four fun i => (ts i).map fun t => ⟨fun g => (t.cover g).unmasked, t.y1⟩
      out4 := (L, fun i => (ts i).map fun t =>
        t.σ + t.test.sigma (y i) + (cellLine t.cell u.row (Moulin.coords (y i) 0)).sigma 0 - phi t.cover) }
  | .four y, .four ts => pure (some (.cover fun i => (ts i).bind fun t => (a.picks i).map fun ch =>
      answered t.y1 a.ks ch + coverOn t.cover (y i), s.request c { a with seen := L, attempts := .done }))
  | _, _ => pure none
/-- Shows the oldest held message of signing request `a` with no pad. The message belongs to online round 1, 2 or 3, and
it shows only once each honest party of the set has tagged the digest it was sent on. -/
def State.unpad : Option (Msg × State G) := match a.out2, a.out3, a.out4 with
  | some v, _, _ => if s.Tagged u.parties a.run a.start then some (.digits v, s.request c { a with out2 := none }) else none
  | none, some (L, v), _ => if s.Tagged u.parties a.run L then some (.values v, s.request c { a with out3 := none }) else none
  | none, none, some (L, v) => if s.Tagged u.parties a.run L then some (.values v, s.request c { a with out4 := none }) else none
  | none, none, none => none

/-- A value of type `V` for each pair of parties, drawn as a uniform stream and used to build pads. -/
abbrev Streams (G : Setup) (V : Type) := Party G → Party G → V
/-- The pad of party `j` over the honest parties of `P`. For each honest party i, it adds the stream for the pair when `j`
comes before i and subtracts it when i comes before `j`, so the pads of honest parties sum to zero. -/
def pad {V : Type} [AddCommGroup V] (π : Streams G V) (P : Finset (Party G)) (j : Party G) : V :=
  ∑ i ∈ P \ G.C, if j < i then π j i else if i < j then -π i j else 0
/-- The first messages of a new session, one for each honest party of S. The value is none if the call was refused. -/
abbrev Firsts (G : Setup) := Option (Party G → Option First)
/-- Starts the session `u` under the next number. Each honest party of S shows its first message, and each honest party
takes its stage while corrupt parties stay idle. -/
def State.start (first : Party G → First) (stage : Party G → Stage G) : Firsts G × State G :=
  (some fun j => if j ∈ u.parties \ G.C then first j else none, { s with
    runs := s.runs ++ [u], place := update s.place s.runs.length fun j => ⟨[], if j ∈ G.C then .idle else stage j⟩ })
/-- Records the values `held` of the parties of a key generation or resharing under the number of the run that is about to
start. The run is listed as fair if `fair` holds. -/
def State.keep (fair : Prop) (held : Party G → Held) : State G :=
  { s with held := update s.held s.runs.length held, fair := if fair then s.runs.length :: s.fair else s.fair }
/-- For each index l, the points dealt to the committee and the value `Y l` at zero lie on one polynomial of degree below
the threshold T. -/
def Named.OneCurve (N : Named G) (Y : Fin 6 → Moulin.Fp) : Prop := ∀ l, ∃ F : Polynomial Moulin.Fp, F.degree < G.t N.ρ ∧ F.eval 0 = Y l ∧
  ∀ i ∈ G.on N.ρ, F.eval (node Moulin.Fp (some i)) = N.y i l
/-- The run on `N` is fair if a toss 4 that some call drew for committee N.ρ is the toss of `N`. The values of that call
must agree with `v` at the common point and at each honest party of the committee. -/
def State.Fair (N : Named G) (v : Points G) : Prop :=
  ∃ w, (N.ρ, w, N.g) ∈ s.tosses ∧ w none = v none ∧ ∀ i ∈ G.on N.ρ \ G.C, w (some i) = v (some i)
/-- The values fq(i) and bq(i) modulo q that party `i` holds after dealing by the parties `P`, with its offsets added. -/
def Named.heldQ (N : Named G) (P : Finset (Party G)) (x : WideInputs G) (i : Party G) : Mv Fq :=
  ∑ j ∈ P, x.at (G.t N.ρ) j (some i) + N.offq i
/-- Returns the first honest party i_0 and the program's result if a key generation on `N` passes the final check, C9 and
the cap on key generations. Otherwise it returns none. -/
def State.canKeygen (N : Named G) : Option (Party G × KeygenOut G (Sh G)) := do
  let P := G.on N.ρ; let c := keygen G N.ρ N.g; let h ← lead P; let o ← N.x.out c
  if s.made < G.R ∧ N.Fits P c (·.deal) N.x ∧ N.OneCurve o.deal.Y then some (h, o) else none
/-- Starts a key generation on committee `ρ` with session identifier `sid`, records the values `held`, lists the run as
fair if `fair` holds, and counts the key generation. Each honest party shows only its share conversion message `two
j`. Each honest party of the committee takes its shares `own j` for share conversion and for the values of T, and all
other parties stay idle. -/
def State.addKeygen (ρ : ℕ) (sid : Dig) (fair : Prop) (held : Party G → Held) (own : Party G → Conversion Moulin.Fp × Image Moulin.Fp) (two : Party G → Mv Moulin.Fp) :
    Firsts G × State G := { s.keep fair held with made := s.made + 1 }.start (.keygen s.made ρ sid) (fun j => ⟨0, fun _ => none, two j⟩)
  fun j => if j ∈ G.on ρ then .made (own j).1 (own j).2 else .idle
/-- The test of the task (C1) on a stored share. `P` lies in the share's committee and has at least T parties, and each
honest party of `P` stores the share. -/
def State.Takes (P : Finset (Party G)) (key : StoredShare) : Prop :=
  P ⊆ G.on key.home ∧ G.t key.home ≤ #P ∧ ∀ j ∈ P \ G.C, (j, key) ∈ s.stored
/-- Gives the first honest party i_0 of `P` and the engine's output, if the checks pass. The checks are that the cap on
batches allows another batch, `P` passes the test of the task (C1) for `key` and is small enough for the parameter
row, `nb` lies between 1 and 8, and `x` passes the final check. -/
def State.canBatch (P : Finset (Party G)) (key : StoredShare) (nb : ℕ) (x : Script G) : Option (Party G × Batch (Sh G)) := do
  let c := batch (G.cls key.home).row nb; let h ← lead P; let o ← x.out c
  if s.batches < G.B ∧ s.Takes P key ∧ #P ≤ most (G.cls key.home) ∧ 1 ≤ nb ∧ nb ≤ 8 ∧ x.True P c then some (h, o) else none
/-- The message L_i sh_i - M of loading that party `j` sends for the stored share `key` with the set `P`. It is the
weighted share of `j`, plus the pad of `j` from the streams `π`, less `k`. -/
def State.entry (P : Finset (Party G)) (key : StoredShare) (π : Streams G (Auth Moulin.Fp)) (j : Party G) (k : Auth Moulin.Fp) : Auth Moulin.Fp :=
  weight Moulin.Fp P j • s.sh key j + pad π P j - k
/-- The message Lift(x) - mw of loading for one attempt, computed from the party's shares `y` and the dithers `dth`. It
gives the values sent, e_j and y1_j, where e_j is not the dither but the centred residue that Lift leaves on the mask of the test row and `dth`. -/
def Attempt.third (y : Attempt Moulin.Fp) (row : Moulin.Proof.Row) (A : Mat) (dth : Pair) : Third :=
  let e := residue row (nonce y.test.mask) dth
  ⟨pack (enc' 14 (Common.image A (dth + e))) - flat fun g => (y.digit g).mask, e, modq (dth + e).1⟩
/-- Starts a batch session on `key` for `P`. Each honest party shows the message L_i sh_i - M of loading with its pad, and
for each attempt the message Lift(x) - mw of loading with e_j. It keeps `A`, its weighted and padded share of s1
modulo q, and its attempts. -/
def State.addBatch (P : Finset (Party G)) (key : StoredShare) (A : Mat) (π : Streams G (Auth Moulin.Fp)) (π' : Streams G (Vec 5 Fq))
    (own : Party G → Batch Moulin.Fp) (three : Party G → Tn → Attempt Moulin.Fp → Third) : Firsts G × State G :=
  { s with batches := s.batches + 1 }.start (.batch P key)
    (fun j => ⟨s.entry P key π j (own j).entry.k,
      fun i => ((own j).attempts i).map fun y => ((three j i y).sent, (three j i y).e), 0⟩)
    fun j => if j ∈ P then .entered (own j).entry.key ⟨A, weight Fq P j • s.sq key j + pad π' P j,
      fun i => ((own j).attempts i).map fun y => ⟨y, (three j i y).y1⟩⟩ else .idle
/-- Returns i_0 and the program's result if a resharing of `key` from `P` to committee N.ρ passes the test of the task
(C1), C9, the final check and the cap on resharings. The new committee must differ from the old one and share its
parameter row. -/
def State.canReshare (P : Finset (Party G)) (key : StoredShare) (N : Named G) : Option (Party G × ReshareOut G (Sh G)) := do
  let c := reshare G N.ρ N.g; let h ← lead P; let o ← N.x.out c
  if s.reshares < G.Rh ∧ s.Takes P key ∧ N.ρ ≠ key.home ∧ G.cls N.ρ = G.cls key.home ∧ N.Fits P c (·.deal) N.x ∧
    N.OneCurve o.deal.Y then some (h, o) else none
/-- Starts a resharing of the stored share `key` from the set `P` to committee `ρ` with session identifier `sid`. It
records the values `held` of the parties, lists the run as fair if `fair` holds, and counts the resharing. Each honest
party of `P` shows the message L_i sh_i - M of loading and its share conversion message `two j`, and it sends no
message Lift(x) - mw of loading. Each other honest party of committee `ρ` waits for the relayed digest. -/
def State.addReshare (P : Finset (Party G)) (key : StoredShare) (ρ : ℕ) (sid : Dig) (fair : Prop) (π : Streams G (Auth Moulin.Fp)) (held : Party G → Held)
    (own : Party G → Loading Moulin.Fp × Conversion Moulin.Fp) (two : Party G → Mv Moulin.Fp) : Firsts G × State G :=
  { s.keep fair held with reshares := s.reshares + 1 }.start (.reshare P key ρ sid)
    (fun j => ⟨s.entry P key π j (own j).1.k, fun _ => none, two j⟩)
    fun j => if j ∈ P then .resharing (own j).1.key (own j).2 else if j ∈ G.on ρ then .waiting else .idle
/-- The distribution of the dithers of the message Lift(x) - mw of loading for the parameter row `row`. It makes one
independent draw for each party and each attempt. -/
def dithers (G : Setup) (row : Moulin.Proof.Row) : PMF (Party G → Tn → Pair) :=
  each G.n fun _ => uncurry <$> each 8 fun _ => each 4 fun _ => dither row

/-- The adversary's calls: it queries the random oracles, draws toss 4 on named values, and asks for key generation, a
signing batch or resharing, each of which runs the final check. It also gives a reply to a party in a session,
forwards the digest of S to a new party, gives a reply to a signing request or asks for that request's next message,
and reads the digests and the log. -/
inductive Call (G : Setup)
  | ora (z : Ora) | toss (ρ : ℕ) (v : Points G) | keygen (N : Named G)
  | batch (P : Finset (Party G)) (key : StoredShare) (nb : ℕ) (x : Script G) | reshare (P : Finset (Party G)) (key : StoredShare) (N : Named G)
  | net (r : ℕ) (j : Party G) (x : Item G) | relay (r : ℕ) (j : Party G) (L : Seen G) | turn (c : ℕ) (x : Item G)
  | unpad (c : ℕ) | look
/-- The answer to each call. Oracle queries return the oracle's answer and toss 4 returns the toss or nothing. A new
session returns its first messages, a step returns a party's message or nothing, and a read returns all digests, the
digests of signing requests with their party and session, and the log. -/
abbrev Call.Reply : Call G → Type
  | ora z => z.Ans | toss .. => Option Toss | keygen _ | batch .. | reshare .. => Firsts G
  | net .. | relay .. | turn .. | unpad _ => Option Msg
  | look => (ℕ → Party G → Seen G) × List (Party G × ℕ × Seen G) × List (Tag G)
/-- Whether the call is a query to a random oracle. -/
def Call.isOra : Call G → Bool | ora _ => true | _ => false
/-- Turns a step that may fail into a reply and a state. A failed step shows nothing and keeps the state. -/
def State.tried (p : X (Option (Msg × State G))) : X (Option Msg × State G) := (fun o => (o.map (·.1), o.elim s (·.2))) <$> p
/-- Runs the step `f` on session `r`. The step fails if there is no such session, and a failed step leaves the state
unchanged. -/
def State.inRun (f : Run G → X (Option (Msg × State G))) : X (Option Msg × State G) := s.tried (s.runs[r]?.elim (pure none) f)
/-- Runs `f` on signing request number `c` and on its run. An unknown request shows nothing and leaves the state
unchanged. -/
def State.inRequest (f : Run G → Request G → X (Option (Msg × State G))) : X (Option Msg × State G) :=
  s.requests[c]?.elim (pure (none, s)) fun a => s.inRun a.run (f · a)
/-- Draws toss 4 uniformly and logs it with the committee `ρ` and the values `v`. The call is refused once the cap on
tosses is reached. -/
def State.toss (ρ : ℕ) (v : Points G) : X (Option Toss × State G) :=
  if s.tosses.length < G.coins then (fun g => (some g, { s with tosses := (ρ, v, g) :: s.tosses })) <$> sample (unif Toss)
  else pure (none, s)
/-- The view that the adversary may ask for. It holds each party's digest in each run, the party, run and digest of each
signing request, and the log of tags. -/
def State.look : (Call.look : Call G).Reply := (fun r j => (s.place r j).seen, s.requests.map fun a => (a.party, a.run, a.seen), s.tags)
/-- The game's answer to a call, with the new state. Oracle queries pass through, and steps act on the session or signing
request that they name. Key generation, a batch or resharing returns none and keeps the state if a check fails.
Otherwise it draws again the shares and masks that the call names for the first honest party i_0, keeps those that it names for all others, and starts the session. -/
def answer : (x : Call G) → State G → X (x.Reply × State G)
  | .ora z, s => (·, s) <$> call z
  | .look, s => pure (s.look, s)
  | .toss ρ v, s => s.toss ρ v
  | .net r j x, s => s.inRun r fun u => s.step r j u x
  | .relay r j L, s => s.inRun r fun u => s.follow r j u L
  | .turn c x, s => s.inRequest c fun u a => s.turn u c a x
  | .unpad c, s => s.inRequest c fun u a => pure (s.unpad u c a)
  | .keygen N, s => do
    let some (h, o) := s.canKeygen N | pure (none, s)
    let P := G.on N.ρ
    let o' ← sample (N.again P h (keygen G N.ρ N.g) (·.deal) o); let x ← sample (N.loose.redraw h N.ρ)
    pure (s.addKeygen N.ρ N.rid (s.Fair N (o.deal.holds P N.off))
      (fun j => (fun p => o'.deal.holds P N.off (some j) (.inl p) + o'.Δ p, N.heldQ P x j))
      (fun j => (o'.move.map (share P j), o'.tee.map (share P j)))
      fun j => (o'.move.map (share P j)).sent (Least P j) (x.wide j))
  | .batch P key nb x, s => do
    let some (h, o) := s.canBatch P key nb x | pure (none, s)
    let row := (G.cls key.home).row
    let o' ← sample (x.again P h (batch row nb) o); let A ← call (Ora.a key.rho)
    let (π, π') ← sample (unif _); let dth ← sample (dithers G row)
    pure (s.addBatch P key A π π' (fun j => o'.map (share P j)) fun j i y => y.third row A (dth j i))
  | .reshare P key N, s => do
    let some (h, o) := s.canReshare P key N | pure (none, s)
    let o' ← sample (N.again P h (reshare G N.ρ N.g) (·.deal) o); let x ← sample (N.loose.redraw h N.ρ)
    let π ← sample (unif _)
    pure (s.addReshare P key N.ρ N.rid (s.Fair N (o.deal.holds P N.off)) π
      (fun j => (fun p => o'.deal.holds P N.off (some j) (.inl p), N.heldQ P x j))
      (fun j => (o'.entry.map (share P j), o'.move.map (share P j)))
      fun j => (o'.move.map (share P j)).sent (Least P j) (x.wide j))

/-- The adversary's final output. It names a stored share by its place in the list of stored shares, newest first, and
gives either a message `m` with a signature or a key pair. -/
inductive Claim | forged (no : ℕ) (m : Bytes) (σ : Sig) | found (no : ℕ) (s : Pair)
/-- The request `a` lies in a run of key number `of`, its set has at least one honest party, and each honest party of the
set has tagged the first digest of the request. The message of the request then counts as signed under that key. -/
def State.Signs (of : ℕ) : Prop := ∃ u ∈ s.runs[a.run]?, u.of = of ∧ (u.parties \ G.C).Nonempty ∧ s.Tagged u.parties a.run a.start
/-- Decides a claim. A forgery wins if the verifier accepts it under the public key of the named stored share and `New`
holds of the share, the message and its mu. A key claim wins if the pair lies in the range of the distribution of
secret keys and has the share's T as its image under the matrix A that ExpandA gives at rho. -/
def verdict (New : State G → StoredShare → (m mu : Bytes) → Prop) : Claim → State G → X Bool
  | .forged no m σ, s => s.stored[no]?.elim (pure false) fun x => do
    let pk := x.2.pk (← call (Ora.a x.2.rho)); let ok ← verify hash pk m σ; let mu ← digest hash pk m
    pure (decide (ok ∧ New s x.2 m mu))
  | .found no k, s => s.stored[no]?.elim (pure false) fun x => (fun A => decide (Box.Finds A x.2.T k)) <$> call (Ora.a x.2.rho)
/-- No signing request that counts as signed under the key number of the stored share carries the message `m`. -/
def Unsigned (s : State G) (key : StoredShare) (m _ : Bytes) : Prop := ∀ a ∈ s.requests, s.Signs a key.of → a.m ≠ m
/-- No signing request that counts as signed under the key number of the stored share has the digest `mu`. -/
def Unmet (s : State G) (key : StoredShare) (_ mu : Bytes) : Prop := ∀ a ∈ s.requests, s.Signs a key.of → a.mu ≠ mu
abbrev Attacker (G : Setup) (α : Type) := Unit → Prog (Call G) Call.Reply α
def game {α : Type} (last : α → State G → X Bool) : Game Unit (Call.Reply (G := G)) α := .on Ora.law (pure ((), .init)) answer last
end MoulinUnaided.Box
