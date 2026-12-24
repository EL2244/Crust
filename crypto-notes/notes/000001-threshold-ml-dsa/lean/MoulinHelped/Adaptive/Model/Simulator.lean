import MoulinHelped.Adaptive.Model.Game
import MoulinHelped.Adaptive.Model.Moves
import MoulinHelped.Adaptive.Model.Solver
/-! # The simulator for falls during the game

The simulator runs the adversary once and plays all parties that have not fallen by the game's own steps, but for their messages in rounds
of four. As the static simulator does, it moves the secrets of a key generation or batch at the first commit and, in six rounds, before the
openings of w, v and b. Each move is a value times the polynomial V that is 1 at 0 and 0 at the points of the parties that have fallen so far.
In a key generation the key moves to 0, while the blinding value, the tag key, the masks of the tags and the values of the tag test move to
uniform values. The tags and their test then run as in the game, and nothing moves in a resharing. In a batch the MAC keys and masks move to 0.

When party j falls, its points carry a part of these moves that its streams do not explain. So in each key generation and batch of its committee
that has passed its commit point the simulator moves the hidden streams first. The points of the outputs move by the session's total times the
old V less the new V, which is 0 at 0 and at the parties that fell before j. Masks of the check and blinds move so that each list stays, and pads move so that
each padded message stays. If j is among the f + 1 holders whose dithers the ideal signer's dither replaces, or holds its wide masks, these roles
pass to other holders. A share of the deposit holds products of the points at the commit point under a pad, and these points now take a part of
the later moves. So once a party has formed its share, the pads after the commit point move too, and each share stays. Then j's own streams,
dithers and wide masks give its messages and its points.

In a round of four each message of a signer that stands is uniform, but the last one. It brings the sum to that of all their terms after the
ideal signer's calls, plus a mask that stands for what the MACs add. The calls come as the first three rounds close. Their moves are kept apart
from the points. The sum of round 4 reads each single share of z, so at a fall the points take these moves times the old V less the new V, and
the streams move by the same amount. When j falls, one stream that it shares with a signer that stands takes the value that explains j's
message. If j had not sent and all others had, the sum closes at the fall: the fall makes the calls of this round, and this stream brings the
others' messages to the sum. The draws for rounds of four lie in the draws of the batch, by party, first attempt and round, and each is set to 0
when it is used.

No set of parties is guessed. The set P below serves the proof alone, and the simulator has P empty. The simulator extracts nothing. It tests
whether transcripts are equal, as the game does, and the mask compares the sums that the coordinator reports in rounds of four with the true
sums. It programs no oracle since streams are ideal here: it rewrites streams, dithers, wide masks and the streams for pads after their use,
which on bytes needs programmed oracles. The patch solves no general system. It is given by formulas, here, in `Model/Solver` (the move of the
dealt values), `Model/Moves` (moves of deals, pads and covers) and `Model/Course` (the course of a run). These also read the terms of the check
and the views of a session in `Static/Model` (CheckTerms, PackedSteps and Steps), and two definitions in shared proof files: coefW in
`MoulinMajority/Proof/AlgFit` (coefficients of Lagrange polynomials) and sqrtLow in `Moulin/Proof/Signer/Whole/Prep` (a square root mod P, which the protocol
itself takes). The composition of layers in `Further` reads nest, right and laws in `Common/OracleGames/Proof`. A fall passes over the committed
sessions of all committees, and it patches once each key generation and batch of its own committee. It then passes over the transcripts of all
rounds of four, and patches once each of them in which the party is a signer. Work is not counted here.
`Adaptive/Counted` counts it for programs that store their tables. -/
open Common Moulin Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α : Type}

/-- All that the simulator draws for one session: streams, each party's dithers and wide masks, further pads, uniform secrets, and the
excess of f + 1 dithers over the ideal signer's dither. For each party, first attempt and round of four there are streams for pads, a
uniform message and a uniform mask. -/
structure Coins (G : Setup) where
  (T : Table G) (dith : Party G → Fin 64 → Pair) (wide : Party G → Fin 1301 → ℤ) (π : Table G) (u : Fin 3 → Fin 2968 → Twin) (R : Party G → Fin 32 → Pair)
  (round : Party G → Fin 32 → Fin 4 → Table G × (Fin (2 ^ 21) → Twin) × (Fin (2 ^ 21) → Twin))
/-- The draws for rounds of four take finitely many values. -/
instance : Fintype (Party G → Fin 32 → Fin 4 → Table G × (Fin (2 ^ 21) → Twin) × (Fin (2 ^ 21) → Twin)) :=
  have : Finite Twin := inferInstance; have : Finite (Table G) := inferInstance; .ofFinite _
/-- Their distribution. -/
def coinLaw (G : Setup) : PMF (Coins G) := do
  pure ⟨← unif _, ← each G.n fun j => each 64 fun _ => dither (G.roundingRow (G.committee j)),
    ← each G.n fun _ => each 1301 fun _ => Moulin.Sampler.wide (13, 0), ← unif _, ← unif _,
    ← each G.n fun j => each 32 fun _ => (Task.keygen (G := G) (G.committee j)).excess, ← unif _⟩
/-- What the simulator keeps of a session that has passed its commit point: the number of its streams, its holders, the move of its secrets at
the first commit and their total move, the secrets after the moves, and the wide masks that stand for the ideal signer's replies. -/
structure Moved (G : Setup) where (k : ℕ) (crew : Finset (Party G)) (first total secret : OutputShares) (own : Vals)
/-- The draws of all sessions, oldest first, and the records of those that have passed. For rounds of four: the uniform value for the mask
of each transcript, each message less its pads with parties that count as corrupt, the true sum of each round that has closed, and what
the calls have added to the secrets of each batch. -/
structure Notes (G : Setup) where
  (coins : List (Coins G)) (moved : List (Moved G)) (masks : Transcript G → Vals := 0) (sent : Transcript G → Party G → Vals := 0)
  (sums : Transcript G → Vals := 0) (extra : ℕ → OutputShares := 0)
/-- Programs of the simulator. -/
abbrev Sims (G : Setup) := StateT (Notes G) OverIdeal
/-- Wide integers as values in both fields. -/
def wideOf (v : Fin 1301 → ℤ) : Vals := fun k => (nth v k : ℤ)
/-- Each run that has its streams names those that it shares with the parties of D, where F have fallen. -/
def World.frozen (w : World G) (F D : Finset (Party G)) : World G := letI := Bad.of F; { w with runs := w.runs.map fun a =>
  { a with own := ({ a.own.1 with named := fun i => if a.transcript.past ≠ [] ∧ (i ∈ D ∨ a.party ∈ D) then some ((w.own a).streams i) else a.own.1.named i }, a.own.2) } }

/-- The polynomial that is 1 at 0 and 0 at the members of committee ρ in D, at party i. -/
def zeroOn (D : Finset (Party G)) (ρ : ℕ) (i : Party G) : Twin := letI := Bad.of D; vanishing ρ i

section
variable [Bad]
/-- The calls at the first commit of a session, and the record that they give. -/
def Sim.opening (w : World G) (a : PrepRun G) (κ : PrepResult G) (k : ℕ) (ω : Coins G) : OverIdeal (Moved G) := do
  let t := a.transcript.task; let tot := w.secrets a κ
  let some h := (t.holders \ G.corrupt).min | pure ⟨k, t.holders, 0, 0, 0, 0⟩
  match t with
  | .keygen ρ => do
    let of := (← call (IdealSigner.Call.key (G.params ρ))).getD 0
    let D := (← under of (.mask 0 (a.transcript.reply 1).sid)).getD 0; let c := (← under of (.seed 0)).getD 0
    let Xi := (← under of (.sums 0)).getD 0; let (b, Tz) := (← under of .publish).getD ((false, false), 0)
    let aim : OutputShares := fun
      | .testBits => ofP (nth ![b.1.toNat, b.2.toNat]) | .seedCoin => ofP (nth c) | .quotient => ofP ((q : Fp)⁻¹ • nth Tz)
      | .tieMask => cut (21, 1301) (nth (ω.u 0)) | .macKeys => cut (2968, 1328) (nth (ω.u 1)) | .tagTest => cut (56, 112) (nth (ω.u 2)) | _ => 0
    pure ⟨k, t.holders, aim - tot, aim - tot, aim, fun n => (if n < 1280 then -nth D n else nth Xi (n - 1280) : ℤ)⟩
  | .batch S key K => do
    let o := (w.peerRun a.transcript h).elim ⟨0, 0, 0⟩ w.own; let c := candidateOf t (a.transcript.reply 3)
    let R : Fin 32 → Pair := if e : S.Nonempty then ω.R (S.min' e) else 0
    let ρ (τ : ℕ) := nth R τ - w.otherDithers a.transcript h (c τ)
    let _ ← each (K.attempts / 4) fun b => (·.isSome) <$> under key.keyNo (.use (.block (8 * w.committed.length + b) fun i =>
      both (fun n => (tot (.nonce (4 * b + i)) n).1 - t.plan.additiveShare t h o (2816 * c (4 * b + i) + n)) - unlift t.row (ρ (4 * b + i))))
    let aim : OutputShares := fun
      | .keyMask => cut (2816, 0) (nth (ω.u 0))
      | .nonce τ => if (κ.revealed τ).isSome then ofQ fun n => (tot (.nonce τ) n).2 - (flat (t.plan.roundedShare t h o (c τ) - ρ τ) n : ℤ) else 0
      | _ => 0
    pure ⟨k, t.holders, aim - tot, aim - tot, aim, 0⟩
  | .reshare .. => pure ⟨k, t.holders, 0, 0, 0, 0⟩
/-- What a party adds to its outputs as it passes the commit point. The least holder that counts as honest holds the wide masks that stand
for the ideal signer's replies. -/
def Moved.added (y : Moved G) (ω : Coins G) (t : Task G) (j : Party G) : OutputShares := if t.receivers ≠ ∅ then 0 else
  vanishing t.committee j • y.total + Pi.single .pad (padOver j (y.crew \ G.corrupt) (fun i => (ω.π j i, ω.π i j)) .online) +
    Pi.single .wideMask (if t.attempts ≠ 0 then 0 else if t.IsLeader j then y.own else wideOf (ω.wide j))
/-- The calls before the opening of w, of v or of b, and the move that they give. The move for z keeps the image of the nonce. -/
def Sim.step (key : KeyInfo) (a : OnlineRun G) (request : List ℕ × Bytes) (secret : OutputShares) (x : Step) (M : Mat) : OverIdeal OutputShares := do
  let no := a.own.1; let (ts, msg) := request
  let v ← each 32 fun τ => let b := 8 * no + τ / 4; let i := Fin.ofNat 4 τ
    match x with
    | .w A img => if τ.val ∈ ts then (·.elim 0 fun w => Pi.single (.nonce τ) (ofQ (flat (0, w)))) <$>
        under key.keyNo (.use (.commit b i msg (imageOf A (fun n => (secret (.nonce τ) n).2) + img τ))) else pure 0
    | .testValue c => (c τ).elim (pure 0) fun c => (·.elim 0 fun testVal => Pi.single (.noise τ) (ofP (Pi.single 0 testVal))) <$>
        under key.keyNo (.use (.test b i c))
    | .accept testVal => (testVal τ).elim (pure 0) fun testVal => (·.join.elim 0 fun z => Pi.single (.nonce τ) (ofQ (flat (z, -M.app z))) +
        ((List.range 120).find? (Admitted a.transcript.task.row testVal ·)).elim 0 fun n => Pi.single (.noise τ) (ofP (Pi.single (1 + n) 1))) <$>
        under key.keyNo (.use (.release b i))
    | _ => pure (0 : OutputShares)
  pure (∑ τ, v τ)
/-- Before a step of a session of six rounds, the move goes to all points of the batch and to its record. -/
def Sim.ahead (a : OnlineRun G) (x : Step) (s : State G) : Sims G (State G) := fun n => do
  let .batch _ key _ := a.transcript.task | pure (s, n)
  let some y := n.moved[a.own.1]? | pure (s, n)
  let M ← if x matches .accept _ then viaIdeal (call (Ora.a key.rho)) else pure 0
  let v ← Sim.step key a (a.transcript.past.getD 1 {}).request y.secret x M
  pure ({ s with runs := s.runs.map fun b => if b.own.1 = a.own.1 then { b with own := (b.own.1, b.own.2 + vanishing key.committee b.party • v) } else b },
    { n with moved := n.moved.set a.own.1 { y with total := y.total + v, secret := y.secret + v } })
/-- What the MACs add to the sum of a round: uniform masked gaps of w and of v, verdicts that are 0 if w and its gap are true, and a
mask on z that is 0 if w, v and the gap of v are true and the attempt is accepted. -/
def Notes.mask (n : Notes G) (d : Transcript G) (secret : OutputShares) (x : Step) : Vals := let u := n.masks d; let m := 8 * #d.task.signers
  let e (k : ℕ) := (d.past.getD k {}).sum - n.sums ⟨d.task, d.past.drop (k + 1)⟩
  let ts (k : ℕ) := (d.past.getD k {}).request.1; let W (k τ : ℕ) := ∀ g < 1536, (e k (1536 * (ts (k + 1)).idxOf τ + g)).2 = 0
  match x with
  | .testValue c => cut (0, 8 * ((ts 1).filter (c · ≠ none)).length) u
  | .accept testVal => let l := (ts 2).filter (testVal · ≠ none); cut (4 * l.length, m * l.length) fun k =>
      ((u k).1, if W 1 (l.getD (k / m) 0) ∧ ∀ g < 8, (e 0 (8 * (k / m) + g)).2 = 0 then 0 else (u k).2)
  | .release testVal => let l := (ts 3).filter (testVal · ≠ none); cut (1280 * l.length, 0) fun k => let b := k / 1280; let τ := l.getD b 0
      if W 2 τ ∧ (e 1 b).1 = 0 ∧ (∀ g < 4, (e 0 (4 * b + g)).1 = 0) ∧
        ∑ i ∈ range 120 with Admitted d.task.row ((testVal τ).getD 0) i, (secret (.noise τ) (1 + i)).1 = 1 then 0 else u k
  | _ => 0
/-- The round on the transcript of run a closes with the step f. It gives the sum of the messages of all signers that count as honest. -/
def Sim.close (a : OnlineRun G) (f : Outgoing G OutputShares) (s : State G) : Sims G Vals := fun n => do
  let d := a.transcript; let no := a.own.1
  let .batch _ key _ := d.task | pure (0, n)
  let some y := n.moved[no]? | pure (0, n)
  let M ← if f.step matches .accept _ then viaIdeal (call (Ora.a key.rho)) else pure 0
  let v ← Sim.step key a (d.past.headD {}).request (y.secret + n.extra no) f.step M
  let extra := n.extra no + v; let mask := n.mask d (y.secret + extra) f.step
  pure (∑ i ∈ d.task.signers \ G.corrupt, (f.body (additiveShares d.task i (s.sharesOf no i + vanishing d.task.committee i • extra))).sum + mask,
    { n with extra := update n.extra no extra, sums := update n.sums d ((f.body (update (y.secret + extra) .part 0)).sum + mask) })
/-- The message of a signer that counts as honest, where u is uniform and x is its pad with all others. -/
def Sim.say (u : Vals) (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) : Sims G (Vals × State G) := do
  let d := a.transcript
  let y ← if s.Last a then (do let S ← Sim.close a f s; pure (S - ∑ i ∈ (d.task.signers \ G.corrupt).erase a.party, (← get).sent d i)) else pure u
  modify fun n => { n with sent := update n.sent d (update (n.sent d) a.party y) }
  pure (s.formed a f (y + x))
end
/-- The place of the draws for the next round of run a, among those of its party: its first attempt and the number of the round. -/
def OnlineRun.place (a : OnlineRun G) : Fin 32 × Fin 4 :=
  (.ofNat 32 ((a.transcript.past.getD a.log.length {}).request.1.headD 0), .ofNat 4 a.log.length)
/-- Reads these draws, and puts back what k leaves of them. -/
def Sim.spend (a : OnlineRun G) (k : Table G × (Fin (2 ^ 21) → Twin) × (Fin (2 ^ 21) → Twin) → Table G × (Fin (2 ^ 21) → Twin) × (Fin (2 ^ 21) → Twin)) :
    Sims G (Table G × (Fin (2 ^ 21) → Twin) × (Fin (2 ^ 21) → Twin)) := fun n =>
  pure <| (n.moved[a.own.1]?.bind fun y => n.coins[y.k]?.map (y.k, ·)).elim (0, n) fun y => let v := y.2.round a.party a.place.1 a.place.2
    (v, { n with coins := n.coins.set y.1 { y.2 with round := update y.2.round a.party (update (y.2.round a.party) a.place.1
      (update (y.2.round a.party a.place.1) a.place.2 (k v))) } })
/-- A round on the streams π, where u is uniform. A party of D that stands follows the game. -/
def Sim.roundAt (F D : Finset (Party G)) (u : Vals) (π : Table G) (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) :
    Sims G (Vals × State G) :=
  if a.party ∈ D then pure (@State.roundOn G (Bad.of F) π a f x s)
  else @Sim.say G (Bad.of D) u a f (x + padAmong π (insert a.party ((a.transcript.task.signers ∩ D) \ F)) a.party) s
/-- The rounds of four, where F have fallen and the parties of D count as corrupt. -/
def Sim.roundsAt (F D : Finset (Party G)) : Rounds G (Sims G) where
  fresh a := do
    let v ← Sim.spend a fun v => (0, v.2.1, 0)
    modify fun n => { n with masks := update n.masks a.transcript (nth v.2.2) }
    pure v.1
  pad π a f x s := do let v ← Sim.spend a fun v => (v.1, 0, v.2.2); Sim.roundAt F D (nth v.2.1) π a f x s

/-- The hooks, where the moves are 0 at the parties of D. Wide masks come with the outputs. -/
def Sim.hooksAt (D : Finset (Party G)) : Hooks G (Sims G) :=
  ⟨fun p n => (·, n) <$> viaIdeal p, fun _ => pure 0, @Sim.ahead G (Bad.of D), fun _ _ _ s => pure (0, s)⟩
/-- The surroundings of the steps, where F have fallen and the moves are 0 at the parties of D. -/
def Sim.modeAt (F D : Finset (Party G)) : Mode G (StateT (State G) (Sims G)) where
  table _ s n := (fun ω => ((ω.T, s), { n with coins := n.coins ++ [ω] })) <$> sample (coinLaw G)
  dither w a s n := pure ((((w.index a.transcript).bind (n.coins[·]?)).elim 0 fun ω => nth (ω.dith a.party), s), n)
  takes t j s := pure ((s.share t j).isSome, s)
  firstCommit w a κ s n := ((w.index a.transcript).bind fun k => n.coins[k]?.map (k, ·)).elim (pure ((0, s), n)) fun y =>
    (fun v => ((0, s), { n with moved := n.moved ++ [v] })) <$> @Sim.opening G (Bad.of D) (w.frozen F D) a κ y.1 y.2
  enter e s n := letI := Bad.of F
    State.enter (Sim.hooksAt D) { e with out := e.out + (n.moved[e.runNo]?.bind fun y => n.coins[y.k]?.map fun ω =>
      @Moved.added G (Bad.of D) y ω e.transcript.task e.party).getD 0 } s n
  online := letI := Bad.of F; State.answer (Sim.hooksAt D)

namespace Patch
variable (D : Finset (Party G)) (j : Party G) (S : SessionView G) (d : Transcript G) (κ : PrepResult G)
/-- What party i holds on the streams T and the dithers e, where the streams with the parties of D are named. -/
def holds (T : Table G) (e : Party G → Fin 64 → Pair) (i : Party G) : PartyState G :=
  letI := Bad.of D; { S.holds T i with dither := if i ∈ d.task.rounders ∧ d.task.attempts ≠ 0 then nth (e i) else 0 }
/-- The messages of party i up to the commit point, oldest first. -/
def speech (T : Table G) (e : Party G → Fin 64 → Pair) (i : Party G) (n : ℕ) : Message G :=
  ((d.task.plan.party d.task i).sent d.gots)[n - 1]?.elim {} (·.body (holds D S d T e i))
/-- The dealers that carry the move: the least ones outside D and j, as many as a dealing has outputs. -/
def carriers : Finset (Party G) := let t := d.task
  ((((if t.slots = 0 then t.dealers.toFinset else t.parties) \ insert j D).sort (· ≤ ·)).take (if t.slots = 0 then t.width else Packed.width t)).toFinset
/-- The streams between parties of the session outside D, and 0 for all other pairs. -/
def within (T : Table G) : Table G := fun a b => if a ∈ d.task.parties \ D ∧ b ∈ d.task.parties \ D then T a b else 0
/-- The move of the streams of the deals by δ times the polynomial that is 1 at 0, or in a slot, and 0 on E. -/
def shiftAt (E : Finset (Party G)) (δ : Bool → Vals) : Table G := letI := Bad.of E; let t := d.task; let K := carriers D j d
  if t.slots = 0 then shiftL t false K (δ false) + shiftL t true K (δ true) else Packed.shiftP t K δ
/-- The move by δ times the old polynomial less the new one. -/
def shift (δ : Bool → Vals) : Table G := within D d (shiftAt D j d D δ - shiftAt D j d (insert j D) δ)
/-- The party whose rounded pair party i takes over. The f + 1 least holders outside D and j take the pairs of the f + 1 least holders
outside D, in order, and j takes the pair that is left. -/
def source (i : Party G) : Party G := let l (E : Finset (Party G)) := ((d.task.holders \ E).sort (· ≤ ·)).take (d.task.f + 1)
  let old := l D; let new := l (insert j D)
  if j ∉ old then i else if i = j then new.getLastD i else if i ∈ new then old.getD (new.idxOf i) i else i
/-- The candidate serves an attempt. -/
def Live (c : ℕ) : Prop := c < d.task.candidates ∧ c ∉ (d.reply 3).audited
/-- The draws of the session after the fall of j, where y is its record. -/
def coins (y : Moved G) (ω : Coins G) : Coins G := letI := Bad.of D; let t := d.task
  (t.holders \ insert j D).min.elim ω fun h =>
  let T₁ := ω.T + shift D j d (delta d y.total)
  let T₂ := if t.slots = 0 then T₁ else T₁ + within D d (Packed.veilP t (carriers D j d) (Scene.veilMove ⟨d, t.plan, S.own, h, κ⟩ ω.T T₁))
  let T₃ := T₂ + ∑ n : Fin 32, movePads (if t.slots = 0 ∨ n.val = 7 then t.dealers.toFinset else t.parties) (.opening n) h
    fun i => (speech D S d ω.T ω.dith i n).sum - (speech D S d T₂ ω.dith i n).sum
  let e (i : Party G) (c : Fin 64) := if Live d c then ω.dith (source D j d i) c else ω.dith i c
  let X (T : Table G) (i : Party G) := t.plan.additiveShare t i (holds D S d T ω.dith i)
  let T₄ := T₃ + movePads t.rounders .rounding h fun i => cut (2816 * t.candidates, 0)
    (ofP fun n => X ω.T (if Live d (n / 2816) then source D j d i else i) n - X T₃ i n)
  let T₅ := T₄ + movePads t.rounders .rounding h fun i =>
    t.plan.roundingMessage t i (holds D S d ω.T ω.dith i) - t.plan.roundingMessage t i (holds D S d T₄ e i)
  let role := t.attempts = 0 ∧ t.IsLeader j
  let T₆ := T₅ + (fun a b => if a ∈ t.holders \ D ∧ b ∈ t.holders \ D ∧ (a = j ∨ b = j) then lateOf ω.π a b else 0) +
    if role then movePads t.holders .online h (Pi.single j (((1, -1) : Twin) • (wideOf (ω.wide h) - y.own))) else 0
  { ω with T := T₆, dith := e, wide := if role then ω.wide ∘ Equiv.swap j h else ω.wide }
/-- The pad and the wide masks of a party that has passed the commit point, when the role of the wide masks passes from j to h. -/
def handOver (t : Task G) (y : Moved G) (ω : Coins G) (i : Party G) (o : OutputShares) : OutputShares := letI := Bad.of D
  (t.holders \ insert j D).min.elim o fun h => let v := cut (2 ^ 21, 2 ^ 21) (((1, -1) : Twin) • (wideOf (ω.wide h) - y.own))
    if ¬ (t.attempts = 0 ∧ t.IsLeader j) then o else if i = j then update (o + Pi.single .pad v) .wideMask (wideOf (ω.wide h))
    else if i = h then update (o - Pi.single .pad v) .wideMask y.own else o
/-- The move of the pads that keeps each share of the deposit. o gives the points at the commit point, and they move by the polynomial of
the patch times later. -/
def deposit (t : Task G) (p : ReadyBatch) (o : Party G → OutputShares) (later : OutputShares) (i : Party G) : Vals :=
  depositShare t i p (o i) - depositShare t i p (o i + (zeroOn D t.committee i - zeroOn (insert j D) t.committee i) • later)
end Patch

/-- The state in which session number k has the streams and dithers ω. The identifier of the session is looked up once. -/
def World.rewrite (w : World G) (k : ℕ) (ω : Draw G) : World G :=
  let L := w.tables.reverse.map (·.1); let I := L[k]?.filter fun I => L.idxOf? I = some k; let m := w.tables.length
  { w with
    tables := w.tables.zipIdx.map fun y => if y.2 + k + 1 = m then (y.1.1, ω.1) else y.1
    runs := w.runs.map fun a => if a.party ∈ a.transcript.task.rounders ∧ (I.isSome ∧ a.transcript.sid = I) ∧ 2 ≤ a.transcript.past.length ∧
      a.transcript.task.attempts ≠ 0 then { a with own := (a.own.1, ω.dith a.party) } else a }
/-- This is the state that the proofs name put. -/
theorem World.rewrite_eq (w : World G) (k : ℕ) (ω : Draw G) : w.rewrite k ω = w.put k ω := by
  have e (d : Transcript G) : let L := w.tables.reverse.map (·.1); let I := L[k]?.filter fun I => L.idxOf? I = some k
      (I.isSome ∧ d.sid = I) ↔ w.index d = some k := by
    intro L I
    unfold World.index
    constructor
    · rintro ⟨h, e⟩
      obtain ⟨J, hJ⟩ := Option.isSome_iff_exists.1 h
      rw [e, hJ]
      exact of_decide_eq_true (Option.filter_eq_some_iff.1 hJ).2
    · intro h
      obtain ⟨J, hs, hk⟩ := Option.bind_eq_some_iff.1 h
      have at' : L[k]? = some J := by
        obtain ⟨lt, e, -⟩ := List.idxOf?_eq_some_iff.1 hk
        rw [List.getElem?_eq_getElem lt, e]
      have : I = some J := Option.filter_eq_some_iff.2 ⟨at', decide_eq_true hk⟩
      exact ⟨by rw [this]; rfl, hs.trans this.symm⟩
  simp only [World.rewrite, World.put, e]
/-- The patch of session number no, in the order of commits. F have fallen, and the moves so far are 0 on D. The moves of rounds of four
count in the total, and the points take their part of them. Once a party has formed its share of the deposit, pads move so that all
shares stay. -/
def Stand.patchAt (D : Finset (Party G)) (j : Party G) (z : Stand G × Notes G) (no : ℕ) : Stand G × Notes G := (do
  let I ← z.1.w.committed[no]?; let y ← z.2.moved[no]?; let ω ← z.2.coins[y.k]?
  let a ← z.1.w.runs.find? fun a : PrepRun G => a.transcript.sid = some I.1 ∧ a.result.isSome
  let κ ← a.result; let t := a.transcript.task
  guard (G.committee j = t.committee ∧ t.receivers = ∅)
  let x := z.2.extra no
  let ω' := Patch.coins D j ((z.1.w.frozen z.1.fallen D).sessionView Task.plan a.transcript) a.transcript κ { y with total := y.total + x } ω
  let S := (z.1.w.frozen z.1.fallen D).sessionView Task.plan a.transcript; let t' := t.afterCommit
  let o (i : Party G) := update (κ.out i (Patch.holds D S a.transcript ω.T ω.dith i) + zeroOn D t.committee i • y.first) .key
    (cut (2944, 1280) ((z.1.s.share t' i).getD 0))
  let v := (z.1.s.runs.findSome? fun b : OnlineRun G => if b.own.1 = no then b.result.join else none).elim 0 fun p =>
    Patch.deposit D j t' p o (y.total - y.first + x)
  let move := letI := Bad.of D; (t.holders \ insert j D).min.elim 0 fun h => movePads t.holders .online h v
  let ω' := { ω' with T := ω'.T + move }
  pure (({ z.1 with
      w := z.1.w.rewrite y.k (ω'.T, fun i => if i ∈ D then ω.dith i else ω'.dith i)
      s := { z.1.s with runs := z.1.s.runs.map fun b : OnlineRun G =>
        if b.own.1 = no then { b with own := (no, Patch.handOver D j t y ω b.party b.own.2 +
          (zeroOn D t.committee b.party - zeroOn (insert j D) t.committee b.party) • x +
          (Pi.single .pad (padAmong move t.holders b.party) : OutputShares)) } else b } },
    { z.2 with coins := z.2.coins.set y.k ω' }) : Stand G × Notes G)).getD z
/-- The run of party i that formed a message on d, with its transcript and log as they stood then and its points as they stand now, and the step that it sent. -/
def Stand.sender (z : Stand G) (d : Transcript G) (i : Party G) : Option (OnlineRun G × Outgoing G OutputShares) := do
  guard ((i, d) ∈ z.s.fast.marks.map (·.1))
  let a ← z.s.runs.find? fun a : OnlineRun G => a.party = i ∧ a.transcript.task = d.task ∧ d.past <:+ a.transcript.past
  let n := #{k ∈ Icc 1 3 | (i, (⟨d.task, d.past.drop k⟩ : Transcript G)) ∈ z.s.fast.marks.map (·.1)}
  let y ← a.log.reverse[n]?
  pure ({ a with transcript := d, log := (a.log.reverse.take n).reverse }, y.1)
/-- The patch of the round on transcript number k at the fall of j. The stream between j and the least signer h that stays takes the value
that explains j's message or closes the sum. The messages of the others lose their pads with j. -/
def Stand.patchRound (D : Finset (Party G)) (j : Party G) (z : Stand G) (k : ℕ) : Sims G (Stand G) := letI := Bad.of (insert j D)
  z.links[k]?.elim (pure z) fun (d, π) => let H := d.task.signers \ insert j D
  (if j ∈ d.task.signers then H.min else ⊤).elim (pure z) fun h => do
    let pads := padAmong π (insert j H) j
    let want ← match z.sender d j, z.sender d h with
      | some (a, f), _ => (fun n : Notes G => n.sent d j - (f.body (additiveShares d.task j a.own.2)).sum) <$> get
      | none, some (a, f) => if (j, d) ∉ z.s.fast.marks.map (·.1) ∧ ∀ i ∈ H, (z.sender d i).isSome then (do let S ← Sim.close a f z.s; pure (S - ∑ i ∈ H, (← get).sent d i)) else pure pads
      | none, none => pure pads
    let π' := π + (letI := Bad.of D; movePads {j, h} .online h (Pi.single j (want - pads)))
    modify fun n => { n with sent := update n.sent d fun i =>
      if i ∈ H ∧ (z.sender d i).isSome then n.sent d i - padAmong π' {i, j} i else 0 }
    pure { z with links := z.links.set k (d, π') }
/-- The answers, where the moves are 0 at the fallen parties and at those of P. A party outside P is patched as it falls. -/
def Sim.answer (P : Finset (Party G)) : (x : Act G) → Stand G × Notes G → OverIdeal (x.Reply × Stand G × Notes G)
  | .move x, z => let D := z.1.fallen ∪ P
    (fun r => (r.1.1, r.1.2, r.2)) <$> (z.1.move (Sim.hooksAt D) (Sim.modeAt z.1.fallen D) (Sim.roundsAt z.1.fallen D) x).run z.2
  | .fall j, z => if z.1.May j then (fun z => (some (z.1.history j), z.1.without j, z.2)) <$> if j ∈ P then pure z else
      let D := z.1.fallen ∪ P; let z := (List.range z.1.w.committed.length).foldl (Stand.patchAt D j) z
      ((List.range z.1.links.length).foldlM (Stand.patchRound D j) z.1).run z.2
    else pure (none, z)
/-- The simulator as a layer between the adversary and the ideal signer. It passes a forgery or a key on, turns a share into a key, and does not
test the caps. -/
def simulatorAt (G : Setup) (P : Finset (Party G)) : Layer Unit (Act.Reply (G := G)) Win Unit IdealSigner.Call.Reply Box.Output where
  σ := Stand G × Notes G
  Z := Empty
  V := Nothing
  ν _ := pure ()
  first _ := pure ((), .init, { coins := [], moved := [] })
  host x z := lowered (Sim.answer P x z)
  last o z := lowered (letI := Bad.of z.1.fallen; Sim.last o z.1.s)
/-- The simulator guesses nothing. -/
def simulatorFalls (G : Setup) := simulatorAt G ∅
end MoulinHelped.Adaptive
