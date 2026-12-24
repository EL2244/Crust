import MoulinMajority.Adaptive.Model.Game
import MoulinMajority.Adaptive.Model.Moves
import MoulinMajority.Adaptive.Model.Solver
/-! # The simulator for falls during the game

The simulator runs the adversary once and plays all parties that have not fallen by the game's own steps. As the static simulator does,
it moves the secrets of a key generation or batch at the first commit and before the openings of w, v and b. Each move is a value times
the polynomial V that is 1 at 0 and 0 at the points of the parties that have fallen so far. It moves nothing in a resharing.

When party j falls, its points carry a part of these moves that its streams do not explain. So in each session of its committee that has passed its
commit point the simulator moves the hidden streams first. The points of the outputs move by the session's total times the old V less
the new V, which is 0 at 0 and at the fallen parties. Masks of the check and blinds move so that each list stays, and pads move so that
each padded message stays. If j is among the f + 1 parties whose dithers the ideal signer's dither replaces, or holds its wide masks,
these roles pass to other parties. Then j's own streams, dithers and wide masks give its messages and its points.

No set of parties is guessed. The set P below serves the proof alone, and the simulator has P empty. The simulator tests nothing and
extracts nothing, and a fall makes no call. It programs no oracle since streams are ideal here: it rewrites streams, dithers and wide
masks after their use, which on bytes needs programmed oracles. The patch solves no general system. It is given by formulas, here, in
`Model/Solver` (the move of the dealt values), `Model/Moves` (moves of deals, pads and covers) and `Model/Course` (the course of a run). These
also read the terms of the check and the views of a session in `Static/Model` (CheckTerms, PackedSteps and Steps), and two definitions in
shared proof files: coefW in `MoulinMajority/Proof/AlgFit` (coefficients of Lagrange polynomials) and sqrtLow in `Moulin/Proof/Signer/Whole/Prep` (a
square root mod P, which the protocol itself takes). The composition of layers in `Further` reads nest, right and laws in
`Common/OracleGames/Proof`. A fall passes over the committed sessions of all committees, and it patches once each key generation
and batch of its own committee. Work is not counted here. `Adaptive/Counted` counts it for programs that store their tables. -/
open Common Moulin Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α : Type}

/-- All that the simulator draws for one session: streams, each party's dithers and wide masks, further pads, uniform secrets, and the
excess of f + 1 dithers over the ideal signer's dither. -/
structure Coins (G : Setup) where
  (T : Table G) (dith : Party G → Fin 64 → Pair) (wide : Party G → Fin 1301 → ℤ) (π : Table G) (u : Fin 2960 → Twin) (R : Party G → Fin 32 → Pair)
/-- Their distribution. -/
def coinLaw (G : Setup) : PMF (Coins G) := do
  pure ⟨← unif _, ← each G.n fun j => each 64 fun _ => dither (G.roundingRow (G.committee j)),
    ← each G.n fun _ => each 1301 fun _ => Moulin.Sampler.wide (13, 0), ← unif _, ← unif _,
    ← each G.n fun j => each 32 fun _ => (Task.keygen (G := G) (G.committee j)).excess⟩
/-- What the simulator keeps of a session that has passed its commit point: the number of its streams, its parties, the total move of its secrets,
the secrets after the moves, and the wide masks that stand for the ideal signer's replies. -/
structure Moved (G : Setup) where (k : ℕ) (crew : Finset (Party G)) (total secret : OutputShares) (own : Vals)
/-- The draws of all sessions, oldest first, and the records of those that have passed. -/
structure Notes (G : Setup) where (coins : List (Coins G)) (moved : List (Moved G))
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
  let some h := (t.parties \ G.corrupt).min | pure ⟨k, t.parties, 0, 0, 0⟩
  match t with
  | .keygen ρ => do
    let of := (← call (IdealSigner.Call.key (G.params ρ))).getD 0
    let D := (← under of (.mask 0 (a.transcript.reply 1).sid)).getD 0; let c := (← under of (.seed 0)).getD 0
    let Xi := (← under of (.sums 0)).getD 0; let (b, Tz) := (← under of .publish).getD ((false, false), 0)
    let aim : OutputShares := fun
      | .testBits => ofP (nth ![b.1.toNat, b.2.toNat]) | .seedCoin => ofP (nth c) | .quotient => ofP ((q : Fp)⁻¹ • nth Tz)
      | .tieMask => cut (21, 1301) (nth ω.u) | _ => 0
    pure ⟨k, t.parties, aim - tot, aim, fun n => (if n < 1280 then -nth D n else nth Xi (n - 1280) : ℤ)⟩
  | .batch S key K => do
    let o := (w.peerRun a.transcript h).elim ⟨0, 0, 0⟩ w.own; let c := candidateOf t (a.transcript.reply 3)
    let R : Fin 32 → Pair := if e : S.Nonempty then ω.R (S.min' e) else 0
    let ρ (τ : ℕ) := nth R τ - w.otherDithers a.transcript h (c τ)
    let _ ← each (K.attempts / 4) fun b => (·.isSome) <$> under key.keyNo (.use (.block (8 * w.committed.length + b) fun i =>
      both (fun n => (tot (.nonce (4 * b + i)) n).1 - t.plan.additiveShare t h o (2816 * c (4 * b + i) + n)) - unlift t.row (ρ (4 * b + i))))
    let aim : OutputShares := fun
      | .keyMask => cut (2816, 0) (nth ω.u)
      | .nonce τ => if (κ.revealed τ).isSome then ofQ fun n => (tot (.nonce τ) n).2 - (flat (t.plan.roundedShare t h o (c τ) - ρ τ) n : ℤ) else 0
      | _ => 0
    pure ⟨k, t.parties, aim - tot, aim, 0⟩
  | .reshare .. => pure ⟨k, t.parties, 0, 0, 0⟩
/-- What a party adds to its outputs as it passes the commit point. The least party that counts as honest holds the wide masks that stand
for the ideal signer's replies. -/
def Moved.added (y : Moved G) (ω : Coins G) (t : Task G) (j : Party G) : OutputShares := if t.receivers ≠ ∅ then 0 else
  vanishing t.committee j • y.total + Pi.single .pad (padOver j (y.crew \ G.corrupt) (fun i => (ω.π j i, ω.π i j)) .online) +
    Pi.single .wideMask (if t.attempts ≠ 0 then 0 else if t.IsLeader j then y.own else wideOf (ω.wide j))
/-- The calls before the opening of w, of v or of b, and the move that they give. The move for z keeps the image of the nonce. -/
def Sim.step (key : KeyInfo) (a : OnlineRun G) (secret : OutputShares) (x : Step) (M : Mat) : OverIdeal OutputShares := do
  let no := a.own.1; let (ts, msg) := (a.transcript.past.getD 1 {}).request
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
/-- Before a step of a signing session, the move goes to all points of the batch and to its record. -/
def Sim.ahead (a : OnlineRun G) (x : Step) (s : State G) : Sims G (State G) := fun n => do
  let .batch _ key _ := a.transcript.task | pure (s, n)
  let some y := n.moved[a.own.1]? | pure (s, n)
  let M ← if x matches .accept _ then viaIdeal (call (Ora.a key.rho)) else pure 0
  let v ← Sim.step key a y.secret x M
  pure ({ s with runs := s.runs.map fun b => if b.own.1 = a.own.1 then { b with own := (b.own.1, b.own.2 + vanishing key.committee b.party • v) } else b },
    { n with moved := n.moved.set a.own.1 { y with total := y.total + v, secret := y.secret + v } })
end

/-- The hooks, where the moves are 0 at the parties of D. Wide masks come with the outputs. -/
def Sim.hooksAt (D : Finset (Party G)) : Hooks G (Sims G) :=
  ⟨fun p n => (·, n) <$> viaIdeal p, fun _ => pure 0, @Sim.ahead G (Bad.of D)⟩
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
/-- The party whose rounded pair party i takes over. The f + 1 least parties outside D and j take the pairs of the f + 1 least parties
outside D, in order, and j takes the pair that is left. -/
def source (i : Party G) : Party G := let l (E : Finset (Party G)) := ((d.task.parties \ E).sort (· ≤ ·)).take (d.task.f + 1)
  let old := l D; let new := l (insert j D)
  if j ∉ old then i else if i = j then new.getLastD i else if i ∈ new then old.getD (new.idxOf i) i else i
/-- The candidate serves an attempt. -/
def Live (c : ℕ) : Prop := c < d.task.candidates ∧ c ∉ (d.reply 3).audited
/-- The draws of the session after the fall of j, where y is its record. -/
def coins (y : Moved G) (ω : Coins G) : Coins G := letI := Bad.of D; let t := d.task
  (t.parties \ insert j D).min.elim ω fun h =>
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
  let T₆ := T₅ + (fun a b => if a ∈ t.parties \ D ∧ b ∈ t.parties \ D ∧ (a = j ∨ b = j) then lateOf ω.π a b else 0) +
    if role then movePads t.parties .online h (Pi.single j (((1, -1) : Twin) • (wideOf (ω.wide h) - y.own))) else 0
  { ω with T := T₆, dith := e, wide := if role then ω.wide ∘ Equiv.swap j h else ω.wide }
/-- The pad and the wide masks of a party that has passed the commit point, when the role of the wide masks passes from j to h. -/
def handOver (t : Task G) (y : Moved G) (ω : Coins G) (i : Party G) (o : OutputShares) : OutputShares := letI := Bad.of D
  (t.parties \ insert j D).min.elim o fun h => let v := cut (2 ^ 21, 2 ^ 21) (((1, -1) : Twin) • (wideOf (ω.wide h) - y.own))
    if ¬ (t.attempts = 0 ∧ t.IsLeader j) then o else if i = j then update (o + Pi.single .pad v) .wideMask (wideOf (ω.wide h))
    else if i = h then update (o - Pi.single .pad v) .wideMask y.own else o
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
/-- The patch of session number no, in the order of commits. F have fallen, and the moves so far are 0 on D. -/
def Stand.patchAt (D : Finset (Party G)) (j : Party G) (z : Stand G × Notes G) (no : ℕ) : Stand G × Notes G := (do
  let I ← z.1.w.committed[no]?; let y ← z.2.moved[no]?; let ω ← z.2.coins[y.k]?
  let a ← z.1.w.runs.find? fun a : PrepRun G => a.transcript.sid = some I.1 ∧ a.result.isSome
  let κ ← a.result; let t := a.transcript.task
  guard (G.committee j = t.committee ∧ t.receivers = ∅)
  let ω' := Patch.coins D j ((z.1.w.frozen z.1.fallen D).sessionView Task.plan a.transcript) a.transcript κ y ω
  pure (({ z.1 with
      w := z.1.w.rewrite y.k (ω'.T, fun i => if i ∈ D then ω.dith i else ω'.dith i)
      s := { z.1.s with runs := z.1.s.runs.map fun b : OnlineRun G =>
        if b.own.1 = no then { b with own := (no, Patch.handOver D j t y ω b.party b.own.2) } else b } },
    { z.2 with coins := z.2.coins.set y.k ω' }) : Stand G × Notes G)).getD z
/-- The answers, where the moves are 0 at the fallen parties and at those of P. A party outside P is patched as it falls. -/
def Sim.answer (P : Finset (Party G)) : (x : Act G) → Stand G × Notes G → OverIdeal (x.Reply × Stand G × Notes G)
  | .move x, z => let D := z.1.fallen ∪ P
    (fun r => (r.1.1, r.1.2, r.2)) <$> (z.1.move (Sim.hooksAt D) (Sim.modeAt z.1.fallen D) x).run z.2
  | .fall j, z => pure <| if z.1.May j then
      let z := if j ∈ P then z else (List.range z.1.w.committed.length).foldl (Stand.patchAt (z.1.fallen ∪ P) j) z
      (some (z.1.history j), z.1.without j, z.2)
    else (none, z)
/-- The simulator as a layer between the adversary and the ideal signer. An output that does not count gives nothing. -/
def simulatorAt (G : Setup) (P : Finset (Party G)) : Layer Unit (Act.Reply (G := G)) Win Unit IdealSigner.Call.Reply Box.Output where
  σ := Stand G × Notes G
  Z := Empty
  V := Nothing
  ν _ := pure ()
  first _ := pure ((), .init, ⟨[], []⟩)
  host x z := lowered (Sim.answer P x z)
  last o z := lowered (if z.1.Counts o then (letI := Bad.of z.1.fallen; Sim.last o z.1.s) else pure ⟨none, []⟩)
/-- The simulator guesses nothing. -/
def simulatorFalls (G : Setup) := simulatorAt G ∅
end MoulinMajority.Adaptive
