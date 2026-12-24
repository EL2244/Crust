import MoulinHelped.Adaptive.Proof.MoreGoes
import MoulinHelped.Adaptive.Proof.Sane
import MoulinHelped.Adaptive.Static.Proof.Simulation.ShapeDigest
/-! # Two simulators side by side: definitions

The left simulator is told P and j, the right one P alone. All draws are made first. For each run of the left one up to the fall of j
there are draws on which the right one makes the same calls and gives the same replies, and its patch then gives the left state. -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles)

/-! ## The simulators on given draws -/
variable (G) in
/-- The ideal signer at the table g. -/
def box (c : IdealSigner.Call) (l : List KeyState) : PMF (c.Reply × List KeyState) :=
  fixed g (IdealSigner.answer G.caps (IdealSigner.step G.caps) c l)
/-- Calls of the ideal signer with their answers. -/
abbrev Calls := Talk IdealSigner.Call.Reply (List KeyState)
/-- The surroundings of the steps, where session number k takes the draws ω k. -/
def givenAt (ω : ℕ → Coins G) (F D : Finset (Party G)) : Mode G (StateT (State G) (Sims G)) := { Sim.modeAt F D with
  table := fun _ s n => pure (((ω n.coins.length).T, s), { n with coins := n.coins ++ [ω n.coins.length] }) }
/-- A move of the static game, where the moves of secrets are 0 on D. -/
def moveAt (ω : ℕ → Coins G) (D : Finset (Party G)) (x : Move G) (z : Stand G) (n : Notes G) : OverIdeal ((x.Reply × Stand G) × Notes G) :=
  (z.move (Sim.hooksAt D) (givenAt ω z.fallen D) (Sim.roundsAt z.fallen D) x).run n
/-- The simulator's answers on given draws. -/
def told (ω : ℕ → Coins G) (P : Finset (Party G)) : (x : Act G) → Stand G × Notes G → OverIdeal (x.Reply × Stand G × Notes G)
  | .move x, z => (fun r => (r.1.1, r.1.2, r.2)) <$> moveAt ω (z.1.fallen ∪ P) x z.1 z.2
  | .fall j, z => Sim.answer P (.fall j) z
/-- The party that a move of four rounds lets step. -/
def mover (z : Stand G) : Act G → Option (Party G)
  | .move (.online (.fastSign c ..)) | .move (.online (.fastNext c ..)) => z.s.runs[c]?.map (·.party)
  | _ => none
/-- For each transcript with streams for pads, the party that stepped on it first. -/
abbrev Who (G : Setup) := Transcript G → Option (Party G)
/-- The same after the move x from z to z₁. -/
def Who.next (who : Who G) (z : Stand G) (x : Act G) (z₁ : Stand G) : Who G := fun d =>
  if d ∈ z.links.map (·.1) then who d else if d ∈ z₁.links.map (·.1) then mover z x else none
/-- The states of the machines. -/
abbrev Post (G : Setup) := (Stand G × Notes G) × Bool × Who G
/-- The same with the flag for a first commit that is not sound, and with the first party on each transcript. -/
def machine (ω : ℕ → Coins G) (P : Finset (Party G)) : Machine (Act.Reply (G := G)) IdealSigner.Call.Reply (Post G) :=
  fun x z => (fun r => (r.1, r.2, z.2.1 || decide (z.1.1.Spoils r.2.1), z.2.2.next z.1.1 x r.2.1)) <$> told ω P x z.1
/-- The first state. -/
def start : Post G × List KeyState := (((.init, { coins := [], moved := [] }), false, fun _ => none), [])
/-- The patch of all sessions. -/
def patch (D : Finset (Party G)) (j : Party G) (z : Stand G × Notes G) : Stand G × Notes G :=
  (List.range z.1.w.committed.length).foldl (Stand.patchAt D j) z
/-- The draws without those for rounds of four. -/
def shorn (c : Coins G) : Coins G := { c with round := 0 }
/-- The draws as they stand, where those for rounds of four are spent. -/
def now (ω : ℕ → Coins G) (n : Notes G) (k : ℕ) : Coins G := n.coins[k]?.getD (ω k)
/-- The moves of four rounds. -/
def Four : Move G → Prop | .online (.fastSign ..) | .online (.fastNext ..) => True | _ => False
/-- The parties of session number no after its commit point, with the transcript up to the last reply. -/
def crowdOf (w : World G) (no : ℕ) (I : SessionId G) : Crowd G :=
  (w.runs.find? fun a : PrepRun G => a.transcript.sid = some I ∧ a.result.isSome).elim ⟨no, 0, ⟨I.1, []⟩, fun _ => none, 0⟩ fun a =>
    ⟨no, 0, (a.transcript.upto (a.transcript.past.length - 1)).afterCommit, a.result.elim (fun _ => none) (·.revealed), 0⟩
/-- Those of all sessions. -/
def crowds (w : World G) : List (Crowd G) := w.committed.mapIdx fun no I => crowdOf w no I.1
/-- Each party outside D has opened a session of six rounds on attempt τ of session number no. -/
def Six (D : Finset (Party G)) (z : Stand G) (no τ : ℕ) : Prop := ∃ C ∈ (crowds z.w)[no]?, ∀ i ∈ C.t.parties \ D,
  ∃ b ∈ z.s.runs, b.party = i ∧ b.own.1 = no ∧ C.Wave b.transcript ∧ ¬ C.Short b.transcript ∧ τ ∈ C.ts b.transcript
/-- Run b signs. -/
def Signs (w : World G) (b : OnlineRun G) : Prop := ∃ C ∈ (crowds w)[b.own.1]?, C.Wave b.transcript
/-- Run b holds a batch that is ready. -/
def Loaded (b : OnlineRun G) : Prop := ∃ p, b.result = some (some p)
/-- A record keeps its first total until a session of six rounds has opened at all parties outside P. -/
def Early (P : Finset (Party G)) (z : Stand G) (n : Notes G) : Prop := ∀ (no : ℕ) y, n.moved[no]? = some y → (∀ τ, ¬ Six P z no τ) → y.total = y.first
/-- A batch that is ready at a party outside P is still ready at some party in zf. -/
def Lasts (P : Finset (Party G)) (z zf : Stand G) : Prop := ∀ b ∈ z.s.runs, b.party ∉ P → Loaded b → ∃ b' ∈ zf.s.runs, b'.own.1 = b.own.1 ∧ Loaded b'
/-- Run b waits for the first echo of a session of six rounds. -/
def First (w : World G) (b : OnlineRun G) : Prop := ∃ C ∈ (crowds w)[b.own.1]?, C.Wave b.transcript ∧ C.at b.transcript = 3 ∧
  ∀ y ∈ b.log.head?, y.1.echo = b.transcript.task.parties

/-! ## How far the attempts have come, and what later moves leave alone -/
variable (G) in
/-- 0: not yet committed, 1: w is open, 2: the test value is open and a release may follow, 3: no call will move the attempt. -/
def level (l : List KeyState) (key no τ : ℕ) : ℕ := if 32 ≤ τ then 3 else
  (l[key]?.bind fun k => (k.tries.get (8 * no + τ / 4) (.ofNat 4 τ)).map fun T => match T.stage with
    | .made => if k.tries.mus.length < G.maxAttempts then 0 else 3
    | .opened .. => 1
    | .gated _ _ (some p) c _ => if p.c = c then 2 else 3
    | _ => 3).getD 3
/-- The levels of the attempts of session number no. -/
def levels (l : List KeyState) (t : Task G) (no : ℕ) : ℕ → ℕ := match t with | .batch _ key _ => level G l key.keyNo no | _ => fun _ => 3
/-- Sx holds of the attempts that sessions of six rounds serve. These are the levels at them, and 0 at all other attempts. -/
def lows (Sx : ℕ → ℕ → Prop) (l : List KeyState) (t : Task G) (no : ℕ) : ℕ → ℕ := match t with
  | .batch _ key _ => fun τ => if Sx no τ then level G l key.keyNo no τ else 0 | _ => fun _ => 3
/-- The same with 3 at all other attempts. -/
def highs (Sx : ℕ → ℕ → Prop) (l : List KeyState) (t : Task G) (no τ : ℕ) : ℕ := if Sx no τ then levels l t no τ else 3
/-- 3 at these attempts, and 0 at all others. -/
def loose (Sx : ℕ → ℕ → Prop) (t : Task G) (no : ℕ) : ℕ → ℕ := match t with | .batch .. => fun τ => if Sx no τ then 3 else 0 | _ => fun _ => 3
/-- The matrix of the task's key. -/
def mat (t : Task G) : Mat := match t with | .batch _ key _ => g (Ora.a key.rho) | _ => 0
/-- Blocks come under live keys alone, and a live key stays. -/
def Signer (l : List KeyState) : Prop := ∀ k ∈ l, (k.live.isSome → k.shown.isSome) ∧ (k.live = none → k.tries.blocks = [])
/-- A sum of moves that calls can still give at the levels lev. -/
structure Hidden (A : Mat) (lev : ℕ → ℕ) (δ : OutputShares) : Prop where
  other : ∀ x, (∀ τ, x ≠ .nonce τ) → (∀ τ, x ≠ .noise τ) → δ x = 0
  nonce : ∀ τ, (∀ k, (δ (.nonce τ) k).1 = 0) ∧ (1 ≤ lev τ → imageOf A (fun k => (δ (.nonce τ) k).2) = 0) ∧ (3 ≤ lev τ → δ (.nonce τ) = 0)
  noise : ∀ τ, (2 ≤ lev τ → (δ (.noise τ) 0).1 = 0) ∧ (3 ≤ lev τ → δ (.noise τ) = 0)
/-- A change u of the wide masks with the change of the pad that covers it. -/
def masked (u : Vals) : OutputShares := Pi.single .pad (cut (2 ^ 21, 2 ^ 21) (((1, -1) : Twin) • u)) + Pi.single .wideMask u
/-- A change of a party's points that its later messages do not read. -/
def Veiled (t : Task G) (lev : ℕ → ℕ) (e : OutputShares) : Prop :=
  ∃ δ u p, Hidden (mat g t) lev δ ∧ (t.receivers ≠ ∅ → u = 0) ∧ cut (1301, 1301) u = u ∧ (t.attempts = 0 → p = 0) ∧ e = δ + masked u + Pi.single .pad p
/-- The step makes a call for attempt τ. -/
def Names (ts : List ℕ) : Step → ℕ → Prop
  | .w .., τ => τ ∈ ts | .testValue c, τ => c τ ≠ none | .accept v, τ => v τ ≠ none | _, _ => False
/-- The levels that the calls before a step make sure of. -/
def raise (lev : ℕ → ℕ) (ts : List ℕ) (x : Step) (τ : ℕ) : ℕ := match x with
  | .w .. => if τ ∈ ts then max 1 (lev τ) else lev τ
  | .testValue c => if c τ ≠ none ∧ 1 ≤ lev τ then max 2 (lev τ) else lev τ
  | .accept v => if v τ ≠ none ∧ 2 ≤ lev τ then max 3 (lev τ) else lev τ
  | _ => lev τ
/-- What the game's services promise. -/
def Fair : (x : Ask) → x.Ans → Prop
  | .matrix rho, A => A = g (Ora.a rho) | .offsets _ _ _ wt, v => ∀ τ, v τ ≠ none → wt τ ≠ none | _, _ => True
/-- A batch that is ready holds the matrix of its key and attempts that are not void. -/
def Ready (t : Task G) (Rv : ℕ → Prop) (pool : ReadyBatch) : Prop := pool.A = mat g t ∧ ∀ τ, pool.image τ ≠ none → Rv τ
/-- No message or stored share of the steps reads a later move, when the attempts have reached lev and past is the transcript so far. -/
def Safe (t : Task G) (Rv Nm : ℕ → Prop) : PostCommit G (Option ReadyBatch) → List (Broadcast G) → (ℕ → ℕ) → Prop
  | .done b, _, _ => ∀ pool ∈ b, Ready g t Rv pool
  | .fail, _, _ => True
  | .ask x k, past, lev => (∀ key share, x = .store key share → ∀ o e, Veiled g t lev e → share (o + e) = share o) ∧
      ∀ y, Fair g x y → Safe t Rv Nm (k y) past lev
  | .send f k, past, lev => let ts := (past.getD 1 {}).request.1; let lev' := raise lev ts f.step
      (∀ τ, Names ts f.step τ → Nm τ) ∧ (∀ o e, Veiled g t lev' e → f.body (o + e) = f.body o) ∧ ∀ r e, Safe t Rv Nm (k r e) (r :: past) lev'
/-- The sizes of the outputs, as in Patch.size. -/
def room (t : Task G) (Rv : ℕ → Prop) (x : Output) : ℕ × ℕ := if t.attempts = 0 then
    (match x with | .key => (2944, 0) | .quotient => (1536, 0) | .testBits => (2, 0) | .tieMask => (21, 1301) | .seedCoin => (12, 0) | .macKeys => (2968, 1328) | .tagTest => (56, 112) | _ => 0)
  else match x with
    | .keyMask => (2816, 0) | .macKeys => t.macCount | .nonce τ => if Rv τ then (2816, 2816) else 0
    | .cross τ => if Rv τ then (256, 0) else 0 | .noise τ => if Rv τ then (121, 0) else 0 | _ => 0
/-- The vector lies on the outputs. -/
def Within (t : Task G) (Rv : ℕ → Prop) (v : OutputShares) : Prop := ∀ x, v x = cut (room t Rv x) (v x)
/-- Attempt τ of session number no, in the order of commits, is not void. -/
def Told (w : World G) (no τ : ℕ) : Prop :=
  ∃ I ∈ w.committed[no]?, ∃ a ∈ w.runs, a.transcript.sid = some I.1 ∧ ∃ κ ∈ a.result, (κ.revealed τ).isSome

/-! ## The left run -/
/-- A run with the dithers of ω. -/
def redoRun (w : World G) (ω : ℕ → Coins G) (a : PrepRun G) : PrepRun G :=
  if a.party ∈ a.transcript.task.rounders ∧ 2 ≤ a.transcript.past.length ∧ a.transcript.task.attempts ≠ 0 then
    { a with own := (a.own.1, (w.index a.transcript).elim a.own.2 fun k => nth ((ω k).dith a.party)) } else a
/-- The state with the streams and dithers of ω. -/
def redo (w : World G) (ω : ℕ → Coins G) : World G := { w with
  tables := w.tables.zipIdx.map fun y => (y.1.1, (ω (w.tables.length - 1 - y.2)).T), runs := w.runs.map (redoRun w ω) }
/-- The state holds the draws ω, and the records match the commits. -/
structure Fed (Sx : ℕ → ℕ → Prop) (ω : ℕ → Coins G) (w : World G) (n : Notes G) : Prop where
  coins : n.coins = (List.range w.tables.length).map ω
  redo : redo w ω = w
  zero : ∀ I ∈ w.committed, I.2 = 0
  length : n.moved.length = w.committed.length
  moved : ∀ no, ∀ I ∈ w.committed[no]?, ∀ y ∈ n.moved[no]?, (w.tables.reverse.map (·.1)).idxOf? I.1 = some y.k ∧ y.crew = I.1.1.holders ∧
    (I.1.1.receivers ≠ ∅ → y.total = 0) ∧ Within I.1.1 (Told w no) y.total
  first : ∀ no : ℕ, ∀ I ∈ w.committed[no]?, ∀ y ∈ n.moved[no]?, cut (1301, 1301) y.own = y.own ∧
    Hidden (mat g I.1.1) (fun τ => if Sx no τ then 0 else 3) (y.total - y.first)
/-- What holds of a run b after the commit point, where the moves are 0 on D. -/
structure Lively (Sx : ℕ → ℕ → Prop) (ω : ℕ → Coins G) (D : Finset (Party G)) (w : World G) (n : Notes G) (l : List KeyState) (b : OnlineRun G) : Prop where
  home : ∃ I ∈ w.committed[b.own.1]?, b.transcript.task = I.1.1.afterCommit ∧ b.party ∈ I.1.1.holders ∪ I.1.1.receivers ∧
    (I.1.1 matches .keygen _ → ∀ y ∈ n.moved[b.own.1]?, b.own.2 .wideMask =
      if @Task.IsLeader (Bad.of D) G I.1.1 b.party then y.own else wideOf ((ω y.k).wide b.party))
  wait : ∀ k ∈ b.wait, ∃ lev ≤ lows Sx l b.transcript.task b.own.1, ∃ p : Prop,
    (p ∨ First w b ∧ ((∀ τ ∈ (b.transcript.past.headD {}).request.1, Sx b.own.1 τ) → p)) ∧ (p → ∀ r e,
      Safe g b.transcript.task (Told w b.own.1) (fun τ => Told w b.own.1 τ ∧ Sx b.own.1 τ) (k r e) (r :: b.transcript.past) lev)
  ready : ∀ pool, b.result = some (some pool) → Ready g b.transcript.task (Told w b.own.1) pool
/-- The totals of the patch, the MAC keys of each party at the commit point, and the change of pads that keeps the shares of the deposit. -/
structure Tot (G : Setup) where (val : ℕ → OutputShares) (mac dep : ℕ → Party G → Vals)
instance : CoeFun (Tot G) fun _ => ℕ → OutputShares := ⟨Tot.val⟩
variable (P : Finset (Party G)) (j : Party G) (Sx : ℕ → ℕ → Prop) (ω ω' : ℕ → Coins G) (tot : Tot G)
/-- The state before the commit point with the streams of P named. -/
abbrev cold (z : Stand G) : World G := z.w.frozen z.fallen P
/-- What holds of the left run before the fall of j, while no flag is set. -/
structure Inv (z : Stand G) (n : Notes G) (l : List KeyState) : Prop where
  sub : z.fallen ⊆ P
  sane : z.Sane
  fed : Fed g Sx ω z.w n
  signer : Signer l
  live : ∀ b ∈ z.s.runs, Lively g Sx ω (insert j P) z.w n l b
  clean : z.Sounds
/-- What the rest of the left run makes of the state: it grows to zf, and the totals grow to tot by moves that the levels allow. -/
structure Toward (zf : Stand G) (nf : Notes G) (z : Stand G) (n : Notes G) (l : List KeyState) : Prop where
  grows : (cold P z).Grows (cold P zf)
  moved : ∀ no, ∀ I ∈ z.w.committed[no]?, ∀ y ∈ n.moved[no]?, ∃ yf ∈ nf.moved[no]?, yf.k = y.k ∧ (yf.own = y.own ∧ yf.first = y.first) ∧
    yf.secret - y.secret = yf.total - y.total ∧ Hidden (mat g I.1.1) (highs Sx l I.1.1 no) (yf.total - y.total)

/-! ## The right run beside it -/
/-- The change of pads and wide masks when the role of the wide masks passes from j to the next party. -/
def role (t : Task G) (own : Vals) (c : Coins G) (i : Party G) : OutputShares :=
  if t.receivers = ∅ ∧ t.attempts = 0 ∧ @Task.IsLeader (Bad.of P) G t j then (t.holders \ insert j P).min.elim 0 fun h =>
    if i = j then masked (wideOf (c.wide h) - own) else if i = h then masked (own - wideOf (c.wide h)) else 0
  else 0
/-- Left points less right points of party i in session number no. -/
def gap (w : World G) (n : Notes G) (no : ℕ) (i : Party G) : OutputShares :=
  (w.committed[no]?.bind fun I => n.moved[no]?.map fun y => let t := I.1.1
    (zeroOn P t.committee i - zeroOn (insert j P) t.committee i) • (tot no - y.total) + role P j t y.own (ω' y.k) i + Pi.single .pad (tot.dep no i)).getD 0
/-- The left state after the commit point from the right one. -/
def lifted (e : ℕ → Party G → OutputShares) (s : State G) : State G :=
  { s with runs := s.runs.map fun b => { b with own := (b.own.1, b.own.2 + e b.own.1 b.party) } }
/-- The patch applies to the session of the task t. -/
def Patched (t : Task G) : Prop := G.committee j = t.committee ∧ t.receivers = ∅
/-- The MAC keys of the parties outside P are those of the commit point. -/
def Macs (w : World G) (s : State G) : Prop := ∀ b ∈ s.runs, b.party ∉ P → ∀ I ∈ w.committed[b.own.1]?, Patched j I.1.1 →
  b.own.2 .macKeys = tot.mac b.own.1 b.party
/-- The two states: equal but for streams, dithers and points. -/
structure Near (z : Stand G) (n : Notes G) (z' : Stand G) (n' : Notes G) : Prop where
  falls : z'.falls = z.falls
  opened : z'.opened = z.opened
  w : z'.w = redo z.w ω'
  coins : n'.coins = (List.range z.w.tables.length).map ω'
  moved : n'.moved = n.moved
  s : z.s = lifted (gap P j ω' tot z.w n) z'.s
  mac : Macs P j tot z.w z.s
open Patch in
/-- What the draws c' keep of the draws c, as in Patch.Kept, where the pads also move by dep. mac gives the MAC keys on the draws c. -/
structure Kept (D : Finset (Party G)) (j : Party G) (X : Scene G) (y : Moved G) (dep mac : Party G → Vals) (c c' : Coins G) : Prop where
  same : c'.π = c.π ∧ c'.u = c.u ∧ c'.R = c.R
  rows : ∀ a b, a ∉ X.d.task.parties \ D ∨ b ∉ X.d.task.parties \ D → c'.T a b = c.T a b
  dith : ∀ i (k : Fin 64), c'.dith i k = if Live X.d k then c.dith (source D j X.d i) k else c.dith i k
  speech : ∀ i ∈ X.d.task.parties \ D, ∀ n, speech D X.crew X.d c'.T c'.dith i n = speech D X.crew X.d c.T c.dith i n
  out : ∀ i ∈ X.d.task.holders \ D, X.κ.out i (holds D X.crew X.d c'.T c'.dith i) = X.κ.out i (holds D X.crew X.d c.T c.dith i) +
    (zeroOn D X.d.task.committee i - zeroOn (insert j D) X.d.task.committee i) • y.total
  share : ∀ i ∈ X.d.task.rounders \ D, ∀ n < 2816 * X.d.task.candidates, X.P.additiveShare X.d.task i (holds D X.crew X.d c'.T c'.dith i) n =
    let i' := if Live X.d (n / 2816) then source D j X.d i else i
    X.P.additiveShare X.d.task i' (holds D X.crew X.d c.T c.dith i') n
  pad : letI := Bad.of D; let t := X.d.task; ∀ h : Party G, (t.holders \ insert j D).min = h → ∀ i ∈ t.holders \ D,
    let v := cut (2 ^ 21, 2 ^ 21) (((1, -1) : Twin) • (wideOf (c.wide h) - y.own))
    padOver i t.holders (holds D X.crew X.d c'.T c'.dith i).streams .online + padOver i (t.holders \ insert j D) (fun k => (c.π i k, c.π k i)) .online =
      padOver i t.holders (holds D X.crew X.d c.T c.dith i).streams .online + padOver i (t.holders \ D) (fun k => (c.π i k, c.π k i)) .online +
        (if t.attempts = 0 ∧ t.IsLeader j then (if i = j then v else if i = h then -v else 0) else 0) + dep i
  wide : letI := Bad.of D; ∀ h : Party G, (X.d.task.holders \ insert j D).min = h →
    c'.wide = if X.d.task.attempts = 0 ∧ X.d.task.IsLeader j then c.wide ∘ Equiv.swap j h else c.wide
  away : ∀ i ∈ D, dep i = 0
  mac : ∀ i ∈ X.d.task.holders \ D, mac i = (X.κ.out i (holds D X.crew X.d c.T c.dith i) + zeroOn D X.d.task.committee i • y.first) .macKeys
/-- How the right draws ω' stand to the left draws ω, by the last state zf, nf of the left run. -/
structure Pact (zf : Stand G) (nf : Notes G) : Prop where
  rows : ∀ k a b, a ∈ P ∨ b ∈ P → (ω' k).T a b = (ω k).T a b
  own : ∀ k, ∀ i ∈ P, (ω' k).dith i = (ω k).dith i ∧ (ω' k).wide i = (ω k).wide i
  late : ∀ k, (ω' k).π = (ω k).π ∧ (ω' k).u = (ω k).u ∧ (ω' k).R = (ω k).R
  seen : @World.Seen (Bad.of P) G (redo (cold P zf) ω')
  passed : ∀ k, shorn (ω' k) ≠ shorn (ω k) → ∃ a ∈ zf.w.runs, zf.w.index a.transcript = some k ∧ a.result.isSome ∧ Patched j a.transcript.task
  total : ∀ no : ℕ, ∀ I ∈ zf.w.committed[no]?, ∀ y ∈ nf.moved[no]?, Hidden (mat g I.1.1) (loose Sx I.1.1 no) (tot no - y.total)
  kept : ∀ no : ℕ, ∀ I ∈ zf.w.committed[no]?, ∀ y ∈ nf.moved[no]?, Patched j I.1.1 → ∃ a ∈ zf.w.runs, ∃ κ h, a.transcript.sid = some I.1 ∧ a.result = some κ ∧
    let X := Later.scene Task.plan (cold P zf) a κ h
    Patch.Due P j X ∧ Kept P j X { y with total := tot no } (tot.dep no) (tot.mac no) (ω' y.k) (ω y.k) ∧ Patch.Bent P X (ω' y.k) (ω y.k) ∧
      @Scene.Sound (Bad.of P) G X ((ω' y.k).T, (ω' y.k).dith) ∧ @Scene.Sound (Bad.of P) G X ((ω y.k).T, (ω y.k).dith)
  dep : ∀ no : ℕ, ∀ I ∈ zf.w.committed[no]?, ¬ Patched j I.1.1 ∨ I.1.1.attempts = 0 → tot.dep no = 0
  cover : ∀ no : ℕ, ∀ I ∈ zf.w.committed[no]?, ∀ y ∈ nf.moved[no]?, (∃ b ∈ zf.s.runs, b.own.1 = no ∧ Loaded b) → ∀ i ∈ I.1.1.holders \ P,
    ∀ (p : ReadyBatch) (o : OutputShares), p.A = mat g I.1.1 → (Patched j I.1.1 → o .macKeys = tot.mac no i) →
      depositShare I.1.1.afterCommit i p (o + (zeroOn P I.1.1.committee i - zeroOn (insert j P) I.1.1.committee i) • (tot no - y.first) +
        Pi.single .pad (tot.dep no i)) = depositShare I.1.1.afterCommit i p o
/-- All that a step may use of the setup and of the end of the left run. -/
structure Goal (zf : Stand G) (nf : Notes G) (lf : List KeyState) : Prop where
  fit : G.Fit
  out : j ∉ P
  bears : G.Bears (insert j P)
  last : zf.fallen = P
  inv : Inv g P j Sx ω zf nf lf
  pact : Pact g P j Sx ω ω' tot zf nf

/-! ## Parts of these relations, for the steps after the commit point -/
variable (G) in
/-- The attempts of the first m sessions do not go back. -/
def Rises (m : ℕ) (l l' : List KeyState) : Prop := ∀ key, ∀ no < m, level G l key no ≤ level G l' key no
/-- What one move makes of the records and of the ideal signer. -/
structure Later (w : World G) (n : Notes G) (l : List KeyState) (n₁ : Notes G) (l₁ : List KeyState) : Prop where
  rises : Rises G w.committed.length l l₁
  moved : ∀ no : ℕ, ∀ I ∈ w.committed[no]?, ∀ y ∈ n.moved[no]?, ∃ y₁ ∈ n₁.moved[no]?, y₁.k = y.k ∧ (y₁.own = y.own ∧ y₁.first = y.first) ∧
    y₁.secret - y.secret = y₁.total - y.total ∧ Hidden (mat g I.1.1) (highs Sx l I.1.1 no) (y₁.total - y.total)
/-- The part of the invariant that the steps after the commit point keep. -/
structure Mid (w : World G) (s : State G) (n : Notes G) (l : List KeyState) : Prop where
  tasks : ∀ I ∈ w.committed, I.1.1.Ok
  fed : Fed g Sx ω w n
  signer : Signer l
  live : ∀ b ∈ s.runs, Lively g Sx ω (insert j P) w n l b
/-- The totals will grow to tot. -/
def Ends (w : World G) (n : Notes G) (l : List KeyState) : Prop := ∀ no : ℕ, ∀ I ∈ w.committed[no]?, ∀ y ∈ n.moved[no]?,
  Hidden (mat g I.1.1) (lows Sx l I.1.1 no) (tot no - y.total) ∧ cut (1301, 1301) y.own = y.own ∧ (I.1.1.attempts = 0 → tot.dep no = 0)
/-- The entry belongs to its session. -/
structure Entering (w : World G) (n : Notes G) (e : Entry G) : Prop where
  home : ∃ I ∈ w.committed[e.runNo]?, e.transcript.task = I.1.1.afterCommit ∧ e.party ∈ I.1.1.holders ∪ I.1.1.receivers ∧
    (I.1.1 matches .keygen _ → ∀ y ∈ n.moved[e.runNo]?, e.out .wideMask =
      if @Task.IsLeader (Bad.of (insert j P)) G I.1.1 e.party then y.own else wideOf ((ω y.k).wide e.party))
  told : ∀ τ, (e.revealed τ).isSome → Told w e.runNo τ
/-- The calls before a step and the move that they give. They read the transcript, the number of the session and the records alone. -/
def pull (a : OnlineRun G) (moved : List (Moved G)) (x : Step) : OverIdeal OutputShares := do
  let .batch _ key _ := a.transcript.task | pure 0
  let some y := moved[a.own.1]? | pure 0
  let M ← if x matches .accept _ then viaIdeal (call (Ora.a key.rho)) else pure 0
  Sim.step key a (a.transcript.past.getD 1 {}).request y.secret x M
/-- The move v on all points of session number no. -/
def pushed (D : Finset (Party G)) (ρ no : ℕ) (v : OutputShares) (s : State G) : State G :=
  { s with runs := s.runs.map fun b => if b.own.1 = no then { b with own := (b.own.1, b.own.2 + zeroOn D ρ b.party • v) } else b }
/-- The move v on the record of session number no. -/
def noted (no : ℕ) (v : OutputShares) (n : Notes G) : Notes G :=
  { n with moved := n.moved.modify no fun y => { y with total := y.total + v, secret := y.secret + v } }
/-- The points of a party that signs move with the total of the session. -/
def Pushed (D : Finset (Party G)) (z : Stand G) (n : Notes G) (z₁ : Stand G) (n₁ : Notes G) : Prop :=
  ∀ no i, (∃ b ∈ z.s.runs, b.party = i ∧ b.own.1 = no ∧ Signs z.w b) →
  ∀ I ∈ z.w.committed[no]?, ∀ y ∈ n.moved[no]?, ∀ y₁ ∈ n₁.moved[no]?,
    z₁.s.sharesOf no i = z.s.sharesOf no i + zeroOn D I.1.1.committee i • (y₁.total - y.total)
/-- What a move that is not of four rounds leaves alone. -/
structure Framed (z : Stand G) (n : Notes G) (z₁ : Stand G) (n₁ : Notes G) : Prop where
  links : z₁.links = z.links
  fast : z₁.s.fast = z.s.fast
  notes : n₁.masks = n.masks ∧ n₁.sent = n.sent ∧ n₁.sums = n.sums ∧ n₁.extra = n.extra
  coins : n₁.coins = n.coins ∨ n₁.coins = n.coins ++ [ω n.coins.length]
end MoulinHelped.Adaptive.More
