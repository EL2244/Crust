import MoulinMajority.Adaptive.Model.Simulator
/-! # A simulator for falls that draws for the parties of a session alone

The simulator of `Model/Simulator` draws, in each session, streams and further pads for all pairs of parties of the game, and dithers, wide
masks and Gaussians for all parties. The light simulator draws these for the parties of the session alone, at most 256 whatever the number
of committees. Its calls, its moves and its patch at a fall are those of the full simulator.

Two replies show more. A disclosure and a fall show the streams that a party shares with each party of the game, also outside the
session. The light simulator draws these when a reply first shows them, once for each session and party, and keeps them for a later reply.
When a party falls, the game lets each run that has begun keep the streams that it shares with this party. Where the two share no
session the light simulator draws nothing at that time. It notes the pair, and fills in the streams when a reply shows them.

A session draws 38 streams of 2^21 pairs of values for each ordered pair of its parties, twice: 2^41.25 pairs at 128 parties. A disclosure
draws 2^27.25 pairs for each party outside the session, and a fall as many in each session in which the party has a place. The game's reply
holds as many, and no cap bounds the number of parties. A session is still patched up to f times, and each patch runs the steps of
all its parties again. Tables keep their type over all pairs, so they are small only if stored sparsely. A claim of `Adaptive/Light` counts the draws.
No claim counts the work of this simulator. `Adaptive/Counted` counts the work of programs that follow the reductions over the full simulator,
against adversaries whose moves are readings of finite codes. -/
open Common Moulin Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive.Light
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {α : Type}

/-- The old and the new parties of a task. -/
def seats (t : Task G) : Finset (Party G) := t.parties ∪ t.receivers
/-- Uniform streams for the pairs of s, and 0 for all other pairs. -/
def pairStreams (s : Finset (Party G)) : PMF (Table G) :=
  (unif (s → s → PairStreams)).map fun u i j => if h : i ∈ s ∧ j ∈ s then u ⟨i, h.1⟩ ⟨j, h.2⟩ else 0
/-- A draw from p j for each party j of s, and 0 with no draw for all others. -/
def eachOf [Zero α] (s : Finset (Party G)) (p : Party G → PMF α) : PMF (Party G → α) := each G.n fun j => if j ∈ s then p j else pure 0
/-- The draws of a session among the parties s. -/
def coinsFor (s : Finset (Party G)) : PMF (Coins G) := do
  pure ⟨← pairStreams s, ← eachOf s fun j => each 64 fun _ => dither (G.roundingRow (G.committee j)),
    ← eachOf s fun _ => each 1301 fun _ => Moulin.Sampler.wide (13, 0), ← pairStreams s, ← unif _,
    ← eachOf s fun j => each 32 fun _ => (Task.keygen (G := G) (G.committee j)).excess⟩
/-- The streams that one party shares with each other party, in both orders. -/
abbrev Row (G : Setup) := Party G → PairStreams × PairStreams
/-- The rows that replies have shown, for a session and one of its parties. -/
abbrev Rows (G : Setup) := List ((SessionId G × Party G) × Row G)
/-- Uniform streams with the parties outside s. -/
def outside (s : Finset (Party G)) : PMF (Row G) :=
  (unif ({j // j ∉ s} → PairStreams × PairStreams)).map fun v j => if h : j ∉ s then v ⟨j, h⟩ else 0
/-- The row of party j in session I is drawn, unless it is there. -/
def draw (j : Party G) (rows : Rows G) (I : SessionId G) : OverIdeal (Rows G) :=
  if (rows.lookup (I, j)).isSome then pure rows else (fun v => ((I, j), v) :: rows) <$> sample (outside (seats I.1))
/-- The streams that the rows give between a party of session I and a party outside. -/
def Rows.table (rows : Rows G) (I : SessionId G) : Table G := fun a b =>
  if a ∈ seats I.1 then ((rows.lookup (I, a)).getD 0 b).1 else ((rows.lookup (I, b)).getD 0 a).2
/-- The notes on streams that are named and not drawn: a session, one of its parties and the other party. -/
abbrev Owed (G : Setup) := Set (SessionId G × Party G × Party G)
/-- The streams that the fall of j names: those of each run that has begun with j, and all those of a run of j. -/
def owes (z : Stand G) (j : Party G) : Owed G := {y | (y.2.2 = j ∨ y.2.1 = j) ∧ y.2.2 ∉ z.fallen ∧
  ∃ a ∈ z.w.runs, a.party = y.2.1 ∧ a.transcript.sid = some y.1 ∧ a.own.1.named y.2.2 = none}
/-- Run a, where V gives the noted streams with parties outside its session. -/
def fillRun (owed : Owed G) (V : SessionId G → Table G) (a : PrepRun G) : PrepRun G :=
  let named (i : Party G) := (a.own.1.named i).map fun x => a.transcript.sid.elim x fun I =>
    if i ∉ seats I.1 ∧ (I, a.party, i) ∈ owed then (V I a.party i, V I i a.party) else x
  { a with own := ({ a.own.1 with named := named }, a.own.2) }
/-- The state of the full simulator before the commit point, where V gives the streams outside each session. -/
def fill (owed : Owed G) (V : SessionId G → Table G) (w : World G) : World G := { w with
  tables := w.tables.map fun y => (y.1, fun a b => if a ∈ seats y.1.1 ∧ b ∈ seats y.1.1 then y.2 a b else V y.1 a b)
  runs := w.runs.map (fillRun owed V) }

/-- The state and the notes of the full simulator, with the rows shown and the streams noted. -/
structure Kept (G : Setup) where (z : Stand G) (n : Notes G) (rows : Rows G) (owed : Owed G)
/-- The surroundings of the steps, where F have fallen and a new session draws for the parties s. -/
def modeFor (F s : Finset (Party G)) : Mode G (StateT (State G) (Sims G)) := { Sim.modeAt F F with
  table := fun _ z n => (fun ω => ((ω.T, z), { n with coins := n.coins ++ [ω] })) <$> sample (coinsFor s) }
/-- A move, by the steps of the full simulator. A new session draws for the parties of the run that is moved. -/
def move (x : Move G) (k : Kept G) : OverIdeal (x.Reply × Kept G) :=
  let s := match x with | .reply c .. => k.z.w.runs[c]?.elim ∅ fun a => seats a.transcript.task | _ => ∅
  (fun r => (r.1.1, { k with z := r.1.2, n := r.2 })) <$> (k.z.move (Sim.hooksAt k.z.fallen) (modeFor k.z.fallen s) x).run k.n
/-- A disclosure by run a shows its streams with all parties. -/
def disclose (a : PrepRun G) : Response G × Kept G → OverIdeal (Response G × Kept G)
  | (.disclosed keys d, k) => a.transcript.sid.elim (pure (.disclosed keys d, k)) fun I => (fun rows => letI := Bad.of k.z.fallen
      (.disclosed ((fill k.owed rows.table k.z.w).own (fillRun k.owed rows.table a)).streams d, { k with rows := rows })) <$> draw a.party k.rows I
  | y => pure y
/-- The light simulator's answers. At a fall it patches as the full simulator does, and draws the party's rows. -/
def answer : (x : Act G) → Kept G → OverIdeal (x.Reply × Kept G)
  | .move (.abort c), k => do let y ← move (.abort c) k; k.z.w.runs[c]?.elim (pure y) (disclose · y)
  | .move x, k => move x k
  | .fall j, k => if k.z.May j then do
      let (z, n) := (List.range k.z.w.committed.length).foldl (Stand.patchAt k.z.fallen j) (k.z, k.n)
      let rows ← ((z.w.tables.map (·.1)).filter fun I => j ∈ seats I.1).foldlM (draw j) k.rows
      pure (some ({ z with w := fill k.owed rows.table z.w }.history j), ⟨z.without j, n, rows, k.owed ∪ owes z j⟩)
    else pure (none, k)
/-- The light simulator, with the last step of the full simulator. -/
def simulator (G : Setup) : Layer Unit (Act.Reply (G := G)) Win Unit IdealSigner.Call.Reply Box.Output where
  σ := Kept G
  Z := Empty
  V := Nothing
  ν _ := pure ()
  first _ := pure ((), ⟨.init, ⟨[], []⟩, [], ∅⟩)
  host x k := lowered (answer x k)
  last o k := (simulatorFalls G).last o (k.z, k.n)
end MoulinMajority.Adaptive.Light
