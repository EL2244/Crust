import MoulinMajority.Sealed.Identify.Complete
import MoulinMajority.Proof.Findings.AuditRun
import MoulinMajority.Proof.Findings.Clean
/-! # The steps of the proof that each failure leaves a finding -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Sessions (types Room pairOf)
open MoulinMajority.Find (BadOf totalsOf RowEvent residues)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V : Type} {D : Form G V}

abbrev Reading (G : Setup) := Prog (Oracle G) (Oracle.Ans G)
/-- The program with uniform salts, and all its logs. -/
def Cheaters.logged (dec : Reader G) (B : Cheaters D) (n : ℕ) : Threshold.Adversary (layered D) (RunSummary G × Held G) := fun z =>
  (B.opened dec n z).via fun | .inl x => call x | .inr _ => sample (unif Dig)
def chanceOf (dec : Reader G) (B : Cheaters D) (n : ℕ) (goal : Goal (layered D) (RunSummary G × Held G)) : ℝ :=
  (model D).adv (.random (Oracle.law G)) G.corrupt goal (B.logged dec n)
/-- The dither at a point, as expand reads it. -/
def ditherRead (u rid salt : Dig) (j : Party G) (k : Fin 64) : Reading G Pair := ditherAt j <$> at' (.dither u rid salt j k)
variable (d : Shown G)
/-- What the replay takes party i to hold. -/
def Shown.own (i : Party G) : Reading G (PartyState G) := if i ∈ d.t.parties then do
    let u ← each G.n fun j => if j ∈ partners d.t i then do pure (← at' (.streams (d.key i j) i j), ← at' (.streams (d.key i j) j i)) else pure 0
    let e ← each 64 fun k => if k ∈ places d.t i then ditherRead (d.seed i k) d.h.rid d.h.salt i k else pure 0
    pure ⟨u, d.h.log.rounds.zipIdx.foldl (fun x y => d.t.receives y.2 x (y.1.2.priv i).received) 0, nth e⟩
  else pure ⟨0, 0, 0⟩
/-- The hash f has one input at most for each value. -/
def oneToOne (f : Dig → Reading G Bind) : Reading G Prop :=
  (fun y => Injective y) <$> each (Fintype.card Dig) fun k => f ((Fintype.equivFin Dig).symm k)
/-- The hashes of all seeds and run keys of the batch bind. -/
def Shown.binds : Reading G Prop := (fun y => ∀ i, y i) <$> each G.n fun i => if i ∈ d.t.parties then do
    let a ← (places d.t i).mapM fun k => oneToOne fun u => at' (.bindSeed u (d.h.nonces i) i k)
    let b ← (partners d.t i).mapM fun j => oneToOne fun u => at' (.bindKey u d.h.rid (pairOf i j))
    pure ((∀ p ∈ a, p) ∧ ∀ p ∈ b, p)
  else pure True
/-- The seeds and run keys meet their hashes of round 2. -/
def Shown.meets : Reading G Prop := (fun y => ∀ i, y i) <$> each G.n fun i => if i ∈ d.t.parties then do
    pure ((← (places d.t i).mapM fun k => at' (.bindSeed (d.seed i k) (d.h.nonces i) i k)) = d.h.seeds i ∧
      (← (partners d.t i).mapM fun j => at' (.bindKey (d.key i j) d.h.rid (pairOf i j))) = d.h.keys i)
  else pure True
/-- The entry for the batch with salt number k, if hashes bind and its secrets meet them, passes the test on what the parties hold. -/
def entry (k : ℕ) (y : Held G) (test : Shown G → (Party G → PartyState G) → Prop) : Reading G Prop :=
  (y.shown.find? (·.h.no = k)).elim (pure False) fun d => do
    pure ((← d.binds) ∧ (← d.meets) ∧ d.t.Batch ∧ Find.Few d.t ∧ test d (← each G.n d.own))
def loose : Goal (layered D) (RunSummary G × Held G) := fun y _ => (fun l => ∃ p ∈ l, ¬ p) <$> (y.2.shown.filter (·.t.Ok)).mapM (·.binds)
def hit (k : ℕ) : Goal (layered D) (RunSummary G × Held G) := fun y g => do
  pure ((← entry k y.2 fun d o => BadOf d.t (totalsOf d.t o)) ∧ Budget g.log)
def row (k : ℕ) : Goal (layered D) (RunSummary G × Held G) := fun y _ =>
  entry k y.2 fun d o => ∃ x ∈ d.h.log.rounds[2]?, RowEvent d.t x.2.broadcast (residues d.t o)

/-- An empty finding comes from a clean replay. -/
def Splits : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec (B : Cheaters D) n, G.Ok →
  odds dec B n Silent ≤ chanceOf dec B n loose + ∑ k ∈ range n, (chanceOf dec B n (hit k) + chanceOf dec B n (row k))
def Binds : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec (B : Cheaters D) n M c (v : Gains), G.Ok → v.Bounds marked (B.opened dec n) →
  Common.Sends marked (B.opened dec n) M → own G M ≤ c → chanceOf dec B n loose ≤ max 0 (v.search 1 c (1 / 2 ^ 513))
def Rows : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec (B : Cheaters D) n k M c (v : Gains), G.Ok → Grows v → v.Bounds marked (B.opened dec n) →
  Common.Sends marked (B.opened dec n) M → own G M ≤ c →
  Near (chanceOf dec B n (row k)) rowChance (v.freshX 1 c 1 (1 / 2 ^ 512)) (v.freshE 1 c 1 (1 / 2 ^ 512))
/-- The game over ideal channels, with a verdict on both states. -/
def wideGame {α : Type} (last : α → GameState G → X Bool) : Game Unit (Move.Reply (G := G)) α :=
  .on Ora.law (pure ((), GameState.init)) Sessions.core last
/-- All honest runs of the session wait for the reply to round 2, and with the private parts x the dealt totals would stop the run. -/
def Doomed (I : SessionId G) (x : Party G → Bool → Party G → Vals) (w : World G) : Prop := I.1.Batch ∧ Find.Few I.1 ∧ ∃ a : Party G → PrepRun G,
  (∀ j ∈ I.1.parties \ G.corrupt, a j ∈ w.runs ∧ (a j).party = j ∧ (a j).transcript.sid = some I ∧ (a j).transcript.past.length = 1 ∧ (a j).wait.isSome) ∧
  BadOf I.1 (totalsOf I.1 fun j => { w.own (a j) with received := x j })
/-- An adversary names such a session with small chance, however it picks among sessions. -/
def Blinds : Prop := ∀ (G : Setup) (A : Adversary G (SessionId G × (Party G → Bool → Party G → Vals))), G.Ok →
  (wideGame fun y z => pure (decide (Doomed y.1 y.2 z.1))).chance A ≤ sourceChance
def Hits : Prop := Blinds → ∀ (G : Setup) (V : Type) (D : Form G V) dec (B : Cheaters D) n k n₀ M₀ S₀ M (v : Gains), G.Ok → Room D.driver n₀ M₀ S₀ M →
  Reads D dec → Reported D → Grows v → v.Bounds marked (B.opened dec n) → Common.Sends marked (B.opened dec n) M → let c := n₀ + own G M
  Near (chanceOf dec B n (hit k)) sourceChance (rootTerm v G c M) (addedTerm v G c M)
end MoulinMajority.Sealed.Identify
