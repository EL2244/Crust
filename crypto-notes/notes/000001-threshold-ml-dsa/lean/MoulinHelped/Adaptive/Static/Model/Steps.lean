-- Counterpart under static corruption: `MoulinHelped.Model.Steps`.
import Moulin.Proof.Signer.Whole.LawSpec
import MoulinHelped.Adaptive.Static.Model.Claims
import MoulinHelped.Adaptive.Static.Model.PackedSteps
import MoulinHelped.Adaptive.Static.Proof.Packed.Base
/-! # The steps of the proof over ideal channels

This file is the static model at a given set of corrupt parties (the class Bad). It claims nothing on falls.

The proof has two parts. In the first, at the first pass of the commit point in a session the outputs may be drawn
again, uniformly among those that keep all opened relations, at a cost of 2^-329 for each run. So values opened before
the batched check show nothing beyond these relations. This holds for each plain program whose plan meets Plan.Fits,
also for one whose relations fix its outputs; a packed batch reads no plan. For the two programs of the protocol the
new outputs have the stated ideal distributions. The second part moves them to the replies of the ideal signer. A
resharing has no batched check: its dealt shares are tested later, and the first terms of Simulation pay for the tag
test and for the MACs of four rounds. The simulator for falls also reads some definitions of this file: the messages along a
transcript and the view of a session. -/
open Moulin Moulin.Proof MoulinMajority MoulinMajority.IdealSigner MoulinHelped.Adaptive.Packed
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {α β O Q : Type} {R : Q → Type}

/-- The value reads plain values below one bound and kept values below another alone. -/
def Below (n : Bool → ℕ) (x : Affine) : Prop := ∀ v v' : Dealt, (∀ b k, k < n b → v' b k = v b k) → x v' = x v
/-- What a program gets for its relations if the values y open. -/
def results (c : List (Relation Affine)) (n : Bool → ℕ) (y : List Fp) : List (Fp × Affine) :=
  List.zipWith (fun r y => (y, r + y • (1 : Affine))) (assign c n).1 y
/-- On each path the program has at most s rounds, cl relations (2^21 in one round) and pr products, reads and takes values below top alone,
and gives a result that meets last. -/
def Program.Within (top : Bool → ℕ) (last : β → Prop) : Program Affine β → (n : Bool → ℕ) → (s cl pr : ℕ) → Prop
  | .done b, _, _, _, _ => last b
  | .fail, _, _, _, _ => True
  | .step c k, n, s, cl, pr => let p := (c.map (·.pairs.length)).sum
    0 < s ∧ c.length ≤ cl ∧ c.length ≤ 2 ^ 21 ∧ p ≤ pr ∧ (∀ b, (assign c n).2 b ≤ top b) ∧
    (∀ x ∈ c, Below top x.v ∧ ∀ z ∈ x.pairs, Below top z.1 ∧ Below top z.2) ∧
    ∀ y : List Fp, y.length = c.length → (k (results c n y)).Within top last (assign c n).2 (s - 1) (cl - c.length) (pr - p)
/-- The signs, once their squares have opened. -/
def signsOf (y : Vals) (n : ℕ) : Affine := (sqrtLow (y n).1)⁻¹ • cell false n
/-- The first place of the masks in deal b. -/
def Plan.start (P : Plan) (b : Bool) : ℕ := if b then P.firstKeptMask else P.signs
/-- The plan fits the engine: sizes within the streams, and a program of at most 20 rounds whose outputs read kept values alone, where each revealed attempt has
a number below the task's attempts and its nonce is the mask of its rounding candidate plus a constant. -/
structure Plan.Fits (P : Plan) (t : Task G) : Prop where
  sized : P.Sized
  counts : P.signs ≤ 2 ^ 21 ∧ P.signs ≤ P.products ∧ (P.count t false).1 ≤ 2 ^ 22 ∧ P.kept + 8 ≤ 2 ^ 21 ∧ P.keptModQ ≤ 2 ^ 18
  parts : 5632 * t.attempts ≤ P.firstKeptMask ∧ P.firstKeptMask ≤ P.kept ∧ 5632 * t.attempts ≤ P.keptModQ ∧ (t.attempts = 0 → 2741 ≤ P.keptModQ) ∧
    (t.attempts ≠ 0 → 5632 * t.attempts + t.macCount.2 ≤ P.keptModQ)
  within : ∀ y (r : Broadcast G), (P.program (signsOf y) (candidateOf t r)).Within (if · then P.kept else P.signs + P.masks)
    (fun out => (∀ x k, Below (if · then P.kept else 0) (out.shared x k)) ∧ ∀ τ, (out.revealed τ).isSome → τ < t.attempts ∧
      ∀ g < 2816, ∃ y, ∀ v : Dealt, out.shared (.nonce τ) g v = v true (2816 * candidateOf t r τ + g) + y) P.start 20 (2 ^ 22 - P.signs) (P.products - P.signs)
  plain : t.slots = 0
/-- Each plain task has a plan that fits. A packed batch reads no plan. -/
def Fitting (ρ : Task G → Plan) : Prop := ∀ t, t.Ok → t.slots = 0 → (ρ t).Fits t
/-- The plans of key generation and of batches fit. -/
def Planned : Prop := ∀ G : Setup, G.Ok → Fitting (G := G) Task.plan

/-- The program on the coordinator's replies: its result, all opened relations, and the replies that are left. -/
def walk : Program Affine β → (Bool → ℕ) → List OpenedRelation → List (Broadcast G) → Option (β × List OpenedRelation × List (Broadcast G))
  | .done b, _, seen, γ => some (b, seen, γ)
  | .step c k, n, seen, r :: γ => let y := (List.range c.length).map fun j => (r.sum j).1
    walk (k (results c n y)) (assign c n).2 (seen ++ (List.zipWith (fun c r => (c.pairs, c.v - r)) c (assign c n).1).zip y) γ
  | _, _, _, _ => none
/-- The outputs, the list that the check weighs and the replies to the check, once the program has ended. -/
def Plan.trace (P : Plan) (d : Transcript G) : Option (Outputs Affine × List OpenedRelation × List (Broadcast G)) := let r := d.reply 3
  if 3 ≤ d.past.length then walk (P.program (signsOf r.sum) (candidateOf d.task r)) P.start
    ((List.range P.signs).map fun n => (([(cell false n, cell false n)], 0), (r.sum n).1)) (d.past.reverse.drop 3) else none
variable (ρ : Task G → Plan) (w : World G)
/-- The number of the session, in the order in which its streams were drawn. -/
def World.index (d : Transcript G) : Option ℕ := d.sid.bind fun I => (w.tables.reverse.map (·.1)).idxOf? I
/-- What party j holds in the session. -/
def World.holds (d : Transcript G) (j : Party G) : PartyState G := (w.peerRun d j).elim ⟨0, 0, 0⟩ w.own
/-- Party j's points of deal b in the session of the transcript d. -/
def World.points (d : Transcript G) (b : Bool) (j : Party G) : Vals := (ρ d.task).points d.task j (w.holds d j) b
/-- The degree + 1 least honest holders of a deal. -/
def Task.core (t : Task G) (b : Bool) : Finset (Party G) := (((t.dealtTo b).filter (· ∉ G.corrupt)).take (t.degree b + 1)).toFinset
/-- The secrets that the honest points fix. -/
def World.dealt (d : Transcript G) (b : Bool) : Vals := through G.point (d.task.core b) (w.points ρ d b) 0
/-- In a packed batch, the least honest holders of deal b, as many as fix a sharing. -/
def Packed.core (t : Task G) (b : Bool) : Finset (Party G) := (((dealtTo t b).filter (· ∉ G.corrupt)).take (degree t b + 1)).toFinset
/-- All values of a packed run, for given points. -/
def Packed.values (t : Task G) (x : Bool → Party G → Vals) : Dealt := fun b n =>
  if b then (through G.point (core t true) (x true) 0 n).1
  else (through G.point (core t false) (x false) (slotAt (n % t.slots)) (n / t.slots)).1
/-- In a packed batch the honest points, but for those of the check's coin modulo q, fit their degree, and each relation is true on the values. -/
def Packed.Sound (d : Transcript G) (x : Bool → Party G → Vals) : Prop :=
  (∀ b, ∃ c, ∀ j ∈ dealtTo d.task b, j ∉ G.corrupt →
    cut (place d.task b 11, (count d.task b).2 - 16) (x b j) = curve (degree d.task b) c (G.point j)) ∧
    Met d.task (values d.task x) (checked d.task d.reply) (spent d.task d.reply)
/-- The same points in a packed batch. -/
def World.pointsK (d : Transcript G) (b : Bool) (j : Party G) : Vals := Packed.points d.task j (w.holds d j) b
/-- In key generation and in a batch all honest points fit their degree (in a packed batch, all but those of the check's coin modulo q), and each opened relation is true on the secrets.
It asks nothing of a resharing. -/
def World.Sound (d : Transcript G) : Prop := (d.task.slots = 0 → d.task.receivers = ∅ →
  (∀ b, ∃ c, ∀ j ∈ d.task.dealtTo b, j ∉ G.corrupt → w.points ρ d b j = curve d.task.f c (G.point j)) ∧
    ∀ y ∈ (ρ d.task).trace d, Met (fun b n => (w.dealt ρ d b n).1) y.2.1) ∧ (d.task.slots ≠ 0 → Packed.Sound d (w.pointsK d))

/-- The places whose secrets are drawn again: all but the check's own values, the blinds and the audited candidates. -/
def Plan.Free (P : Plan) (d : Transcript G) (b : Bool) (n : ℕ) : Prop :=
  if b then n < P.kept ∧ ¬ (n < 5632 * d.task.attempts ∧ n / 2816 ∈ (d.reply 3).audited) else n < P.signs + P.masks
abbrev Fresh := Bool → Fin (2 ^ 22) → Fp
instance : Fintype Fresh := have : Finite (Fin (2 ^ 22) → Fp) := inferInstance; .ofFinite _
def World.merge (d : Transcript G) (x : Fresh) : Dealt :=
  fun b n => if (ρ d.task).Free d b n then nth (x b) n else (w.dealt ρ d b n).1
/-- The distribution of the sum of f + 1 dithers. -/
def Task.summed (t : Task G) : PMF Pair := (each (t.f + 1) fun _ => dither t.roundingRow).map (∑ i, · i)
def Task.blurred (t : Task G) : PMF Pair := do pure ((← normal (dev t.row.d1) (dev t.row.d2)) + (← t.excess))
/-- The secret modulo q of an attempt, if its nonce moves to x and the dithers of the f + 1 least honest holders sum to
the given value. -/
def World.mq (a : PrepRun G) (κ : PrepResult G) (h : Party G) (τ : ℕ) (x : ℕ → Fp) (δ : Pair) (k : ℕ) : Fq :=
  let t := a.transcript.task; let tot := w.secrets a κ (.nonce τ); let o := w.holds a.transcript h; let c := candidateOf t (a.transcript.reply 3) τ
  (tot k).2 - (flat ((ρ t).roundedShare t h o c) k : ℤ) +
    (flat (rounded t (fun g => x g - ((tot g).1 - (ρ t).additiveShare t h o (2816 * c + g))) (δ - w.otherDithers a.transcript h c)) k : ℤ)
/-- The uniform secrets of a resharing. -/
def World.handed (a : PrepRun G) (κ : PrepResult G) : PMF OutputShares := (unif (Fin 5976 → Twin)).map fun u => fun
  | .keyMask => if w.Doomed a.transcript then w.secrets a κ .keyMask else cut (5976, 2736) (nth u) | _ => 0
abbrev Spare := Fin (2 ^ 16) → Fq
instance : Fintype Spare := .ofFinite _
def Task.spare (t : Task G) (u : Spare) (x : Output) (k : ℕ) : Fq := match x with
  | .tieMask => if t.attempts = 0 ∧ k < 1301 then nth u k else 0
  | .macKeys => if t.attempts = 0 then (if k < 1328 then nth u (1301 + k) else 0) else if k < t.macCount.2 then nth u k else 0
  | .tagTest => if t.attempts = 0 ∧ k < 112 then nth u (2629 + k) else 0
  | _ => 0
def Packed.merge (d : Transcript G) (V : Dealt) (x : Fresh) : Dealt := fun b n => if Free d.task (d.reply 3) b n then nth (x b) n else V b n
def World.redrawK (a : PrepRun G) (κ : PrepResult G) : PMF OutputShares := let d := a.transcript; let t := d.task; let V := values t (w.pointsK d)
  (t.holders \ G.corrupt).min.elim (pure 0) fun h => do
    let v := Packed.merge d V (← Common.given (unif Fresh) fun x => Packed.Met t (Packed.merge d V x) (checked t d.reply) (spent t d.reply))
    let u ← unif Spare; let δ ← each 32 fun _ => t.summed; let out := outs t d.reply
    pure fun x k => (out.shared x k v, match x with
      | .nonce τ => if (out.revealed τ).isSome then w.mq ρ a κ h τ (out.shared x · v) (nth δ τ) k else 0
      | x => t.spare u x k)
/-- New secrets for the outputs, uniform among those that keep the opened relations. -/
def World.redraw (a : PrepRun G) (κ : PrepResult G) : PMF OutputShares := let d := a.transcript; let t := d.task
  if t.slots ≠ 0 then w.redrawK ρ a κ else if t.receivers ≠ ∅ then w.handed a κ else
  match (ρ t).trace d, (t.holders \ G.corrupt).min with
  | some (out, seen, _), some h => do
    let v := w.merge ρ d (← Common.given (unif Fresh) fun x => Met (w.merge ρ d x) seen)
    let u ← unif Spare; let δ ← each 32 fun _ => t.summed
    pure fun x k => (out.shared x k v, match x with
      | .nonce τ => if (out.revealed τ).isSome then w.mq ρ a κ h τ (out.shared x · v) (nth δ τ) k else 0
      | x => t.spare u x k)
  | _, _ => pure 0
/-- The indicator of the coarse cell of a mask. -/
def hotOf (gr : Fp) (j : ℕ) : Fp := if j < 120 ∧ gr.val / 2 ^ 37 = j then 1 else 0
abbrev Guards := Fin (2 ^ 16) → Twin
instance instFintypeGuards : Fintype Guards := have : Finite Twin := inferInstance; .ofFinite _
/-- The distribution of these secrets for the two programs: a key from the distribution of FIPS 204 with its test bits, or
nonces, noise and masks. In a batch the values modulo q follow from the new nonce and keep the rounding messages and
dithers of all rounding parties but the least honest one. -/
def World.idealOn (law : Task G → PMF Pair) (a : PrepRun G) (κ : PrepResult G) : PMF OutputShares := let t := a.transcript.task; let r := t.row
  match t, (t.holders \ G.corrupt).min with
  | .keygen _, _ => do
    let s ← keyLaw; let qm ← unif Proof.Quotient; let ω ← unif Omega; let u ← unif (Fin 1301 → Twin); let b := bits r s
    let x ← unif ((Fin 2968 → Twin) × (Fin 112 → Twin))
    pure fun | .key => cut (2944, 0) (keyAndGram r s) | .quotient => ofP (nth fun c => ((qm c).val : Fp)) | .seedCoin => ofP (nth ω)
             | .testBits => ofP (nth ![b.1.toNat, b.2.toNat]) | .tieMask => cut (21, 1301) (nth u)
             | .macKeys => cut (2968, 1328) (nth x.1) | .tagTest => cut (56, 112) (nth x.2) | _ => 0
  | .batch .., some h => do
    let m ← nth <$> unif (Fin 2816 → Fp)
    let z ← each 8 fun _ => unif (Block × (Fin 4 → Coin × Fp)); let δ ← each 32 fun _ => law t
    let y ← unif Guards
    let x (τ : ℕ) : ℕ → Fp := flat (modP (Proof.slice (z (.ofNat 8 (τ / 4))).1.nonce (.ofNat 4 τ)))
    let u (τ : ℕ) := (z (.ofNat 8 (τ / 4))).2 (.ofNat 4 τ)
    let live (τ : ℕ) (v : Vals) : Vals := if (κ.revealed τ).isSome then v else 0
    pure fun | .keyMask => ofP m | .nonce τ => live τ fun k => (x τ k, w.mq Task.plan a κ h τ (x τ) (nth δ τ) k)
             | .cross τ => live τ (ofP (below 256 fun k => ∑ b ∈ range 11, scaleOf r b * slot (x τ) b k * slot m b (255 - k)))
             | .noise τ => live τ (ofP fun | 0 => (u τ).1.gn + (u τ).2 | j + 1 => hotOf (u τ).2 j)
             | .macKeys => cut t.macCount (nth y) | _ => 0
  | .reshare .., _ => w.handed a κ
  | _, _ => pure 0
/-- The ideal distribution of the outputs, with the sum of f + 1 dithers. -/
abbrev World.ideal : PrepRun G → PrepResult G → PMF OutputShares := w.idealOn Task.summed

/-- The steps after the commit point, as distributions on a state that can be marked as lost. -/
structure Above (G : Setup) where
  (σ : Type) (takes : Task G → Party G → σ → Bool) (enter : Entry G → σ → PMF (Response G × σ))
  (after : (x : OnlineMove G) → σ → PMF (x.Reply × σ)) (lose : σ → σ) (Lost : σ → Prop)
/-- The two outputs agree at each place that party j reads after its commit. -/
def Kin (t : Task G) (j : Party G) (o o' : OutputShares) : Prop := if t.receivers = ∅ then o = o' else
  if j ∈ t.parties then o .pad - o .part = o' .pad - o' .part else o .keyMask = o' .keyMask ∧ o .pad = o' .pad
/-- A payoff on the adversary's output and the last state. -/
abbrev Pay (U : Above G) (α : Type) := α → U.σ → ℝ≥0∞
/-- The payoff is at most 1, a lost state pays nothing and stays lost, and a party reads only its own outputs, where an old party of a resharing reads its pad
and its part through their difference alone. -/
structure Above.Ok (U : Above G) (pay : Pay U α) : Prop where
  most : ∀ a s, pay a s ≤ 1
  lost : (∀ s, U.Lost (U.lose s)) ∧ (∀ a s, U.Lost s → pay a s = 0) ∧
    (∀ e s, U.Lost s → ∀ r ∈ (U.enter e s).support, U.Lost r.2) ∧ ∀ x s, U.Lost s → ∀ r ∈ (U.after x s).support, U.Lost r.2
  kin : ∀ (e : Entry G) o s, Kin e.transcript.task e.party e.out o → U.enter e s = U.enter { e with out := o } s
variable (U : Above G)
/-- Steps after the commit point, as distributions on their state. -/
abbrev Laws (U : Above G) := StateT U.σ PMF
/-- A random draw. -/
def Above.pick (p : PMF β) : Laws U β := fun s => p.map (·, s)
/-- A rule that gives the distribution of new outputs at the first commit in a session. -/
abbrev Aim (G : Setup) := World G → PrepRun G → PrepResult G → PMF OutputShares
def World.pads (d : Transcript G) (j : Party G) : Finset (Party G) :=
  {i ∈ d.task.padSet j \ G.corrupt | j ∈ d.task.receivers → i = j ∨ ∀ b ∈ w.peerRun d j, b.own.1.named i = none}
theorem World.pads_old {d : Transcript G} {j : Party G} (h : j ∉ d.task.receivers) : w.pads d j = d.task.holders \ G.corrupt := by
  rw [World.pads, filter_true_of_mem fun _ _ e => absurd e h, Task.side_old h]
/-- What the first commit adds for new secrets and new streams of the later pads. -/
def World.added (a : PrepRun G) (κ : PrepResult G) (aim : OutputShares) (π : Table G) (j : Party G) : OutputShares :=
  shiftTo a.transcript.task (w.secrets a κ) aim j + Pi.single .pad (padOver j (w.pads a.transcript j) (fun i => (π j i, π i j)) .online)
/-- If stop is set, a first commit that is not sound loses the game. The first commit moves the secrets by aim in the
sessions with a number below k. -/
def mode' (stop : Bool) (aim : Aim G) (k : ℕ) : Mode G (Laws U) where
  table _ := U.pick (unif _)
  dither _ a := U.pick (nth <$> each 64 fun _ => dither a.transcript.task.roundingRow)
  takes t j s := pure (U.takes t j s, s)
  firstCommit w a κ := if stop ∧ ¬ w.Sound ρ a.transcript then fun s => pure (0, U.lose s)
    else if ∃ n ∈ w.index a.transcript, n < k then U.pick (do pure (w.added a κ (← aim w a κ) (← unif (Table G)))) else pure 0
  enter := U.enter
  online := U.after
/-- The empty state. -/
def World.empty : World G := ⟨[], [], [], []⟩
variable {U}
/-- One move of the game as a distribution. -/
def step (μ : Mode G (Laws U)) (x : Move G) (z : World G × U.σ) : PMF (x.Reply × World G × U.σ) :=
  ((answer ρ μ x z.1).run z.2).map fun r => (r.1.1, r.1.2, r.2)
/-- The mean payoff of the adversary from the first state. -/
def worth (μ : Mode G (Laws U)) (pay : Pay U α) (A : Prog (Move G) Move.Reply α) (s : U.σ) : ℝ≥0∞ :=
  Hop.val (step ρ μ) (fun a z => pay a z.2) A (.empty, s)
/-- A statement for all setups, plans that fit, later steps, payoffs and adversaries. -/
def Always (p : ∀ (G : Setup) (ρ : Task G → Plan) (U : Above G), (Mode G (Laws U) → ℝ≥0∞) → Prop) : Prop :=
  ∀ G α ρ U (pay : Pay U α) A s, G.Ok → Fitting ρ → U.Ok pay → p G ρ U fun μ => worth ρ μ pay A s

/-- Soundness of the batched check and the degree test. -/
def CheckSound : Prop := Always fun G ρ U W => ∀ aim,
  W (mode' ρ U false aim 0) ≤ W (mode' ρ U true aim 0) + G.maxRuns * .ofReal (2 ^ (-329.2 : ℝ))
/-- The outputs of session number k may be drawn again. -/
def Redraws : Prop := Always fun _ ρ U W => ∀ k, W (mode' ρ U true (·.redraw ρ) k) ≤ W (mode' ρ U true (·.redraw ρ) (k + 1))
/-- A table of all oracles. -/
abbrev Oracles := (z : Ora) → z.Ans
/-- The game's own steps after the commit point, at the table g, with a mark for a loss. -/
def later (G : Setup) (g : Oracles) : Above G where
  σ := State G × Bool
  takes t j s := (s.1.share t j).isSome
  enter e s := (fixed g (State.enter realHooks e s.1)).map fun r => (r.1, r.2, s.2)
  after x s := (fixed g (State.answer realHooks x s.1)).map fun r => (r.1, r.2, s.2)
  lose s := (s.1, true)
  Lost s := s.2
/-- The payoff of the last step, and 0 once the game is lost. -/
def paid (g : Oracles) (last : α → State G → X Bool) : Pay (later G g) α := fun a s => if s.2 then 0 else fixed g (last a s.1) true
/-- The last step reads shares, reports, tags and online phases alone. -/
def Outer (last : α → State G → X Bool) : Prop := ∀ a s runs, last a { s with runs := runs } = last a s
/-- At a fixed table the game is the first game of the steps, and its steps after the commit point meet the premise on the
layer above. -/
def Ends : Prop := ∀ (G : Setup) (α : Type) g (last : α → State G → X Bool) (A : Adversary G α), G.Ok → Outer last →
  (later G g).Ok (paid g last) ∧ fixed g ((game last).play A) true =
    worth Task.plan (mode' Task.plan (later G g) false World.ideal 0) (paid g last) (A ()) (GameState.init.2, false)
def upper (g : Oracles) (last : α → State G → X Bool) (A : Adversary G α) : ℝ≥0∞ :=
  worth Task.plan (mode' Task.plan (later G g) true World.ideal G.maxRuns) (paid g last) (A ()) (GameState.init.2, false)
/-- The simulation over the ideal signer. The first terms pay for the tag test and for lies in the fast rounds. -/
def Simulation : Prop := ∀ (G : Setup) g (A : Adversary G Win), G.Ok → upper g (adversaryWins true) A ≤
  (G.maxRuns / 2 ^ 335 + G.maxRuns / 2 ^ 169) + .ofReal (samplerFactor G) * fixed g ((idealGame G.caps).play ((simulator G).run A)) true

/-- A reply with the list that it carries. -/
abbrev Got (G : Setup) := Broadcast G × (Party G → Vals)
/-- The steps that are left after the replies. -/
def PartySteps.after : PartySteps G O Q R β → List (Got G) → PartySteps G O Q R β
  | .send _ k, r :: l => (k r.1 r.2).after l
  | p, _ => p
/-- The messages that the steps send along the replies, oldest first. -/
def PartySteps.sent : PartySteps G O Q R β → List (Got G) → List (Outgoing G O)
  | .send s k, r :: l => s :: (k r.1 r.2).sent l
  | .send s _, [] => [s]
  | _, _ => []
/-- The replies of a transcript, oldest first. -/
def Transcript.gots (d : Transcript G) : List (Got G) := d.past.reverse.map fun r => (r, r.list)
def Transcript.upto (d : Transcript G) (n : ℕ) : Transcript G := ⟨d.task, d.past.drop (d.past.length - n)⟩
def steps (a : PrepRun G) : PreCommit G (PrepResult G) := (ρ a.transcript.task).party a.transcript.task a.party
/-- What holds of one run: its task, its replies, its messages and the tags that it has checked. -/
structure World.Fine (c : ℕ) (a : PrepRun G) : Prop where
  task : a.transcript.task.Ok ∧ a.party ∈ (a.transcript.task.parties ∪ a.transcript.task.receivers) \ G.corrupt
  nonce : ∀ r ∈ a.transcript.past.getLast?, r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length
  mate : a.transcript.past ≠ [] → w.peerRun a.transcript a.party = some a ∧ (w.index a.transcript).isSome
  sent : a.log.reverse.map (·.1) = (steps ρ a).sent a.transcript.gots
  wait : ∀ k ∈ a.wait, ∃ s, (steps ρ a).after a.transcript.gots = .send s k
  kept : ∀ κ, a.result = some κ ↔ (steps ρ a).after a.transcript.gots = .done κ
  length : a.transcript.past.length ≤ a.log.length
  tested : ∀ n r y, a.transcript.past.reverse[n]? = some r → a.log.reverse[n]? = some y → (y.1.lists → r.list a.party = y.2.entry a.party) ∧
    ∀ j ∈ y.1.echo.erase a.party \ G.corrupt, (n = 2 → ¬ w.KeysDiffer a j) ∧ ∃ τ ∈ w.tags, τ.1 = j ∧ τ.2.1 = a.transcript.upto n ∧ τ.2.2 a.party = r.list j
  early : (a.transcript.past.length < 1 → a.own.1.named = fun _ => none) ∧ (a.transcript.past.length < 2 → a.own.1.received = 0) ∧
    (¬ (2 ≤ a.transcript.past.length ∧ a.party ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0) → a.own.2 = 0) ∧
    ∀ j ∉ G.corrupt, a.own.1.named j ≠ none → a.transcript.task matches .keygen _ ∨ j ∈ a.transcript.task.receivers ∨ a.party ∈ a.transcript.task.receivers
/-- Each run is fine, and the tags, tables and commits are those of the runs. -/
structure World.Tidy : Prop where
  runs : ∀ c a, w.runs[c]? = some a → w.Fine ρ c a
  count : w.runs.length ≤ G.maxRuns ∧ w.tables.length ≤ w.runs.countP (·.transcript.past ≠ []) ∧
    ∀ t : Task G, w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) ≤ t.cap.2
  tables : (w.tables.map (·.1)).Nodup
  tags : ∀ τ, τ ∈ w.tags ↔ ∃ a ∈ w.runs, ∃ n y, a.log.reverse[n]? = some y ∧ a.party ∈ y.1.echo ∧ τ = (a.party, a.transcript.upto n, y.2.entry)
  passed : (w.committed.map (·.1)).Nodup ∧ ∀ I, I ∈ w.committed.map (·.1) ↔ ∃ a ∈ w.runs, a.transcript.sid = some I ∧ a.result.isSome
/-- What the coordinator saw is what the values of the runs give. -/
def World.Seen : Prop := ∀ a ∈ w.runs, ∀ y ∈ a.log, y.2 = y.1.body (w.own a)
/-- Both. -/
structure World.Sane : Prop extends w.Tidy ρ where
  seen : w.Seen
def Moves (x : Move G) (y : x.Reply × World G) : Prop := ∃ μ : Mode G Id, answer ρ μ x w = y
/-- Each move keeps the invariants, and each point of a step's support is a move. -/
def Keeps : Prop := ∀ (G : Setup) (ρ : Task G → Plan), G.Ok → Fitting ρ → World.empty.Sane ρ ∧
  (∀ (x : Move G) w y, w.Sane ρ → Moves ρ w x y → y.2.Sane ρ) ∧
  ∀ (U : Above G) (μ : Mode G (Laws U)) x z, ∀ r ∈ (step ρ μ x z).support, Moves ρ z.1 x (r.1, r.2.1)
/-- The run has sent the echo on which parties commit. -/
def Run.Locked {H : Type} (a : Run G H O Q R β) : Prop := ∃ y ∈ a.log, y.1.step matches .commit
/-- When a party passes the commit point, each honest party has sent the commit echo on the same transcript up to the last
reply. -/
def AllCommitted : Prop := ∀ (G : Setup) (ρ : Task G → Plan) (w : World G), G.Ok → Fitting ρ → w.Sane ρ → ∀ a ∈ w.runs, ∀ κ ∈ a.result,
  ∀ j ∈ (a.transcript.task.parties ∪ a.transcript.task.receivers) \ G.corrupt, ∃ b ∈ w.peerRun a.transcript j, b.Locked ∧ b.log.length = a.transcript.past.length ∧
    b.transcript.upto (a.transcript.past.length - 1) = a.transcript.upto (a.transcript.past.length - 1) ∧ ∀ r l k s, (steps ρ b).after (b.transcript.upto
      (a.transcript.past.length - 1)).gots = .send s k → k r l = if j ∈ a.transcript.task.holders ∪ a.transcript.task.receivers then .done κ else .fail
/-- At a sound first commit the programs give the stated distributions. -/
def ProgramLaws : Prop := ∀ (G : Setup) (w : World G), G.Ok → w.Seen → ∀ c a κ, w.runs[c]? = some a → w.Fine Task.plan c a →
  a.result = some κ → w.Sound Task.plan a.transcript → w.redraw Task.plan a κ = w.ideal a κ

/-- The task, its plan, and what private parts and draws gave each party. -/
structure SessionView (G : Setup) where (t : Task G) (P : Plan) (own : Party G → Private G × (ℕ → Pair))
variable (S : SessionView G) (T : Table G)
/-- What party j holds, when T gives the streams between honest parties. -/
def SessionView.holds (j : Party G) : PartyState G :=
  ⟨fun i => ((S.own j).1.named i).getD (if i ∈ G.corrupt then 0 else (T j i, T i j)), (S.own j).1.received, (S.own j).2⟩
/-- The coordinator has named no stream between two honest parties of s and s'. -/
def SessionView.Keyed (s s' : Finset (Party G)) : Prop :=
  ∀ i ∈ s \ G.corrupt, ∀ j ∈ s' \ G.corrupt, i ≠ j → (S.own i).1.named j = none ∧ (S.own j).1.named i = none
/-- The session with transcript d, as its runs hold it. -/
def World.sessionView (d : Transcript G) : SessionView G := ⟨d.task, ρ d.task, fun j => (w.peerRun d j).elim (⟨fun _ => none, 0, ∅⟩, 0) (·.own)⟩
/-- The committee of the holders of deal b. -/
def Task.land (t : Task G) (b : Bool) : ℕ := match t, b with | .reshare _ _ ρ, true => ρ | _, _ => t.committee
/-- A translation of the streams of deal b moves each honest point of value n by δ n times Z, and the honest dealers' own
parts by δ in sum. It moves no entry, no stream of another use and no stream with a corrupt party. -/
def Shifts : Prop := ∀ (G : Setup) (t : Task G) (b : Bool), G.Ok → t.Ok → ∃ shift : Vals →ₗ[Twin] Table G,
  (∀ δ i j u, u ≠ .point b → u ≠ .deal b → shift δ i j u = 0) ∧ ∀ S : SessionView G, S.t = t → S.P.Fits t →
    S.Keyed t.dealers.toFinset (t.dealtTo b).toFinset → ∀ T δ, let T' := T + shift δ
    (∀ j ∉ G.corrupt, S.P.entry t j (S.holds T' j) b = S.P.entry t j (S.holds T j) b ∧ (j ∈ t.dealtTo b →
      S.P.points t j (S.holds T' j) b = S.P.points t j (S.holds T j) b + vanishing (t.land b) j • cut (S.P.count t b) δ)) ∧
    let part (T : Table G) := ∑ j ∈ t.dealers.toFinset \ G.corrupt, S.P.outputs t b [j] fun _ => (S.holds T j).curve t j b 0
    part T' = part T + cut (S.P.count t b) δ
def PadsMove : Prop := ∀ (G : Setup) (s : Finset (Party G)) (u : Use) (h : Party G), h ∈ s \ G.corrupt →
  ∃ move : (Party G → Vals) →ₗ[Twin] Table G, (∀ v i j u', u' ≠ u → move v i j u' = 0) ∧ ∀ S : SessionView G, S.Keyed s s → ∀ T v,
    ∀ j ∈ s \ G.corrupt, padOver j s (S.holds (T + move v) j).streams u = padOver j s (S.holds T j).streams u +
      cut (2 ^ 21, 2 ^ 21) (if j = h then -∑ i ∈ (s \ G.corrupt).erase h, v i else v j)

/-- The streams and the dithers of one session. -/
abbrev Draw (G : Setup) := Table G × (Party G → Fin 64 → Pair)
/-- The dithers of party j. -/
def Draw.dith (ω : Draw G) (j : Party G) : ℕ → Pair := nth (ω.2 j)
def Mode.given (μ : Mode G (Laws U)) (k : ℕ) (ω : Draw G) : Mode G (Laws U) := { μ with
  table := fun w => if w.tables.length = k then pure ω.1 else μ.table w
  dither := fun w a => if w.index a.transcript = some k then pure (ω.dith a.party) else μ.dither w a }
def drawLaw : PMF (Draw G) := do
  pure (← unif (Table G), ← each G.n fun j => each 64 fun _ => dither (G.roundingRow (G.committee j)))
def Early' : Prop := Always fun _ ρ U W => ∀ stop aim n k,
  W (mode' ρ U stop aim n) = avg drawLaw fun ω => W ((mode' ρ U stop aim n).given k ω)
/-- The state in which session number k has the streams and dithers ω. -/
def World.put (k : ℕ) (ω : Draw G) : World G := { w with
  tables := w.tables.zipIdx.map fun y => if y.2 + k + 1 = w.tables.length then (y.1.1, ω.1) else y.1
  runs := w.runs.map fun a => if a.party ∈ a.transcript.task.rounders ∧ w.index a.transcript = some k ∧ 2 ≤ a.transcript.past.length ∧ a.transcript.task.attempts ≠ 0 then
    { a with own := (a.own.1, ω.dith a.party) } else a }
def World.Explains (k : ℕ) (ω : Draw G) : Prop := (w.put k ω).Sane ρ
def World.Dead (k : ℕ) : Prop := ∃ a ∈ w.runs, w.index a.transcript = some k ∧
  (a.wait.isNone ∧ ¬ a.Locked ∨ a.transcript.task.receivers = ∅ ∧ ∃ j ∈ a.transcript.task.parties \ G.corrupt, j ≠ a.party ∧ a.own.1.named j ≠ none)
end MoulinHelped.Adaptive
