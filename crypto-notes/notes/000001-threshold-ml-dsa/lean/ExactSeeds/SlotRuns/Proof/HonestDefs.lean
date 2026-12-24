import ExactSeeds.SlotRuns.Proof.Sums
import ExactSeeds.SlotRuns.Proof.Check
import ExactSeeds.SlotRuns.Statement.Completes
import ExactSeeds.Proof.RunsCarry
/-! Honest runs on slots: true replies, the path that they give, and the game as a host. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof.Runs (Scene liveOf)
open scoped ENNReal

/-! ## The path of true replies over the ideal engine -/

section Trail
variable (E : Scene) (r : RunReq E.Γ.N) (h : Held E.ρ)
/-- The reply that the honest coordinator gives at a view. -/
def trueReply (v : List Reply) : Reply :=
  match E.stepAt r v with
  | .top => .tops (E.top0 r h)
  | .shift false => .shifts (E.s0 r h)
  | .shift true => .shifts (E.s1 r h)
  | .mark false => .marks (E.φ0 r h)
  | .mark true => .marks (E.φ1 r h)
  | .verdict .. => .pass
  | .low a g => .low (E.lowAt r h v a g)
  | .band _ g D => .band (E.bandAt r h g D)
  | _ => .tick
/-- True replies from a view on, each at a step after which the run goes on. -/
inductive Trail : List Reply → List Reply → Prop
  | nil (v) : Trail v []
  | cons {v zs} : liveOf (E.stepAt r v) = true → Trail (v ++ [trueReply E r h v]) zs → Trail v (trueReply E r h v :: zs)
/-- The output at a last view. -/
def outAt (v : List Reply) : Option Sig :=
  match E.stepAt r v with
  | .release a => some (E.sigAt r h v a)
  | _ => none
end Trail

namespace Setup
/-- The same data for the ideal engine. -/
abbrev scene (X : Setup) : Scene := ⟨X.H, X.Γ, X.ρ, X.C, X.cap, X.a, X.s⟩
variable {X : Setup}

/-! ## The path of true replies on slots -/

/-- The true replies at the places of a round. -/
def Vals.reply (V : X.Vals) (u : X.G.Sight) : X.G.Msg := u.keep X.t fun a => V.truth (u.seen a) u.one
/-- One round on true replies. -/
def Vals.Round (V : X.Vals) (u v : X.G.Sight) : Prop := ∃ y, X.Takes u (V.reply u) y ∧ v = X.next u (V.reply u) y
/-- Any number of rounds on true replies. -/
abbrev Vals.Exact (V : X.Vals) := ReflTransGen V.Round
/-- The first view fits the profile and the values. -/
structure Basis (h : Held X.ρ) (u₀ : X.G.Sight) : Prop where
  first : X.First u₀
  fit : Fit u₀.req
  parts : ∀ a < u₀.req.attempts.length, h.parts (u₀.seen a).name = ((u₀.seen a).kept, (u₀.seen a).fresh)
  hot : ∀ x ∈ u₀.req.attempts, ∀ P j, ∃ l < 32, (h.slots x P j).B = unit (some l)
/-- A bound on the chance that the coin of a level of this round meets a node. -/
def cost (u : X.G.Sight) : ℝ≥0∞ := ∑ c, if u.level X.t c ≠ none then 15 / (Fintype.card (X.G.K c) : ℝ≥0∞) else 0
/-- On true replies the run ends within the given number of rounds, whose costs sum to at most the given bound. -/
inductive Vals.Course (V : X.Vals) : X.G.Sight → ℕ → ℝ≥0∞ → Prop
  | done {u n ε} : ¬ u.Goes X.t → V.Course u n ε
  | more {u n ε ε'} : u.Goes X.t → (∀ y, ¬ u.Stops X.t y.2 → V.Course (X.next u (V.reply u) y) n ε) → cost u + ε ≤ ε' →
      V.Course u (n + 1) ε'
variable (X) in
/-- The message of a party: a corrupt one runs the honest code on the named points and the known streams. -/
def spoken (μ : X.G.Streams) (m : X.Mem) (st : X.St) (u : X.G.Sight) (j : X.G.H) : X.G.Sent :=
  if j ∈ X.C then message X.A X.t (m.named j) m.streams u j else message X.A X.t (X.points m st j) (μ.mix X.C m.streams) u j
/-- The table holds no call of the chain beyond the round `n`. -/
def Fresh (T : X.Tb) (n : ℕ) : Prop := ∀ r g e, n < r → T (.chain r g e) = none
/-- The table has kept its entries. -/
def Larger (T T' : X.Tb) : Prop := ∀ z y, T z = some y → T' z = some y
end Setup

/-! ## The game as a host -/

/-- The data of one game, with the hidden streams and with what the coordinator names. -/
structure Trial extends Setup where
  (E : Rho → Mat) (μ known : G.Streams) (points : G.H → G.Wires)
namespace Trial
variable (Y : Trial)
abbrev W : World := .plain Y.H Y.E
abbrev Drive := Driver Y.H Y.E Y.G Y.ρ
abbrev Full := (Y.Mem × Y.St) × Y.Tb
/-- The parties, with calls to the oracle alone. -/
def side : Y.G.Side Y.ρ Y.G.Hash Hash.Ans Y.St := parties Y.ρ Y.C Y.cap (fun y => pure (Y.H y)) Y.a Y.s Y.μ
def acts := front (Q₀ := Y.W.Q) (R₀ := Y.W.R) (fun y => Empty.elim y) call (fun y => pure (Y.H y)) Y.pk Y.side
/-- The parties and the oracle as one host. -/
def play := under (ro Y.G.uniform) Y.acts
/-- The result and last state of a program are related to a value of `p`, up to the error `ε`. -/
def Near {α β : Type} (ε : ℝ≥0∞) (P : Y.Drive α) (s : Y.Full) (p : PMF β) (Rel : α → Y.Full → β → Prop) : Prop :=
  Coupled (fun r b => Rel r.1 r.2 b) 1 ε (lawWith Y.play P s) p
/-- The result and last state of a program meet `Post`, but for the chance `ε`. -/
def Likely {α : Type} (ε : ℝ≥0∞) (P : Y.Drive α) (s : Y.Full) (Post : α → Y.Full → Prop) : Prop :=
  Y.Near ε P s (.pure ()) fun a s' _ => Post a s'
/-- A memory with the points and streams that the coordinator uses for corrupt parties. -/
def model : Y.Mem := { Mem.start Y.G Y.ρ with named := Y.points, known := some (sameMasks Y.known) }
/-- The values of wires and streams. -/
def truths (st : Y.St) : Y.Vals := Y.vals Y.μ Y.model st
variable {Y}
/-- Between batches, the memory `d` of the coordinator and the public memory `m` agree with what the coordinator has named, masks and
blinds apart. -/
structure Stands (d m : Y.Mem) : Prop where
  reqs : m.reqs = d.reqs
  digest : m.digest = d.digest
  known : m.known ≠ none
  pads : m.streams.pad = Y.known.pad ∧ m.streams.verdict = Y.known.verdict ∧ m.streams.mac = Y.known.mac ∧
    m.streams.cover = Y.known.cover
  named : ∀ l c w, (∀ b, Wire.batch c w = some b → b < d.reqs.length) → m.named l c w = Y.points l c w
  later : ∀ b, d.reqs.length ≤ b → ¬ m.passed b
/-- They agree also on the masks and blinds of the newest batch. -/
structure Agree (d m : Y.Mem) : Prop extends Stands d m where
  masks : ∀ x : Name, x.1 + 1 = d.reqs.length → m.streams.mask (d.tag x) = (sameMasks Y.known).mask (d.tag x) ∧
    m.streams.blind (d.tag x) = (sameMasks Y.known).blind (d.tag x)
variable (Y) in
/-- The same game, where the coordinator names the masks and blinds of `t`. -/
abbrev anew (t : Y.G.Streams) : Trial := { Y with known := { Y.known with mask := t.mask, blind := t.blind } }
/-- The request lies within the caps, and names items of batches that the coordinator has run, with the values `h`. Its attempts are
of the newest batch. -/
structure Within (d : Y.Mem) (h : Held Y.ρ) (r : RunReq Y.Γ.N) : Prop where
  caps : r.attempts.length ≤ Y.G.most ∧ r.gates.length ≤ Y.G.most ∧ ∀ y ∈ r.attempts ++ r.gates, y.2 < 2 ^ 16
  parts : ∀ x ∈ r.attempts, (d.reqs[x.1]?).bind (·.attempts[x.2]?) = some (h.parts x) ∧ (h.parts x).1.1 < d.reqs.length ∧
    (h.parts x).2.1 < d.reqs.length
  gates : ∀ x ∈ r.gates, x.1 < d.reqs.length
  hot : ∀ x ∈ r.attempts, ∀ P j, ∃ l < 32, (h.slots x P j).B = unit (some l)
  newest : ∀ x ∈ r.attempts, x.1 + 1 = d.reqs.length
/-- What a whole run leaves in the state of the parties. An attempt settles if the run names no earlier round of approval. -/
structure Ran (r : RunReq Y.Γ.N) (n : ℕ) (st : Y.St) (p : Option Sig × List Reply) (s : Y.St) : Prop where
  out : p.1 = ExactSeeds.Proof.Runs.output (E := Y.scene) r st.values
  given : ∀ y, y ∈ s.given ↔ y ∈ st.given ∨ ∃ σ ∈ p.1, y = (r.msg, σ)
  settles : ExactSeeds.Proof.Runs.Settles (E := Y.scene) r.msg st s
  settled : r.again = false → ∀ a ∈ r.attempts, s.settled a ≠ none
  same : s.values = st.values ∧ s.batches = st.batches ∧ s.count = st.count ∧ s.owner = st.owner ∧ s.errors = st.errors
  others : ∀ j ∉ r.O \ Y.C, s.party j = st.party j
  three : p.2.length = 3 ↔ unmarked r [Y.scene.φ0 r st.values] = []
  closed : p.2.length = 3 → ∀ j ∈ r.O \ Y.C,
    s.party j = (ExactSeeds.Proof.Runs.begun (E := Y.scene) r n (st.party j)).closeRun Y.Γ n ⟨r, true, p.2, true⟩
variable (Y) in
/-- The error of a run: none if it closes at its low parts. -/
def risk (r : RunReq Y.Γ.N) (h : Held Y.ρ) : ℝ≥0∞ :=
  if unmarked r [Y.scene.φ0 r h] = [] then 0 else r.attempts.length * .ofReal Y.G.nodeChance
end Trial
end ExactSeeds.SlotRuns.Proof
