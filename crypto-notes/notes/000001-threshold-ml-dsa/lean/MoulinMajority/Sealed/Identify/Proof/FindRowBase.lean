import MoulinMajority.Sealed.Identify.Proof.FindPlan
import MoulinMajority.Sealed.Identify.Proof.Plan
/-! # The rows of the audit: new dithers at one salt, and the steps -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Row
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Sessions (pairOf)
open MoulinMajority.Find (RowEvent rowDraw)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {V α Q : Type} {D : Form G V} {R : Q → Type}

abbrev Octet := Fin 8 → Stream
/-- All streams of dithers at one salt, by seed, identifier, party and place. -/
abbrev Fn (G : Setup) := Dig × Dig × Party G × Fin 64 → Octet
def dith (i : Party G) (s : Octet) : Pair := ditherOf (G.roundingRow (G.committee i)) (nth s)
/-- The answer at a point of a dither, from its streams. -/
def conv (u rid salt : Dig) (i : Party G) (k : Fin 64) (s : Octet) : (Point.dither u rid salt i k).Ans := s
theorem eval_dither {o : Table G} {u rid salt i k s} (h : o (.inr (.dither u rid salt i k)) = conv u rid salt i k s) :
    Hop.eval o (ditherRead u rid salt i k) = dith i s := congrArg (dith i) h
def ind (p : Prop) : ℝ≥0∞ := if p then 1 else 0
/-- An input of f with the value y. -/
def chosen (f : Dig → Bind) (y : Bind) : Dig := if h : ∃ u, f u = y then h.choose else 0
variable (o : Table G) (s : Shot G)
def seedOf (i : Party G) (k : Fin 64) : Dig :=
  chosen (fun u => o (.inr (.bindSeed u (s.h.nonces i) i k))) ((s.h.seeds i).getD ((places s.t i).idxOf k) 0)
def keyOf (i j : Party G) : Dig := chosen (fun u => o (.inr (.bindKey u s.h.rid (pairOf i j)))) ((s.h.keys i).getD ((partners s.t i).idxOf j) 0)
/-- The private part of the reply to round 2. -/
def handedOf (j : Party G) : Bool → Party G → Vals := if s.t.slots = 0 then fun k i => (s.b i).deal k j else fun d _ => s.h.log.gives s.t 2 s.b d j
def maskOf (i : Party G) (k : ℕ) : Both Moulin.Fp := both (after (2816 * k) (s.t.plan.additiveShare s.t i
  ⟨fun j => if j ∈ partners s.t i then (o (.inr (.streams (keyOf o s i j) i j)), o (.inr (.streams (keyOf o s i j) j i))) else 0, handedOf s i, 0⟩))
/-- The residues of the rounding, where the hashes of the shot fix the masks and the seeds, and F gives the dithers. -/
def restOf (F : Fn G) (i : Party G) (k : ℕ) : Pair := residue s.t.row (maskOf o s i k) (nth (fun c => dith i (F (seedOf o s i c, s.h.rid, i, c))) k)
/-- The entry goes on from the shot s with the salt u. -/
def Ext (d : Shown G) (u : Dig) : Prop := d.t = s.t ∧ d.h.nonces = s.h.nonces ∧ d.h.rid = s.h.rid ∧ d.h.seeds = s.h.seeds ∧ d.h.keys = s.h.keys ∧
  d.h.salt = u ∧ ∃ y ∈ d.h.log.rounds[1]?, ∀ j, (y.2.priv j).received = handedOf s j
def Ev (k : ℕ) (e : Party G → ℕ → Pair) (u : Dig) (y : Held G) : Prop := ∃ d ∈ y.shown.find? (·.h.no = k), ¬ Ext s d u ∨
  s.t.Batch ∧ ∃ x ∈ d.h.log.rounds[2]?, (¬ ∀ c ∈ x.2.broadcast.audited, c < s.t.candidates) ∨ RowEvent s.t x.2.broadcast e

/-- The mean of Φ at the end, where each call gets its worst answer. -/
def top (Φ : α → ℝ≥0∞) : Prog Q R α → ℝ≥0∞
  | .ret a => Φ a
  | .draw p κ => avg p fun b => top Φ (κ b)
  | .ask _ κ => ⨆ r, top Φ (κ r)
/-- The same, where the salt with number k and its streams are uniform, and Ψ counts from then on. -/
def pre (k : ℕ) (Ψ : Shot G → Dig → Fn G → α → ℝ≥0∞) (Φ : α → ℝ≥0∞) : Prog (Q ⊕ Shot G) (Two R fun _ => Dig) α → ℝ≥0∞
  | .ret a => Φ a
  | .draw p κ => avg p fun b => pre k Ψ Φ (κ b)
  | .ask (.inl _) κ => ⨆ r, pre k Ψ Φ (κ r)
  | .ask (.inr x) κ => if x.h.no = k then avg (unif Dig) fun u => avg (unif (Fn G)) fun F => top (Ψ x u F) (κ u) else ⨆ r, pre k Ψ Φ (κ r)

/-- The coordinator draws the rows after the salt, whatever it hears. -/
def Walks : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) dec (B : Cheaters D) n k (e : Shot G → Fn G → Party G → ℕ → Pair) (ε : ℝ≥0∞),
  (∀ s, s.t.Batch → avg (unif (Fn G)) (fun F => avg (rowDraw s.t) fun r => ind (RowEvent s.t r (e s F))) ≤ ε) → ∀ z,
  pre k (fun s u F y => ind (Ev s k (e s F) u y.2)) (fun y => ind (∃ d ∈ y.2.shown, d.h.no = k)) (B.opened dec n z) ≤ ε
/-- New dithers on fixed masks. -/
def Spread : Prop := ∀ (G : Setup) (o : Table G) (s : Shot G), G.Ok → s.t.Batch →
  avg (unif (Fn G)) (fun F => avg (rowDraw s.t) fun r => ind (RowEvent s.t r (restOf o s F))) ≤ .ofReal rowChance
/-- The verdict at a table that holds F at the salt u. -/
def Judges : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (o' : Table G) k y c, G.Ok →
  fixed o' ((fun b => decide b) <$> row (D := D) k y c) true ≤ ind (∃ d ∈ y.2.shown, d.h.no = k) ∧ ∀ (o : Table G) s u (F : Fn G),
    (∀ x, ¬ x matches .dither .. → o' (.inr x) = o (.inr x)) → (∀ w rid i j, o' (.inr (.dither w rid u i j)) = conv w rid u i j (F (w, rid, i, j))) →
    fixed o' ((fun b => decide b) <$> row (D := D) k y c) true ≤ ind (Ev s k (restOf o s F) u y.2)
end MoulinMajority.Sealed.Identify.Row
