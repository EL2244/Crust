import Graupel.Adaptive.Keygen.Proof.Plan
/-! # The layer that plays all parties but h: the relation between the two games, and the steps

The relation reads a state of Game, the state of the layer and a state of the game with one party. It does not read the
engine, so it serves each engine that hands out rows once. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Plays
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Held Names Draw Point View honest lead)
open Graupel.Release (Entry)
variable (T N : ℕ) (h : Party) (loads : Table → Prop) (D : Tape) {E : Evaluator} (F : Primitives E) (c : Count)

abbrev Real := (Party → D.Ω) × Run × Config (scheme F T N) × List Entry
abbrev Lone := (Party × Party → Key) × Solo × Config (scheme F T N) × List Entry
/-- The state s as the layer keeps it, with y for the points of h, K for the keys and a for the vow of h. -/
def masked (s : Run) (y : Party → Point) (K : Party × Party → Key) (a : Moulin.F) : Run :=
  { s with
    draws := update s.draws h ⟨0, 0, 0, 0, 0, 0, 0⟩, given := update s.given h y, keys := K, held := update s.held h 0
    vow := update s.vow h a }
/-- The order of a run of Game in which h has not fallen. -/
structure Order (s : Run) : Prop where
  range : ∀ j ι v, s.sent j ι = some v → 23 ≤ ι ∧ ι ≤ 31 ∧ (s.round j = 0 ∨ ι ≤ s.round j)
  listed : ∀ i, s.round i = 29 → (s.sent h 28).isSome
  closed : ∀ v, s.sent h 31 = some v → h ∈ s.own h ∧ ∀ j ∈ s.own h, (s.sent j 30).isSome
  stored : ∀ j, s.round j = 32 → j.val < N ∧ s.handle.isSome
/-- What the layer holds in place of the points and the vow of h. -/
structure Cover (s : Run) (y : Party → Point) (a : Moulin.F) : Prop where
  share : ∀ i, (y i).1 = 0
  early : s.sent h 28 = none → y = 0
  lists : ∀ i, s.round i = 29 → (s.view i).list (y i) = (s.view i).list (s.given h i)
  vow : (s.sent h 31).isSome → a = s.vow h
  vowed : s.round h = 30 → s.vow h = (s.view h).check (s.held h) + a
/-- The state of h in the two games. -/
structure Sync (s : Run) (z : Solo) : Prop where
  draw : z.draw = s.draws h
  held : z.held = s.held h
  given : z.given = s.given h
  lift : z.lift = 0
  changed : z.changed = s.handle.isSome
  sent : ∀ ι, ι ≠ 31 → z.sent ι = s.sent h ι
  round : s.round h ≠ 0 → s.round h ≠ 32 → z.round = s.round h
  last : ∀ v, s.sent h 31 = some v → z.round = 31 ∧ ∃ x, z.sent 31 = some { v with commits := x } ∧ s.vow h = v.check (s.held h) + x h ∧
    ∀ j, j ≠ h → x j = if j ∈ s.own h then s.vow j else v.commits j
/-- The states of signing in the two games. -/
structure Games (s : Run) (g : Config (scheme F T N)) (K : Party × Party → Key) (g' : Config (scheme F T N)) : Prop where
  log : g'.log = g.log
  idle : ∀ j, s.round j ≠ 32 → g.state j = blank T N j
  before : s.handle = none → s.keys = K ∧ g'.state = blank T N
  after : s.handle.isSome → ∃ v, g.log.pub = v.table ∧ ∀ j ∈ honest N (fallen T N F g), s.sent j 31 = some v ∧
    (g'.state j : State E × List (State E)).1.secrets = s.secrets T N j v ∧
    g'.state j = if s.round j = 32 then g.state j else holding (s.secrets T N j v)
/-- **The relation.** -/
structure Tied (a : Real T N D F) (k : Desk D) (b : Lone T N F) : Prop where
  safe : h ∉ fallen T N F a.2.2.1
  fallen : k.fallen = fallen T N F a.2.2.1
  coins : ∀ j, j ≠ h → k.coins j = a.1 j
  record : b.2.2.2 = a.2.2.2
  order : Order N h a.2.1
  cover : ∃ y K x, k.run = masked h a.2.1 y K x ∧ Cover h a.2.1 y x
  sync : Sync h a.2.1 b.2.1
  games : Games T N F a.2.1 a.2.2.1 b.1 b.2.2.1
/-- The game with one party as a host of the layer's calls. -/
def alone : (x : Solo.Call T N F ⊕ Names) → Lone T N F → Code (Tamper.Named (Solo.Call.Ans T N F) Names x × Lone T N F)
  | .inl x, u => (solo T N h F c).answer x u
  | .inr _, u => pure ((), u)
def Fit (T N : ℕ) (h : Party) : Prop := T ≤ N ∧ N ≤ 128 ∧ h.val < T
/-- The results of one call: h has fallen, or the answers and tables are equal and the states are tied. -/
def Alike {α : Type} (r : (α × Real T N D F) × Answers) (r' : ((α × Desk D) × Lone T N F) × Answers) : Prop :=
  h ∈ fallen T N F r.1.2.2.2.1 ∨ r.1.1 = r'.1.1.1 ∧ r.2 = r'.2 ∧ Tied T N h D F r.1.2 r'.1.1.2 r'.1.2
/-- The call x keeps the relation until h falls. -/
def Keeps (x : Call T N F) : Prop := ∀ a k b t, Tied T N h D F a k b → Coupled (Alike T N h D F) 1 0
  (lawWith (ro dist) ((host T N loads D F c).answer x a) t)
  (lawWith (ro dist) ((playing T N h F loads D x k).serve (alone T N h F c) b) t)
/-- A reply to a party other than h, and a reply to h. -/
def Others : Prop := ∀ T N h loads D (E : Evaluator) (F : Primitives E) c i r O u, Fit T N h → i ≠ h → Keeps T N h loads D F c (.reply i r O u)
def Own : Prop := ∀ T N h loads D (E : Evaluator) (F : Primitives E) c r O u, Fit T N h → Keeps T N h loads D F c (.reply h r O u)
end Graupel.Adaptive.Keygen.Plays
