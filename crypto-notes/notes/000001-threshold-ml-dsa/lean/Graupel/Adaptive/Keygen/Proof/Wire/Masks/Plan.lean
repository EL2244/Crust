import Graupel.Adaptive.Keygen.Proof.Wire.Plan
import Graupel.Keygen.Links.Proof.Spare
/-! # The layer hides the secrets of h: the relation between the two games, and the steps -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Hide
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Point View honest)
open Graupel.Keygen.Links (Tools Seat Order Vow Peer)
open Graupel.Release (Entry)
open MoulinUnaided (shareBits)
variable {Λ : Tools} (T N : ℕ) (h : Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E) (c : Count) (e : Spare) (P : Stand)

abbrev Lone := Bool × Plays.Lone T N F
/-- The game with one party answers the calls of the layer, and the tables stay open. -/
def lifted : (x : (Solo.Call T N F ⊕ Names) ⊕ Note Λ) → Lone T N F →
    Over Λ Ask.Ans (Two (Tamper.Named (Solo.Call.Ans T N F) Names) (Note.Ans Λ) x × Lone T N F)
  | .inl x, b => onOver Λ ((solo T N h F c).ideal N (others N h) x b)
  | .inr n, b => (·, b) <$> note n
/-- The state of party j in the layer, with x for the sum of its points. -/
def veil (j : Party) (a : Seat Λ) (x : Point) : Seat Λ :=
  if j = h then { a with held := 0, draw := ⟨0, 0, 0, 0, 0, 0, 0⟩, points := x } else { a with points := x }
/-- The desk of the layer, with x for the sums of points, y for the recorded points of h and L for what stands for them. -/
def veiled (k : Desk Λ) (x y : Party → Point) (L : Party → Option Point) : Desk Λ :=
  { k with seats := fun j => veil h j (k.seats j) (x j), vault.given := y, lists := L }
/-- The order of a run. -/
structure Orderly (k : Desk Λ) : Prop where
  me : ∀ j, (k.seats j).me = j
  waits : k.named = false → (k.seats h).round = 21
  range : ∀ j ι y, k.said j ι = some y → 23 ≤ ι ∧ ((k.seats j).round = 0 ∨ ι ≤ (k.seats j).round)
  now : ∀ j, 23 ≤ (k.seats j).round → (k.seats j).round ≤ 31 → k.said j (k.seats j).round = some ((k.seats j).hist, (k.seats j).view)
  stored : ∀ j, (k.seats j).round = 32 → j.val < N ∧ k.handle.isSome
  listed : ∀ j ∈ honest N k.fallen, (k.seats j).round = 31 → (k.said h 30).isSome ∧ (k.seats j).vows h = (k.seats h).vow
  dealt : k.dealt ↔ (k.said h 24).isSome
  out : ∀ j, k.vault.store.2 j ⊆ k.fallen
  later : ∀ ι, 24 ≤ ι → (k.said h ι).isSome → k.dealt
/-- The sums of points in the two games. -/
structure Points (k : Desk Λ) (z : Solo) (x : Party → Point) (L : Party → Option Point) : Prop where
  early : ∀ j, (k.seats j).round ≠ 0 → (k.seats j).round ≤ 28 → L j = none
  late : ∀ j ι, 29 ≤ ι → (k.said j ι).isSome → (L j).isSome
  got : ∀ j y, L j = some y → y.1 = 0 ∧ (k.said h 28).isSome ∧ (j ∉ k.fallen → (k.seats j).points = x j + (z.given j - y)) ∧
    ((k.seats j).round = 29 → (k.seats j).view.list y = (k.seats j).view.list (z.given j))
  other : ∀ j, j ≠ h → L j = none → (k.seats j).points = x j
  own : L h = none → 24 ≤ (k.seats h).round → (k.seats h).points = z.given h
  before : k.dealt = false → z.given = P.streams
  after : k.dealt → ∀ j, Peer N h j → k.vault.given j = z.given j
/-- The state of h in the two games, and the cell of G that opens its commitment. -/
structure Sync (k : Desk Λ) (z : Solo) (n : Notes Λ) : Prop where
  draw : z.draw = P.draw
  held : z.held = (k.seats h).held
  lift : z.lift = 0
  fresh : k.named = false → z.sent = (fun _ => none) ∧ (k.seats h).view = .start
  changed : z.changed = k.handle.isSome
  masks : (k.seats h).round = 23 → (k.seats h).draw = Keygen.Links.masks P.masks
  errors : 24 ≤ (k.seats h).round → (k.seats h).draw = P.draw
  round : (k.seats h).round ≠ 0 → (k.seats h).round ≠ 32 → z.round = (k.seats h).round
  view : (k.seats h).round ≠ 0 → (k.seats h).round ≤ 30 → z.view = (k.seats h).view
  list : ∀ y, k.said h 28 = some y → z.sent 28 = some y.2
  last : ∀ y, k.said h 31 = some y → z.round = 31 ∧ z.sent 31 = some { y.2 with commits := update k.commits h k.vault.pad } ∧
    n (.inl (Λ.sid y.1.1, h, (k.seats h).opening)) =
      some ((k.seats h).vow.1, (k.seats h).vow.2 - shareBits (y.2.check (k.seats h).held + k.vault.pad))
/-- The key κ is the one that party j reads for its peer i. -/
def Keyed (k : Desk Λ) (n : Notes Λ) (j i : Party) (κ : Key) : Prop :=
  if i ∈ k.fallen then ∃ y, n (.inr (.inl (k.vault.cell j i (k.seats j).hist.1))) = some y ∧ κ = y.2.2
  else κ = P.keys (min j i, max j i)
/-- A party's states with no key for parties outside the committee. -/
def trimmed (u : State E × List (State E)) : State E × List (State E) := (trim N u.1, u.2.map (trim N))
/-- The states of signing in the two games. -/
structure Games (k : Desk Λ) (n : Notes Λ) (g g' : Config (scheme F T N)) : Prop where
  log : g'.log = g.log
  idle : ∀ j, (k.seats j).round ≠ 32 → g.state j = blank T N j
  before : k.handle = none → g'.state = blank T N
  after : ∀ d, k.handle = some d → ∃ v : View, g.log.pub = v.table ∧ ∀ j ∈ honest N k.fallen,
    let u : State E × List (State E) := g'.state j
    (∃ y, k.said j 31 = some (y, v)) ∧ Keygen.Links.Trim.Inside N j u.1 ∧
    u.1.secrets = ⟨j, T, N, v.table, d, coefficientElement fun a => v.opened (.ok a) + (k.seats j).points.1 a, u.1.secrets.keys⟩ ∧
    u.1.secrets.keys j = P.keys (j, j) ∧ (∀ i, Peer N j i → Keyed P k n j i (u.1.secrets.keys i)) ∧
    if (k.seats j).round = 32 then g.state j = trimmed N u else u = holding u.1.secrets
/-- **The relation.** -/
structure Tied (a : Mid Λ T N F) (k : Desk Λ) (b : Lone T N F) (n : Notes Λ) : Prop where
  safe : h ∉ a.1.fallen
  fallen : a.1.fallen = Keygen.fallen T N F a.2.1
  named : b.1 = a.1.named
  keys : b.2.1 = P.keys
  record : b.2.2.2.2 = a.2.2
  order : Orderly N h a.1
  cover : ∃ x y L, k = veiled h a.1 x y L ∧ Points N h P a.1 b.2.2.1 x L
  sync : Sync h P a.1 b.2.2.1 n
  games : Games T N F P a.1 n a.2.1 b.2.2.2.1
/-- The results of one call: the answers and the tables are equal, and the states are tied. -/
def Alike {α : Type} (r : (α × Mid Λ T N F) × Answers × Notes Λ) (r' : ((α × Desk Λ) × Lone T N F) × Answers × Notes Λ) : Prop :=
  r.1.1 = r'.1.1.1 ∧ r.2 = r'.2 ∧ Tied T N h F P r.1.2 r'.1.1.2 r'.1.2 r.2.2
/-- The call x keeps the relation, from states in which the desk meets Q. -/
def Keeps (Q : Bool → Desk Λ → Prop) (x : Call Λ T N F ⊕ Names) : Prop := ∀ whole a k b t, Tied T N h F P a k b t.2 → Q whole a.1 →
  Coupled (Alike T N h F P) 1 0 (lawWith tables (middle Λ T N h loads F whole e P x a) t)
    (lawWith tables ((serving Λ T N h loads F e whole x k).serve (lifted T N h F c) b) t)
def All (p : ∀ (Λ : Tools) (_ _ : ℕ) (_ : Party) (_ : Table → Prop) (E : Evaluator) (_ : Primitives E) (_ : Count) (_ : Spare) (_ : Stand), Prop) : Prop :=
  ∀ Λ T N h loads E F c e P, Plays.Fit T N h → P.keep → P.point = none → p Λ T N h loads E F c e P
/-- Orders below round 31, to a party other than h and to h, and orders in round 31. -/
def Others : Prop := All fun Λ T N h loads _ F c e P => ∀ i (o : Order Λ), i ≠ h →
  Keeps T N h loads F c e P (fun _ k => (k.seats i).round ≠ 31) (.inl (.order i o))
def Own : Prop := All fun Λ T N h loads _ F c e P => ∀ o : Order Λ, Keeps T N h loads F c e P (fun _ k => (k.seats h).round ≠ 31) (.inl (.order h o))
def Stores : Prop := All fun Λ T N h loads _ F c e P => ∀ i (o : Order Λ),
  Keeps T N h loads F c e P (fun _ k => (k.seats i).round = 31) (.inl (.order i o))
end Graupel.Adaptive.Keygen.Wire.Hide
