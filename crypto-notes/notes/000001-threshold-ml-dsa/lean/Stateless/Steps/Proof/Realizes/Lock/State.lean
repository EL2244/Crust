import Stateless.Steps.Proof.Realizes.Closed
import Nunatak.Engine.Proof.Tools.Replay
/-! # Two runs in step: states and judgements

The real game and the simulator's game run under the ideal answers. `Twins` says what their states share. `Moves` says what a part of
a request may change, `Rep` that a part, run again at any later time, gives the same value and changes nothing, and `Both`, `Sync` and
`SyncO` relate two programs from two states, until the second run is marked bad. -/
noncomputable section
namespace Stateless.Steps.Ops
open Classical Finset Function Common
open Nunatak.Engine (B32 B64)
open Nunatak.Engine.Tools (Extends)
open Stateless.Sessions (Index Item Poly Tag Pieces Book)

variable {P : Setup}
/-- The parts of a state. -/
abbrev St.log (σ : St P) : Log P := σ.1.1
abbrev St.kept (σ : St P) : Kept P := σ.1.2
abbrev St.T (σ : St P) : Table P := σ.2.T
/-- A partial map keeps its values. -/
def Keeps {K V : Type} (f f' : K → Option V) : Prop := ∀ k v, f k = some v → f' k = some v
/-- A later state: each table and each record keeps its values. -/
structure Later (σ σ' : St P) : Prop where
  T : Extends σ.T σ'.T
  S : Keeps σ.2.S σ'.2.S
  C : Extends σ.2.C σ'.2.C
  issued : σ.log.issued ⊆ σ'.log.issued
  etas : Keeps σ.log.etas σ'.log.etas
  names : Keeps σ.log.names σ'.log.names
  chan : Keeps σ.kept.chan σ'.kept.chan
  prov : Keeps σ.kept.prov σ'.kept.prov
  prf : Keeps σ.kept.prf σ'.kept.prf
/-- `VP` is a prover's view of the party in place `y` under the view `V`. -/
def ViewOf (T : Table P) (y : Place) (V VP : B64) : Prop := (∃ a, T (.pub (.prover y V a)) = some VP) ∨ T (.vp y V) = some VP
/-- A reply that runs for the first time: its party, place and view. -/
abbrev Key := Party × Place × B64
/-- What a part of a request may change: the main table grows with no old value, the streams stay, the new MACs lie in `N`, and new
records are those of the reply `κ`. -/
structure Moves (κ : Option Key) (N : Set (Mac P)) (σ σ' : St P) : Prop where
  later : Later σ σ'
  grow : Grow σ.T σ'.T
  S : σ'.2.S = σ.2.S
  issued : σ'.log.issued ⊆ σ.log.issued ∪ N
  etas : ∀ V, σ'.log.etas V = σ.log.etas V ∨ ∃ i, κ = some (i, 0, V)
  chan : ∀ i l V, σ'.kept.chan (i, l, V) = σ.kept.chan (i, l, V) ∨ ∃ y, κ = some (i, y, V)
  prov : ∀ y V, (σ'.kept.prov (y, V) = σ.kept.prov (y, V) ∧ σ'.log.names (.inl (y, V)) = σ.log.names (.inl (y, V))) ∨
    ∃ i, κ = some (i, y, V)
  prf : ∀ VP, (σ'.kept.prf VP = σ.kept.prf VP ∧ σ'.log.names (.inr VP) = σ.log.names (.inr VP)) ∨
    ∃ i y V, κ = some (i, y, V) ∧ ViewOf σ'.T y V VP
/-- A part that makes no record and gives no MAC. -/
abbrev Calm : St P → St P → Prop := Moves none ∅

namespace Fix
variable (X : Fix P)
/-- The ideal answers, on the statements that the table fixes. -/
abbrev answers := ideal X.J X.held X.stated
/-- A state that is not bad, with what follows from it. -/
structure Live (σ : St P) : Prop where
  good : ¬ σ.2.bad
  inj : Inj σ.T
  closed : Closed σ.T
  safe : Safe X.stated σ.T
/-- What the two states share: the log, the main table and the cells. Neither clashed, and two proofs kept for one view have one pair
and one list of coins. -/
structure Twins (a b : St P) : Prop where
  log : a.log = b.log
  T : a.T = b.T
  C : a.2.C = b.2.C
  liveA : X.Live a
  liveB : X.Live b
  calmA : ¬ a.kept.clash
  calmB : ¬ b.kept.clash
  pairs : ∀ VP ρ ρ', a.kept.prf VP = some ρ → b.kept.prf VP = some ρ' → ρ.pair = ρ'.pair ∧ ρ.c = ρ'.c
/-- The program gives `v` and changes nothing, from each later live state. -/
def Rep {Memo τ α : Type} (e : (x : Ext P Memo) → τ → PMF (Ext.Reply P x × τ)) (σ : St P) (p : Code P Memo α) (v : α) : Prop :=
  ∀ σ', Later σ σ' → X.Live σ' → ∀ t, lawWith (world X.answers e) p (σ', t) = .pure (v, (σ', t))
/-- Two programs from two states end related by `Q`, or the second run is marked bad. -/
def Both {α β : Type} (a : St P) (b : St P × Book) (p : Code P Unit α) (p' : Code P Shown β)
    (Q : α → β → St P → St P × Book → Prop) : Prop :=
  Coupled (fun r r' => r'.2.1.2.bad ∨ Q r.1 r'.1 r.2.1 r'.2) 1 0
    (lawWith (world X.answers X.realHost) p (a, ())) (lawWith (world X.answers X.simHost) p' b)
/-- Both states moved by `M`, the book stayed, and they are twins. -/
structure Went (M : St P → St P → Prop) (a : St P) (b : St P × Book) (a' : St P) (b' : St P × Book) : Prop where
  one : M a a'
  two : M b.1 b'.1
  book : b'.2 = b.2
  twins : X.Twins a' b'.1
/-- Two programs in step: they move by `M`, can be run again, and their values meet `Q`. -/
def Sync {α β : Type} (M : St P → St P → Prop) (a : St P) (b : St P × Book) (p : Code P Unit α) (p' : Code P Shown β)
    (Q : α → β → St P → St P → Prop) : Prop :=
  X.Both a b p p' fun v v' a' b' => X.Went M a b a' b' ∧ X.Rep X.realHost a' p v ∧ X.Rep X.simHost b'.1 p' v' ∧ Q v v' a' b'.1
/-- The same for programs that may refuse: both refuse after a calm part, or both give values. -/
def SyncO {α β : Type} (M : St P → St P → Prop) (a : St P) (b : St P × Book) (p : OptionT (Code P Unit) α)
    (p' : OptionT (Code P Shown) β) (Q : α → β → St P → St P → Prop) : Prop :=
  X.Both a b p.run p'.run fun o o' a' b' => (o = none ∧ o' = none ∧ X.Went Calm a b a' b') ∨ ∃ v v', o = some v ∧ o' = some v' ∧
    X.Went M a b a' b' ∧ X.Rep X.realHost a' p.run (some v) ∧ X.Rep X.simHost b'.1 p'.run (some v') ∧ Q v v' a' b'.1
end Fix
end Stateless.Steps.Ops
