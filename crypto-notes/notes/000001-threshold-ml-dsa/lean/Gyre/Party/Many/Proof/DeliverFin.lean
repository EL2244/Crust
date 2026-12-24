import Gyre.Party.Many.Proof.Mirror
import Gyre.Party.Bridge.Proof.DeliverFin
/-! # The relation inside a delivery, read as if the delivery ended here -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest)
open Gyre.Records.Typed (In)
open Gyre.Party.Drawn (Wallet)
export Gyre.Party.Bridge (Halts)
/-- What a step of a member keeps, its gift included. -/
structure Onward (x x' : Member) : Prop extends Bridge.Onward x x' where
  gave : ∀ e ∈ gifted x, e ∈ gifted x'
variable [Width] {p : Setup} {κ : Fixed} {K : ℕ} (gt : (x : In p (primitives p κ K)) → x.Out) (gp : Table) (z : Ring p (primitives p κ K))
  (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (sign : Seed → Seed32) (v : Locks p K)

/-- The new share that the caller keeps. -/
def keptL (X : Drawn.State p) (q : LProc p) (x : Member) : Option (Share × Bytes) :=
  (x.takeShare ((X.held q.slot).map (·.held))).1.filter fun h => ¬ X.had (·.sharing) q.party h.1.sharing.name
variable (κ) in
/-- The game with drawn secrets once process `n` has the member `x` and the caller has taken its share. -/
def finL (X : Drawn.State p) (n : ℕ) (q : LProc p) (x : Member) (wl : Wallet p) : Drawn.State p :=
  { X with
    procs := X.procs.set n { q with member := ({ x with stored := none }, wl) }
    disk := X.disk ++ x.stored.toList.map fun h => ⟨q.party, q.slot, h.1, q.record, h.1.sharing.name, Fit κ v.ids q.record⟩
    gone := if (keptL X q x).isSome then X.gone else x.stored.toList.map (fun _ => X.disk.length) ++ X.gone }
/-- The desk once the translator has ended a delivery to the shade `y`. -/
def finD (d : Desk p) (job : Job) (y : Shade p) : Desk p :=
  { d with
    shades := d.shades.set y.n { y with stored := none, job }
    disk := d.disk ++ y.stored.toList.map fun a => ⟨y.party, y.slot, ⟨a.2.1, a.2.2.1, a.1⟩, y.task.who, [], True⟩
    gone := y.stored.elim d.gone fun a => if (d.state.held y.slot).isNone ∧ ¬ d.state.had id y.party a.1 then d.gone else d.disk.length :: d.gone }
variable (c : Committee) (a : ℕ)
/-- `Here` without the notes of signatures. -/
structure There (n : ℕ) (x : Member) (wl : Wallet p) (w : World p κ K) (y : Shade p) (t : TProc p κ K) : Prop where
  ground : Ground gt gp z v w.s.seeds
  slot : Sits z w.s.seeds a t
  shade : w.d.shades[n]? = some y
  proc : w.s.procs[n]? = some t
  base : Base gt gp z.public c a x t
  phased : Phased gt H E (ora κ gt gp v c a wl sign) x wl t
  shaded : Shaded gt gp (w.Fits sign) n x wl y t
/-- `Effect` up to the counts of messages and calls. -/
def Effects (n : ℕ) (x x' : Member) (t : TProc p κ K) (w w' : World p κ K) : Prop :=
  Effect gt gp Ends n { x with seen := x'.seen, calls := x'.calls } x' t w w'
/-- What stays of the game with drawn secrets in a delivery. -/
def Beside (X : Drawn.State p) (w : World p κ K) : Prop := w.d.disk = X.disk.map Entry.shade ∧ w.d.gone = X.gone
/-- One step inside a delivery keeps the relation, read as if the delivery ended there, unless a twin appears. The wallet
changes only for a member that has not dealt. -/
def Steps : Prop := ∀ (p : Setup) κ K (gt : (x : In p (primitives p κ K)) → x.Out) gp (z : Ring p (primitives p κ K)) H E Ends sign v (X : Drawn.State p) n q job x x' wl wl'
  (w w' : World p κ K) y t y' t', X.procs[n]? = some q → job = q.job → Beside X w → Halts x →
  Mirror H E Ends gt gp v z.toSeeds (finL κ v X n q x wl) (finD w.d job y) w.s w.b →
  There gt gp z H E sign v q.record q.slot n x wl w y t → Effects gt gp Ends n x x' t w w' →
  There gt gp z H E sign v q.record q.slot n x' wl' w' y' t' → Onward x x' → (wl' = wl ∨ ∃ s, x.phase = .hello s) →
  w'.d.twin = false → ¬ Twin κ w'.s → Mirror H E Ends gt gp v z.toSeeds (finL κ v X n q x' wl') (finD w'.d job y') w'.s w'.b
end Gyre.Party.Many
