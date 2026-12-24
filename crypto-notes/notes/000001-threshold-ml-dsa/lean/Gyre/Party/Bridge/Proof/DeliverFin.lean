import Gyre.Party.Bridge.Proof.Mirror
/-! # The relation inside a delivery, read as if the delivery ended here -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest Primitives Seeds Service Book)
open Gyre.Keyed.Typed (In Record)
variable {p : Setup} {κ : Fixed} (gt : (x : In p (prims κ)) → x.Out) (gp : Table) (z : Seeds p.N (prims κ))
  (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (sign : Seed → Seed32)

/-- The game with drawn secrets once process `n` has the member `x` and the caller has taken its share. -/
def finL (X : Drawn.State p) (n i : ℕ) (job : Job) (x : Member) (wl : Drawn.Wallet p) : Drawn.State p :=
  let y := x.takeShare ((X.disk.find? (·.1 = i)).map (·.2))
  { X with procs := X.procs.set n ⟨i, job, y.2, wl⟩, disk := X.disk ++ y.1.toList.map (i, ·.1) }
/-- The desk once the translator has ended a delivery to the shade `y`. -/
def finD (d : Desk p) (job : Job) (y : Shade p) : Desk p :=
  { d with
    shades := d.shades.set y.n { y with stored := none, job }
    disk := d.disk ++ if (d.disk.find? (·.1 = y.me)).isSome then [] else y.stored.toList.map fun a => (y.me, a.1, a.2.1, a.2.2.1) }
/-- What a step of a member keeps. -/
structure Onward (x x' : Member) : Prop where
  batch : (∀ s, x.phase ≠ .hello s) → x'.batch = x.batch
  hello : ∀ s, x'.phase = .hello s → x'.log = x.log ∧ ∃ s, x.phase = .hello s
  shown : ∀ r, x.phase = .running r → r.vote = .disclosed → x'.phase = x.phase
  stored : x.stored.isSome → x'.stored = x.stored
variable (v : Drawn.Vault p) (c : Committee) (c₀ : Record p (prims κ))
/-- `Here` without the notes of signatures. -/
structure There (n : ℕ) (x : Member) (wl : Drawn.Wallet p) (w : World p κ) (y : Shade p) (t : TProc p κ) : Prop where
  ground : Ground gt gp z v c c₀ w.b
  record : w.d.record = some c ∧ w.s.record = some c₀
  shade : w.d.shades[n]? = some y
  proc : w.s.procs[n]? = some t
  base : Base gt gp c x t
  phased : Phased gt H E (Drawn.oracles κ (glued κ wd gt gp) c v x.me wl sign) x wl t
  shaded : Shaded gt gp (w.Fits sign) n x wl y t
/-- `Effect` up to the counts of messages and calls. -/
def Effects (n : ℕ) (x x' : Member) (t : TProc p κ) (w w' : World p κ) : Prop :=
  Effect gt gp Ends n { x with seen := x'.seen, calls := x'.calls } x' t w w'
/-- One step inside a delivery keeps the relation, read as if the delivery ended there, unless a twin appears. The wallet
changes only for a member that has not dealt. -/
def Steps : Prop := ∀ (p : Setup) κ (gt : (x : In p (prims κ)) → x.Out) gp z H E Ends sign c (X : Drawn.State p) n i job q x x' wl wl'
  (w w' : World p κ) y t y' t', p.Ok → X.record = some c → X.procs[n]? = some q → x.me = i →
  w.d.disk = X.disk.map (fun k => (k.1, k.2.sharing.name, k.2.sharing.rho, k.2.sharing.t)) →
  Mirror κ H E Ends gt gp z (finL X n i job x wl) (finD w.d job y) w.s w.b →
  There gt gp z H E sign X.vault c (recOf κ (seen κ gt gp) c) n x wl w y t → Effects gt gp Ends n x x' t w w' →
  There gt gp z H E sign X.vault c (recOf κ (seen κ gt gp) c) n x' wl' w' y' t' → Onward x x' → (wl' = wl ∨ ∃ s, x.phase = .hello s) →
  w'.d.twin = false → ¬ Twin κ w'.s → Mirror κ H E Ends gt gp z (finL X n i job x' wl') (finD w'.d job y') w'.s w'.b
end Gyre.Party.Bridge
