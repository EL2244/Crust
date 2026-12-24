import Quantum.Proof.WalkDefs
import Quantum.Proof.Bridge
import Common.Prog
import Common.Oracle
/-! # From a tree of the model to a finite run: definitions

A call carries a bit, which is true where a relay answers a message. Such calls are recorded in the run, and the other
classical calls are not. The value at the point x is m x v for a uniform v, so one uniform function serves all laws. -/
noncomputable section
open Classical Finset
namespace Common.Walk
open Quantum Compressed
open scoped ENNReal
variable {X V A α : Type} {Y : X → Type} {S : Regs}

/-- Calls with a bit, and their answers. -/
abbrev Bit (X : Type) := Probe X × Bool
abbrev Bit.Reply (Y : X → Type) (c : Bit X) : Type := Y c.1.point
/-- The values drawn so far, and the entries of look. -/
abbrev Seen (Y : X → Type) := ((x : X) → Option (Y x)) × Set ((x : X) × Y x)
/-- The oracle with the laws μ, as a host that keeps the entries of look. -/
def seen (μ : (x : X) → PMF (Y x)) (c : Bit X) (s : Seen Y) : PMF (Bit.Reply Y c × Seen Y) :=
  ((s.1 c.1.point).elim (μ c.1.point) PMF.pure).map fun y => (y, Function.update s.1 c.1.point (some y),
    if c.1 matches .look _ then insert ⟨c.1.point, y⟩ s.2 else s.2)
/-- The chance that the entries of look have the property E at the end. -/
def looked (μ : (x : X) → PMF (Y x)) (E : Set ((x : X) × Y x) → Prop) (p : Prog (Bit X) (Bit.Reply Y) α) : ℝ≥0∞ :=
  Quantum.mean (seen μ) p (fun _ => none, ∅) fun a => if E a.2.2 then 1 else 0
variable (F : Finset X) (m : (x : X) → V → Y x)
/-- The entries of a database on F, as values of the game. -/
def shown (D : DB F V) : Set ((x : X) × Y x) := {a | ∃ (c : F) (v : V), D c = some v ∧ a = ⟨c.1, m c.1 v⟩}
/-- A routine on the cells of F. -/
def down [Zero A] : Prog (Bit X) (Bit.Reply Y) A → Prog F (fun _ => V) A
  | .ret a => .ret a
  | .draw .. => .ret 0
  | .ask c k => if h : c.1.point ∈ F then .ask ⟨_, h⟩ fun v => down (k (m _ v)) else .ret 0
variable [Fintype V] [Nonempty V]
/-- The run of a tree whose routines have depth at most J. -/
def toRun (J : ℕ) : Tree S (Bit X) (Bit.Reply Y) α → Run S.Basis F V
  | .ret _ => .stop
  | .draw p k => if h : p.support.Finite then
      .step 0 0 h.toFinset.card (fun o Ψ => ((√(p (h.toFinset.equivFin.symm o)).toReal : ℝ) : ℂ) • Ψ)
        fun o => toRun J (k (h.toFinset.equivFin.symm o)) else .stop
  | .ask c k => if h : c.1.point ∈ F then
      if c.2 then .call ⟨_, h⟩ fun v => toRun J (k (m _ v))
      else .step 1 1 (Fintype.card V) (fun o => cut ⟨_, h⟩ ((Fintype.equivFin V).symm o))
        fun o => toRun J (k (m _ ((Fintype.equivFin V).symm o))) else .stop
  | .act n op k => .step 0 0 (n + 1) (fun o => app (op o)) fun o => toRun J (k o)
  | .layer l f k => .step (2 * J - 1) l.card 1
      (fun _ Ψ z h => Quantum.shift l (fun x => value h (down F m (f x))) (fun z' => Ψ z' h) z) fun _ => toRun J k
/-- The counts of a tree on calls with a bit. Routines and classical calls with the bit false make calls that a marks.
There are at most h such classical calls, at most n with the bit true, and at most n' of these at points that pt marks. -/
structure Counts (t : Tree S (Bit X) (Bit.Reply Y) α) (a : Bit X → Bool) (pt : X → Bool) (J q d h n n' : ℕ) : Prop where
  caps : t.Caps (fun _ => false) (Law.Plain a · J) q d 0
  asks : ∀ c, a c → c.1 matches .ask _
  only : Law.Calls (fun c => !c.2 && !a c) t.skel 0
  peeks : Law.Calls (fun c => !c.2) t.skel h
  own : Law.Calls (fun c => c.2) t.skel n
  part : Law.Calls (fun c => c.2 && pt c.1.point) t.skel n'
/-- Each finite run with these counts has chance at most e, on each finite set of points and for some uniform values. -/
def Runs (μ : (x : X) → PMF (Y x)) (E : Set ((x : X) × Y x) → Prop) (op : X → Prop) (pt : X → Bool) (c d n n' : ℕ) (e : ℝ) : Prop :=
  ∀ F : Finset X, ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (m : (x : X) → V → Y x), (∀ x ∈ F, (unif V).map (m x) = μ x) ∧
    ∀ (B : Type) [Fintype B] (r : Run B F V) (ψ : B → ℂ), ∑ b, ‖ψ b‖ ^ 2 ≤ 1 → r.Sound (fun c => op c.1) →
      r.Fit (fun c => pt c.1) (start ψ) c d n n' → r.chance ψ (fun D => E (shown F m D)) ≤ e
end Common.Walk
