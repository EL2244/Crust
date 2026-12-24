import Glaze.Game.Quantum.At228.Proof.Argument.Lab
/-! # What holds while no draw is unlucky

Notions for the deterministic part: runs with no unlucky draw, the shape of the tables, how they grow, and paths in trees. -/
noncomputable section
namespace Glaze.Game.At228.Argument
open Common hiding Vec
open Common.Threshold Polynomial Function Classical
open Finset hiding image
variable {Γ : Setting} {α β : Type}

/-! ## Runs -/
/-- The program can go from `s` to `s'` with the result `a` and no unlucky draw. -/
def Goes (s : Lab Γ) (p : Work Γ α) (a : α) (s' : Lab Γ) : Prop := (a, s') ∈ (lawWith lab p s).support ∧ ¬ s'.bad
/-- The program can return `a` with all its calls answered from the table `F`. -/
def Runs (F : Table₃ Γ) : Code₃ Γ α → α → Prop
  | .ret a, b => b = a
  | .draw p k, b => ∃ x ∈ p.support, Runs F (k x) b
  | .ask z k, b => ∃ v, F z = some v ∧ Runs F (k v) b
/-- The program can make the call `y` with all calls before it answered from the table `F`. -/
def Asks (F : Table₃ Γ) (y : Ora₃ Γ) : Code₃ Γ α → Prop
  | .ret _ => False
  | .draw p k => ∃ x ∈ p.support, Asks F y (k x)
  | .ask z k => z = y ∨ ∃ v, F z = some v ∧ Asks F y (k v)

/-! ## The tables -/
variable (C : Finset (Party Γ.ρ))
/-- The points that are never written over: all but the salted leaves and the entries of honest parties. -/
def Drawn : Ora₃ Γ → Prop | .leaf b .. | .entries b .. => b.2.1 ∈ C | _ => True
/-- The points that the simulator may write in the state `s`. -/
def Written (s : Lab Γ) : Ora₃ Γ → Prop
  | .leaf b p .. => b.2.1 ∉ C ∧ ∃ x ∈ s.done b, p ∈ x.2
  | .entries b .. => b.2.1 ∉ C
  | _ => False
/-- The challenges under the name of a cheater. -/
def Foul : Ora₃ Γ → Prop | .degree b _ => b.2.1 ∈ C | .mix t | .points t _ | .finish t .. => t.1.2.1 ∈ C | _ => False
/-- A string that has shown and has no preimage. -/
def Bare (s : Lab Γ) (u : Dig) : Prop := u ∈ s.known ∧ ∀ z v, Drawn C z → s.book.table z = some v → key z v ≠ u
/-- The digest of an honest leaf has a preimage only once its position has opened. -/
def Shut (s : Lab Γ) (b : Name Γ) (p : Fin 8192) (u : Dig) : Prop :=
  u ∈ s.known ∧ ∀ x salt, s.book.table (.leaf b p x salt) = some u → ∃ y ∈ s.done b, p ∈ y.2
/-- The challenges before `z` in its transcript are drawn. -/
def Ready (s : Lab Γ) : Ora₃ Γ → Prop
  | .block b root _ => s.chal (.degree b root) ≠ none
  | .mix t => s.chal (tested t) ≠ none
  | .points t _ => s.chal (tested t) ≠ none ∧ s.chal (.mix t) ≠ none
  | .finish t q .. => s.chal (tested t) ≠ none ∧ s.chal (.mix t) ≠ none ∧ s.chal (.points t q) ≠ none
  | _ => True
structure Tidy (s : Lab Γ) : Prop where
  top : ¬ s.book.overTop
  closed : ∀ z v, s.book.table z = some v → key z v ∈ s.known ∧ holds z ⊆ s.known
  once : ∀ z v z' v', Drawn C z → Drawn C z' → s.book.table z = some v → s.book.table z' = some v' → key z v = key z' v' → z = z'
  zero : Bare C s 0
  roots : ∀ b root, s.chal (.degree b root) ≠ none → root ∈ s.known
  tested : ∀ b root t, s.book.table (.block b root t) ≠ none → s.chal (.degree b root) ≠ none
  law : ∀ z w, s.chal z = some w → w ∈ z.law.support
  lucky : ∀ z w, s.chal z = some w → Foul C z → Ready s z ∧ ¬ s.Unlucky z w
  own : ∀ b, ∀ x ∈ s.done b, #x.2 ≤ 32 ∧ ∀ t q v n, ∀ w ∈ s.chal (.finish t q v n), t.1 = b → w.1 = 0 → w.2 = x.2 → t.2.1 = x.1
/-- How the state grows: a new value is a new string, or the simulator wrote it. -/
structure Extends (s s' : Lab Γ) : Prop where
  known : s.known ⊆ s'.known
  chal : ∀ z w, s.chal z = some w → s'.chal z = some w
  done : ∀ b x, s.done b = some x → s'.done b = some x
  kept : ∀ z v, Drawn C z → s.book.table z = some v → s'.book.table z = some v
  new : ∀ z v, s'.book.table z = some v → s.book.table z = some v ∨ key z v ∉ s.known ∨ Written C s' z
/-- The discipline of the simulator. -/
def Fit (s : Lab Γ) : Low Γ → Prop
  | .write z _ => Written C s z
  | .top l r => s.book.table (.tree l r) = none
  | .toil t .. => t.1.2.1 ∉ C ∧ s.done t.1 = none
  | _ => True

/-! ## Paths -/
/-- From `x` at place `p`, `d` steps up lead to `y`, where `E l r z` says that `z` is the parent of `l` and `r`. -/
def Leads {δ : Type} (E : δ → δ → δ → Prop) : ℕ → ℕ → δ → δ → Prop
  | 0, p, x, y => p = 0 ∧ x = y
  | d + 1, p, x, y => ∃ l r, E l r y ∧ if p < 2 ^ d then Leads E d p x l else Leads E d (p - 2 ^ d) x r
def Nodes (T : Table₃ Γ) (l r x : Dig) : Prop := T (.node l r) = some x
def Trees (T : Table₃ Γ) (l r x : Dig) : Prop := T (.tree l r) = some x
/-- A block of an honest pool stands in the table. -/
def Planted (s : Lab Γ) (b : Name Γ) (y : (Fin 8192 → Dig) × Front) : Prop :=
  s.book.table (.block b y.2.tree.top y.2.test) = some y.2.digest ∧
    ∀ p : Fin 8192, Leads (Nodes s.book.table) 13 p (y.1 p) y.2.tree.top ∧ Shut s b p (y.1 p)
/-- An honest pool stands in the table. -/
def Stands (s : Lab Γ) (id : B32) (i : Party Γ.ρ) (m : Faked) : Prop := ∀ b < m.B, ∃ y ∈ m.block b, Planted s (id, i, b) y ∧
  Leads (Trees s.book.table) (depth Γ m.B) b (widen y.2.digest) m.tree.top
/-- The values behind a root, by the tables of `s`. -/
def pulled (s : Lab Γ) (r : Root Γ) (B n : ℕ) : Option Leaf := do
  let b : Name Γ := (r.1, r.2.1, n / Γ.ρ.K)
  let y ← if n / Γ.ρ.K < B then s.book.table.behind r B (n / Γ.ρ.K) else none
  let col ← (s.chal (.degree b y.1)).bind (s.book.table.columns b y)
  let d ← s.book.table.poolLeaf r.2.2 B (B + n)
  let x ← anyOf fun x : Opened × B32 => (s.book.table (.entries b (n % Γ.ρ.K) x.1 x.2)).map widen = some d
  pure (leafOf fun c => held col c + offset x.1 0 c)

/-! ## The claims -/
/-- **One call** keeps the shape. -/
def Steps : Prop := ∀ (Γ : Setting) C (s s' : Lab Γ) x a, Tidy C s → Fit C s x → Goes s (low x) a s' → Tidy C s' ∧ Extends C s s'
/-- **A program that only reads** keeps the shape, gets the answers of the last tables, and adds values only where it asks. -/
def Reads : Prop := ∀ (Γ : Setting) C (α : Type) (p : Code₃ Γ α) (s s' : Lab Γ) a, Tidy C s → Goes s (reads p) a s' →
  Tidy C s' ∧ Extends C s s' ∧ s'.done = s.done ∧ Runs s'.full p a ∧
    (∀ z v, s.book.table z = some v → s'.book.table z = some v) ∧
    ∀ z, s'.book.table z ≠ none → s.book.table z ≠ none ∨ ¬ IsChallenge z ∧ Asks s'.full z p
/-- **The values behind the root of a cheater stay.** -/
def Stays : Prop := ∀ (Γ : Setting) C (s s' : Lab Γ) r B, Tidy C s → Extends C s s' → r.2.1 ∈ C → narrow r.2.2 ∈ s.known →
  pulled s' r B = pulled s r B
/-- **Extraction** draws nothing new and gives these values. -/
def Looks : Prop := ∀ (Γ : Setting) C (s s' : Lab Γ) r B e, Tidy C s → Goes s (low (.look r B)) e s' →
  s' = { s with known := insert (narrow r.2.2) s.known } ∧ e = pulled s r B
/-- **Soundness.** An opening that checks against the root of a cheater has values behind it that meet the relation. -/
def Sound : Prop := ∀ (Γ : Setting) C (s : Lab Γ) (r : Root Γ) B (c : FullClaim Γ) (o : Opening) (ok : Prop), Γ.ρ ∈ rows → Tidy C s → r.2.1 ∈ C →
  Tame c.w.rounded → Runs s.full (o.check r B c.shown) ok → ok → ∃ x ∈ pulled s r B c.n, ∃ radius, x.Proves c radius
/-- **Own statement.** An opening that checks against an honest root has the statement of the honest proof. -/
def Owns : Prop := ∀ (Γ : Setting) C (s : Lab Γ) id i (m : Faked) (c : Shown) (o : Opening) (ok : Prop), Tidy C s → Stands s id i m →
  Runs s.full (o.check (id, i, m.tree.top) m.B c) ok → ok → ∃ P, s.done (id, i, c.1 / Γ.ρ.K) = some (c, P)
/-- **An honest pool** keeps the shape, stands in the table and has a new root. -/
def Pools : Prop := ∀ (Γ : Setting) C (s s' : Lab Γ) id i B (m : Faked), Γ.ρ ∈ rows → Tidy C s → i ∉ C → 0 < B → Goes s (lowPool id i B) m s' →
  Tidy C s' ∧ Extends C s s' ∧ s'.done = s.done ∧ m.B = B ∧ Stands s' id i m ∧ narrow m.tree.top ∉ s.known ∧ narrow m.tree.top ∈ s'.known
/-- **An honest opening** keeps the shape and notes its statement under its name alone. -/
def Opens : Prop := ∀ (Γ : Setting) C (s s' : Lab Γ) id i (m : Faked) (c : Shown) o, Tidy C s → i ∉ C → s.done (id, i, c.1 / Γ.ρ.K) = none →
  Goes s (lowProve m id i c) o s' → Tidy C s' ∧ Extends C s s' ∧
    ∀ b x, s'.done b = some x → s.done b = some x ∨ b = (id, i, c.1 / Γ.ρ.K) ∧ x.1 = c

end Glaze.Game.At228.Argument
