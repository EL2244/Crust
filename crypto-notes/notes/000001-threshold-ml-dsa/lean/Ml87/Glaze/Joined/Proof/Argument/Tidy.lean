import Ml87.Glaze.Joined.Proof.Argument.Lab
-- A copy of `Glaze.Joined.Proof.Argument.Tidy` at the constants of ML-DSA-87.
/-! # What holds while no draw is unlucky -/
noncomputable section
namespace Glaze.Game.Joined.Argument
open Common hiding Vec
open Common.Threshold Polynomial Function Classical
open Finset hiding image
open scoped ENNReal
open Glaze.Game.Argument (Tied Costs Leads Single anyOf_spec anyOf_none anyOf_some anyOf_eq bind_same walk_stays lawWith_each_still ind_exists_le mean_union ro_keeps mean_seed mean_some mean_given)
variable {Γ : Setting} {α β : Type} {κ : Kind}

/-! ## Runs -/
/-- The program can go from `s` to `s'` with the result `a` and no unlucky draw. -/
def Goes (s : Lab Γ) (p : Work Γ α) (a : α) (s' : Lab Γ) : Prop := (a, s') ∈ (lawWith lab p s).support ∧ ¬ s'.bad
/-- The program can return `a` with all its calls answered from the table `F`. -/
def Runs (F : Table₃ Γ) : Code₃ Γ α → α → Prop
  | .ret a, b => b = a
  | .draw p k, b => ∃ x ∈ p.support, Runs F (k x) b
  | .ask z k, b => ∃ v, F z = some v ∧ Runs F (k v) b

/-! ## The tables -/
variable (C : Finset (Party Γ.ρ))
/-- The digests that are never written over: all but the leaves and the entries of honest parties. -/
def Drawn : Ora₃ Γ → Prop | .leaf _ b .. | .entries b .. => b.2.1 ∈ C | z => IsDigest z
/-- The points that the simulator may write in the state `s`. -/
def Written (s : Lab Γ) : Ora₃ Γ → Prop
  | .leaf κ b p _ => b.2.1 ∉ C ∧ ∃ x ∈ s.done (κ, b), p ∈ x.2
  | .entries b .. => b.2.1 ∉ C
  | .matrix t => t.name.2.1 ∉ C
  | _ => False
/-- The challenges under the name of a cheater. -/
def Foul : Ora₃ Γ → Prop | .degree _ b _ => b.2.1 ∈ C | .matrix t => t.name.2.1 ∈ C | .mix _ t | .points _ t .. | .finish _ t .. => t.name.2.1 ∈ C | _ => False
/-- The digest of an honest leaf has a preimage only once its position has opened. -/
def Shut (s : Lab Γ) (κ : Kind) (b : Name Γ) (p : Fin 16384) (u : Seed) : Prop :=
  u ∈ s.known ∧ ∀ x, s.table (.leaf κ b p x) = some u → ∃ y ∈ s.done (κ, b), p ∈ y.2
/-- The challenges before `z` in its transcript are drawn. -/
def Ready (s : Lab Γ) : Ora₃ Γ → Prop
  | .digest κ b root _ => s.chal (.degree κ b root) ≠ none
  | .matrix t => s.chal (tested t) ≠ none
  | .mix _ t => s.chal (tested t) ≠ none
  | .points κ t .. => s.chal (tested t) ≠ none ∧ s.chal (.mix κ t) ≠ none
  | .finish κ t q n .. => s.chal (tested t) ≠ none ∧ s.chal (.mix κ t) ≠ none ∧ s.chal (.points κ t q n) ≠ none
  | _ => True
structure Tidy (s : Lab Γ) : Prop where
  closed : ∀ z v, IsDigest z → s.table z = some v → key z v ∈ s.known ∧ holds z ⊆ s.known
  once : ∀ z v z' v', Drawn C z → Drawn C z' → s.table z = some v → s.table z' = some v' → key z v = key z' v' → z = z'
  roots : ∀ κ b root, s.chal (.degree κ b root) ≠ none → root ∈ s.known
  tested : ∀ κ b root t, s.table (.digest κ b root t) ≠ none → s.chal (.degree κ b root) ≠ none
  law : ∀ z w, s.chal z = some w → w ∈ z.law.support
  lucky : ∀ z w, s.full z = some w → Foul C z → Ready s z ∧ ¬ s.Unlucky z w
  own : ∀ κ b, ∀ x ∈ s.done (κ, b), #x.2 ≤ 21 ∧ ∀ t q n v n', ∀ w ∈ s.chal (.finish κ t q n v n'), t.name = b → w.2 = x.2 → label t.said = x.1
/-- How the state grows: a new digest is a new string, or the simulator wrote it. -/
structure Extends (s s' : Lab Γ) : Prop where
  known : s.known ⊆ s'.known
  chal : ∀ z w, s.chal z = some w → s'.chal z = some w
  done : ∀ b x, s.done b = some x → s'.done b = some x
  kept : ∀ z v, Drawn C z → s.table z = some v → s'.table z = some v
  new : ∀ z v, IsDigest z → s'.table z = some v → s.table z = some v ∨ key z v ∉ s.known ∨ Written C s' z
/-- The discipline of the simulator. -/
def Fit (s : Lab Γ) : Low Γ → Prop
  | .write z _ => Written C s z
  | .top y => s.table y.point = none ∧ Ready s y.point
  | .toil κ t _ => t.name.2.1 ∉ C ∧ s.done (κ, t.name) = none
  | _ => True

/-! ## Paths -/
def Forks (T : Table₃ Γ) (l r x : Seed) : Prop := T (.fork l r) = some x
def Trees (T : Table₃ Γ) (b : Name Γ) (l r x : Seed) : Prop := T (.tree b l r) = some x
/-- The tree of an honest block stands in the table below the digest `d`. -/
def Planted (s : Lab Γ) (b : Name Γ) (y : Blank κ) (d : Seed) : Prop := s.table (.digest κ b y.front.tree.top y.front.test) = some d ∧
  ∀ p : Fin 16384, Leads (Forks s.table) 14 p (y.leaves p) y.front.tree.top ∧ Shut s κ b p (y.leaves p)
/-- An honest pool stands in the table. -/
def Stands (s : Lab Γ) (id : Sid) (i : Party Γ.ρ) (m : Faked) : Prop := Planted s (id, i, 0) m.key m.listed.2 ∧
  ∀ b u, m.listed.1[b]? = some u → ∃ y ∈ m.page b, ∃ d, Planted s (id, i, b) y.1 d ∧ s.table (.node (id, i, b) d y.2.2.top) = some u
/-- The committed matrix behind a digest, the values behind a node, and those behind the digest of a key block, by the tables of `s`. -/
def matrixAt (s : Lab Γ) (κ : Kind) (b : Name Γ) (d : Seed) : Option (Spot κ → Score) :=
  (s.table.behind κ b d).bind fun y => (s.chal (.degree κ b y.1)).bind fun γ => (s.table.columns b y γ).map held
def pulled (s : Lab Γ) (r : Node Γ) (K : ℕ) : Option Sheet := let b : Name Γ := (r.1, r.2.1, r.2.2.1)
  (anyOf fun y : Seed × Seed => s.table (.node b y.1 y.2) = some r.2.2.2).bind fun y => (matrixAt s .block b y.1).map fun w =>
    ⟨fun j => w (spot j), fun j => w (spot (128 + j)), fun n => (s.table.opened b K y.2 n).bind fun x => leafOf fun c => w c + if h : IsLeaf c then x ⟨c, h⟩ else 0⟩
def pulledKey (s : Lab Γ) (r : KeyRoot Γ) : Option ((Fin 128 → ℤ) × Four) := (matrixAt s .key (r.1, r.2.1, 0) r.2.2).map keyOf

/-! ## The claims -/
/-- **One call** keeps the shape. -/
def Steps : Prop := ∀ (Γ : Setting) C (s s' : Lab Γ) x a, Tidy C s → Fit C s x → Goes s (low x) a s' → Tidy C s' ∧ Extends C s s'
/-- **A program that only reads** keeps the shape, gets the answers of the last tables, and adds values only where it may ask. -/
def Reads : Prop := ∀ (Γ : Setting) C (α : Type) (p : Code₃ Γ α) (s s' : Lab Γ) a, Tidy C s → Goes s (reads p) a s' →
  Tidy C s' ∧ Extends C s s' ∧ s'.done = s.done ∧ Runs s'.full p a ∧ (∀ z v, s.table z = some v → s'.table z = some v) ∧
    ∀ z, p.Calls (· = z) 0 → s'.table z = s.table z
/-- **The values behind the strings of a cheater stay.** -/
def Stays : Prop := ∀ (Γ : Setting) C (s s' : Lab Γ), Tidy C s → Extends C s s' →
  (∀ (r : Node Γ) K, r.2.1 ∈ C → r.2.2.2 ∈ s.known → pulled s' r K = pulled s r K) ∧ ∀ r : KeyRoot Γ, r.2.1 ∈ C → r.2.2 ∈ s.known → pulledKey s' r = pulledKey s r
/-- **Extraction** draws nothing new and gives these values. -/
def Looks : Prop := ∀ (Γ : Setting) C (s s' : Lab Γ) id l K x e, Tidy C s → Goes s (low (.look id l K x)) e s' →
  s' = s ∧ (∀ b u, x.nodes[b]? = some u → e.1 b = pulled s (id, l, b, u) K) ∧ e.2 = pulledKey s (id, l, x.key)
/-- **Soundness.** A proof that checks against a string of a cheater has values behind it that meet the relation. -/
def Sound : Prop := ∀ (Γ : Setting) C (s : Lab Γ) (ok : Prop), Γ.OnLines → Tidy C s → ok →
  (∀ (r : Node Γ) K (c : FullClaim Γ) (o : Opening), r.2.1 ∈ C → Tame c.w.1.rounded → Runs s.full (o.check r K c.shown) ok → ∃ y ∈ pulled s r K, ∃ x radius, y.Proves x c radius) ∧
  ∀ (r : KeyRoot Γ) c (π : Proof .key), r.2.1 ∈ C → Runs s.full (π.checkKey r c) ok → ∃ x ∈ pulledKey s r, c.Holds x
/-- **Own statement.** A proof that checks against an honest string has the statement of the honest proof. -/
def Owns : Prop := ∀ (Γ : Setting) C (s : Lab Γ) id i (m : Faked) (ok : Prop), Tidy C s → Stands s id i m → ok →
  (∀ b u K (c : Shown) (o : Opening), m.listed.1[b]? = some u → Runs s.full (o.check (id, i, b, u) K c) ok → ∃ P, s.done (.block, id, i, b) = some (.inl c, P)) ∧
  ∀ c (π : Proof .key), Runs s.full (π.checkKey (id, i, m.listed.2) c) ok → ∃ P, s.done (.key, id, i, 0) = some (.inr c, P)
/-- **An honest pool** keeps the shape, stands in the table and has new strings. -/
def Pools : Prop := ∀ (Γ : Setting) C (s s' : Lab Γ) id i K B (m : Faked), Tidy C s → Goes s (lowPool id i K B) m s' →
  Tidy C s' ∧ Extends C s s' ∧ s'.done = s.done ∧ m.K = K ∧ Stands s' id i m ∧ ∀ u, u ∈ m.listed.1 ∨ u = m.listed.2 → u ∉ s.known ∧ u ∈ s'.known
/-- **An honest proof** keeps the shape and notes its statement under its name alone. -/
def Opens : Prop := ∀ (Γ : Setting) C (s s' : Lab Γ) id i, Tidy C s → i ∉ C →
  (∀ (m : Faked) (c : Shown) τ o, s.done (.block, id, i, c.n / m.K) = none → Goes s (lowProve m id i c τ) o s' → Tidy C s' ∧ Extends C s s' ∧
    ∀ b x, s'.done b = some x → s.done b = some x ∨ b = (.block, id, i, c.n / m.K) ∧ x.1 = .inl c) ∧
  ∀ (y : Blank .key) c π, s.done (.key, id, i, 0) = none → Goes s (lowProof y (id, i, 0) c) π s' → Tidy C s' ∧ Extends C s s' ∧
    ∀ b x, s'.done b = some x → s.done b = some x ∨ b = (.key, id, i, 0) ∧ x.1 = .inr c

end Glaze.Game.Joined.Argument
