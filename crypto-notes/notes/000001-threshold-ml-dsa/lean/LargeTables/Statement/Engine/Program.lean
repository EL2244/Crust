import LargeTables.Statement.Engine.Rings

/-! # The engine for large groups: programs and their values

A *program* lists wires, the places that keep them and the lifts of bits. This file defines the types of one profile, programs, and the values that a
program computes. All holders prepare.

**The class of programs.** All programs here are sealed. They have drawn sources, mixed sources with chosen columns, kept places by elements and by
values, lifts by two returned wires, and given wires: stored, carried from an earlier batch, or public. The signer and its key generation compute in
this class. Where a form in wires with equal slots is sent at one slot and lane, the crate checks a row at each value (layout 4 of proofs/seed-engine-large.md). A
program may have such *further rows*, if their values lie in the ideal of the rows that are not further rows. -/
noncomputable section
namespace LargeTables
open Finset Function Classical Common SeedEngine

/-- The types and sizes of a profile. Wires, covers, values, lifts, stored wires and further rows have names in finite types, and a program uses some of them. -/
structure Setting where
  H : Type
  [holders : Fintype H] [order : LinearOrder H]
  f : ℕ
  /-- Slots, and slot 1. -/
  σ : Type
  [slots : Fintype σ]
  base : σ
  /-- The rings, and the ring of bits. -/
  Rg : Type
  [rings : Fintype Rg]
  kind : Rg → Kind H σ
  bit : Rg
  (Wire Cover Value Lift Stored Further : Rg → Type)
  [wires : ∀ ρ, Fintype (Wire ρ)] [covers : ∀ ρ, Fintype (Cover ρ)] [values : ∀ ρ, Fintype (Value ρ)] [lifts : ∀ ρ, Fintype (Lift ρ)]
  [furthers : ∀ ρ, Fintype (Further ρ)]
  down : (ρ : Rg) → Lift ρ → Ring.Down (kind ρ).toRing (kind bit).toRing
  /-- The shapes with lanes in each slot, and with equal slots that hold one value. -/
  (laned plain : (ρ : Rg) → (kind ρ).Shape)
  /-- The slots of a stored wire. -/
  storedAt : (ρ : Rg) → Stored ρ → Finset σ
  /-- A bound on the number of levels, and the mask and slot of each node of a level. -/
  top : ℕ
  nodeAt : Fin 14 → Fin 14 × σ
  /-- The holders whose points a list of degree d hands out. -/
  shown : ℕ → Finset H
  /-- The keys that deal with their holders, the stream of a key under one name, private values and the lists of a dealer. -/
  (Key St Priv Listed : Type)
  [keys : Fintype Key] [st : AddCommGroup St] [st' : Fintype St] [priv : AddCommGroup Priv] [listed : AddCommGroup Listed]
  members : Key → Finset H
  /-- Salts, names and digests (64 bytes), MACs and notes (32 bytes), inputs of the hash for names, and the indices of weights. -/
  (Dg Mac Name A B : Type)
  [dg : Fintype Dg] [dg' : Nonempty Dg] [mac : AddCommGroup Mac] [mac' : Fintype Mac] [left : Fintype A] [right : Fintype B]
attribute [instance] Setting.holders Setting.order Setting.slots Setting.rings Setting.wires Setting.covers Setting.values Setting.lifts Setting.furthers
  Setting.keys Setting.st Setting.st' Setting.priv Setting.listed Setting.dg Setting.dg' Setting.mac Setting.mac' Setting.left Setting.right

namespace Setting
variable (G : Setting)
abbrev P (ρ : G.Rg) := (G.kind ρ).P
abbrev V (ρ : G.Rg) := ZMod (G.kind ρ).N
abbrev Λ (ρ : G.Rg) := (G.kind ρ).Λ
/-- The degree f' of packed wires. -/
def f' : ℕ := G.f + Fintype.card G.σ - 1
/-- A slot and a lane. -/
abbrev Pos (ρ : G.Rg) := G.σ × (G.kind ρ).Lane

/-- How a wire of a program gets its points. -/
inductive Role (ρ : G.Rg)
  | idle
  | stored (l : G.Stored ρ)
  /-- An output of the batch with the last digest g, read through a map. -/
  | carried (ρ' : G.Rg) (g : G.Dg) (x : G.Wire ρ') (m : Ring.Map (G.kind ρ').toRing (G.kind ρ).toRing)
  /-- The polynomial of degree κ - 1 with these slots. -/
  | known (y : G.σ → G.P ρ)
  | drawn
  /-- A row of a mixed source: what the private values of each dealer add to its slots. -/
  | chosen (feed : G.H → G.Priv →+ G.σ → G.P ρ)
  | kept (round : ℕ)
  /-- The wire ϱ + ϱ₁ modulo 2 of a lift. -/
  | parity (ρ' : G.Rg) (l : G.Lift ρ') (h : G.bit = ρ)

/-- A sum of wires with public factors, and a constant. -/
structure Line (ρ : G.Rg) where (terms : List (G.P ρ × G.Wire ρ)) (const : G.P ρ)
/-- A product of two sums, or a lifted value ι (ϱ - ϱ₁) times a factor. A linear term is a product with the constant 1. -/
inductive Term (ρ : G.Rg) | prod (x y : G.Line ρ) | lifted (l : G.Lift ρ) (c : G.V ρ)
abbrev Form (ρ : G.Rg) := List (G.Term ρ)
/-- A value of a kept wire sums terms, each read in a slot and a lane, with public factors. By values each term is its own. By elements it is the
form of a cover. -/
inductive How (ρ : G.Rg) | values (reads : List (G.V ρ × G.Pos ρ × G.Term ρ)) | elements (reads : List (G.V ρ × G.Pos ρ × G.Cover ρ))
/-- A value: its wire, its slot and lane there, the element of the domain that moves this value alone, and its form. -/
structure Kept (ρ : G.Rg) where (wire : G.Wire ρ) (pos : G.Pos ρ) (unit : G.σ → G.P ρ) (how : G.How ρ)
/-- A lift modulo 2^m, of the bits of a form or, with no form, of a source. -/
structure Lifting where (m round : ℕ) (form : Option (G.Form G.bit))

/-- All wires on which a party holds points: those of the program, the three wires of a lift, and those that the check draws. -/
inductive Held (ρ : G.Rg)
  | prog (x : G.Wire ρ) | seed (l : G.Lift ρ) | root (l : G.Lift ρ) | iota (l : G.Lift ρ)
  | x₀ (t : Fin (G.kind ρ).ℓ) | y₀ (t : Fin (G.kind ρ).ℓ) | level (i : Fin G.top) (n : Fin 14) (t : Fin (G.kind ρ).d)
  | blind (t : Fin (G.kind ρ).ℓ) | last (t : Fin (G.kind ρ).d) | form (t : Fin (G.kind ρ).d)
/-- All covers in a ring: those of the program, the zero cover of a square, and those of Open. -/
inductive Veil (ρ : G.Rg) | prog (t : G.Cover ρ) | square (l : G.Lift ρ) | opened (t : Fin (G.kind ρ).ℓ)
/-- The rows of the check in a ring. -/
inductive Row (ρ : G.Rg)
  | value (v : G.Value ρ) | guard (x : G.Held ρ) (i : G.σ × Fin (G.kind ρ).w) | square (l : G.Lift ρ) (a : G.Pos ρ)
  | inverse (l : G.Lift ρ) (a : G.Pos ρ) | bits (ρ' : G.Rg) (l : G.Lift ρ') (h : G.bit = ρ) (a : G.Pos ρ) | further (e : G.Further ρ)
instance (ρ : G.Rg) : Fintype (G.Held ρ) := Fintype.ofEquiv _ (proxy_equiv% G.Held ρ)
instance (ρ : G.Rg) : Fintype (G.Veil ρ) := Fintype.ofEquiv _ (proxy_equiv% G.Veil ρ)
instance (ρ : G.Rg) : Fintype (G.Row ρ) := Fintype.ofEquiv _ (proxy_equiv% G.Row ρ)

/-- A point on each wire. -/
abbrev Pts := (ρ : G.Rg) → G.Held ρ → G.P ρ
/-- The drafts of a party: on wires, on covers, and on the cover over bits of each lift. -/
abbrev Drafts := G.Pts × ((ρ : G.Rg) → G.Veil ρ → G.P ρ) × ((ρ : G.Rg) → G.Lift ρ → G.P G.bit)
/-- The streams of all keys under one name. -/
abbrev Streams := G.Key → G.St

/-- A program, with its supply and the layout of its check. -/
structure Program where
  /-- The rings in use, and the last round r₀. -/
  rings : Finset G.Rg
  depth : ℕ
  role : (ρ : G.Rg) → G.Wire ρ → G.Role ρ
  shape : (ρ : G.Rg) → G.Wire ρ → (G.kind ρ).Shape
  value : (ρ : G.Rg) → G.Value ρ → Option (G.Kept ρ)
  cover : (ρ : G.Rg) → G.Cover ρ → Option (ℕ × G.Form ρ)
  lift : (ρ : G.Rg) → G.Lift ρ → Option G.Lifting
  output : (ρ : G.Rg) → G.Wire ρ → Prop
  /-- The terms of each further row, with their factors, slots and lanes. -/
  further : (ρ : G.Rg) → G.Further ρ → List (G.V ρ × G.Pos ρ × G.Term ρ) := fun _ _ => []
  /-- The supply: the drafts and the lists of a party, from the digest of the name, streams and its private values. Drafts are those of rows, after the mix. The
  digest may pick the dealers. -/
  draft : G.Dg → G.H → G.Streams × G.Priv →+ G.Drafts
  list : G.Dg → G.H → G.Streams × G.Priv →+ G.Listed
  /-- A row has the weight α_a α'_b, or α_a alone, times a fixed factor, and so has each wire in the test of form, plain or raised. -/
  pair : (ρ : G.Rg) → G.Row ρ → G.A × Option G.B
  scale : (ρ : G.Rg) → G.Row ρ → G.Λ ρ
  formPair : (ρ : G.Rg) → G.Held ρ × Bool → G.A × Option G.B
  formScale : (ρ : G.Rg) → G.Held ρ × Bool → G.Λ ρ
  /-- The block counts, the entry of each product of each row, a product that gives the right factor of an entry, and the entries of x₀ and y₀. -/
  blocks : G.Rg → List ℕ
  entry : (ρ : G.Rg) → G.Row ρ → ℕ → ℕ
  lead : (ρ : G.Rg) → ℕ → Option (G.Row ρ × ℕ)
  (atX atY : G.Rg → ℕ)

/-- The values of the wires of a program, by slot, and the bits of its lifts. -/
abbrev Vals := ((ρ : G.Rg) → G.Wire ρ → G.σ → G.P ρ) × ((ρ : G.Rg) → G.Lift ρ → G.σ → (G.kind G.bit).Lane → G.V G.bit)

variable {G} {ρ : G.Rg}
/-- A sum, on an element for each wire. -/
def Line.at (x : G.Line ρ) (y : G.Wire ρ → G.P ρ) : G.P ρ := (x.terms.map fun t => t.1 * y t.2).sum + x.const
/-- The value of a term in a slot and a lane. **A lifted value is its bit.** -/
def Term.value (w : G.Vals) (a : G.Pos ρ) : G.Term ρ → G.V ρ
  | .prod x y => (G.kind ρ).out (x.at (w.1 ρ · a.1) * y.at (w.1 ρ · a.1)) a.2
  | .lifted l c => c * (w.2 ρ l a.1 ((G.down ρ l).lane a.2)).val

namespace Program
variable (P : G.Program)
/-- The round of a lift, or zero. -/
def liftRound (l : G.Lift ρ) : ℕ := ((P.lift ρ l).map (·.round)).getD 0
/-- The round after which a wire stands. -/
def round (x : G.Wire ρ) : ℕ := match P.role ρ x with
  | .drawn | .chosen _ => 1 | .kept r => r | .parity _ l _ => P.liftRound l | _ => 0
/-- The terms of a value, each with its factor, slot and lane. -/
def reads : G.How ρ → List (G.V ρ × G.Pos ρ × G.Term ρ)
  | .values l => l
  | .elements l => l.flatMap fun r => (((P.cover ρ r.2.2).map (·.2)).getD []).map fun t => (r.1, r.2.1, t)
/-- What a value should hold. -/
def aim (w : G.Vals) (u : G.Kept ρ) : G.V ρ := ((P.reads u.how).map fun r => r.1 * r.2.2.value w r.2.1).sum
/-- The slots m, with each value of the wire x set to what it should hold. -/
def settle (w : G.Vals) (x : G.Wire ρ) (m : G.σ → G.P ρ) : G.σ → G.P ρ :=
  m + ∑ v, ((P.value ρ v).map fun u => if u.wire = x then (P.aim w u - (G.kind ρ).out (m u.pos.1) u.pos.2) • u.unit else 0).getD 0
/-- **The run on values** through round r. The start holds the values of given wires and sources, for a kept wire the values of its mask, and the bits
of lifted sources. -/
def run (start : G.Vals) : ℕ → G.Vals
  | 0 => start
  | r + 1 =>
    let w := run start r
    let bits (ρ : G.Rg) (l : G.Lift ρ) := if P.liftRound l = r + 1 then (((P.lift ρ l).bind (·.form)).map fun φ s b =>
      (φ.map fun t => t.value w (s, b)).sum).getD (start.2 ρ l) else w.2 ρ l
    (fun ρ x => if P.round x = r + 1 then match P.role ρ x with
      | .kept _ => P.settle w x (start.1 ρ x)
      | .parity ρ' l h => fun s => h ▸ (G.kind G.bit).inn (bits ρ' l s)
      | _ => w.1 ρ x else w.1 ρ x, bits)
end Program
end Setting
end LargeTables
