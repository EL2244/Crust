import Ml87.Glaze.Centred.Game.Proof.Pool.Flags
import Ml87.Glaze.Groups.Statement.Realize
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.Base` for keys on small groups.
/-! # The pool in layers: keys, secrets and tosses -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Glaze.Game.Hybrid (Paid Ends odds)
open Finset hiding image
open scoped ENNReal
export Glaze.Game.Hybrid (Ends)
variable {Γ : Setting}

/-! ## Keys -/
/-- The pad of a pair on a quartet, which only the coins read. The pad of a party with itself is its mask `ν`. -/
abbrev PadOp (Γ : Setting) := Sid × Party Γ.ρ × Party Γ.ρ × ℕ
inductive KeyOp (Γ : Setting)
  | ora (z : Ora Γ) | pub (z : Ora₂ Γ) | key (a b : Party Γ.ρ) | mask (a b : Party Γ.ρ) (label : Dig) | known (id : Sid) (a b : Party Γ.ρ) (g : ℕ)
abbrev KeyOp.Ans : KeyOp Γ → Type | ora z => z.Ans | pub z => z.Ans | key .. => B32 | mask .. => Response | known .. => Quartet
structure KeySt (Γ : Setting) where
  K : Party Γ.ρ → Party Γ.ρ → B32
  ora : Tab (Ora.Ans (Γ := Γ)) := fun _ => none
  (pub hidden : Tab (Ora₂.Ans (Γ := Γ)) := fun _ => none)
  own : Sid × Party Γ.ρ → Option Four := fun _ => none
namespace KeySt
variable (s : KeySt Γ)
def pair (a b : Party Γ.ρ) : B32 := s.K (min a b) (max a b)
def readOra (z : Ora Γ) : PMF (z.Ans × KeySt Γ) := (ro Ora.law z s.ora).map fun r => (r.1, { s with ora := r.2 })
def readPub (z : Ora₂ Γ) : PMF (z.Ans × KeySt Γ) := (ro Ora₂.law z s.pub).map fun r => (r.1, { s with pub := r.2 })
def readHidden (z : Ora₂ Γ) : PMF (z.Ans × KeySt Γ) := (ro Ora₂.law z s.hidden).map fun r => (r.1, { s with hidden := r.2 })
end KeySt
variable (C : Finset (Party Γ.ρ))
/-- With `priv`, pads of honest pairs are private cells. -/
def padHost (priv : Bool) (x : PadOp Γ) (s : KeySt Γ) : PMF (Quartet × KeySt Γ) :=
  let a := x.2.1; let b := x.2.2.1
  if a = b then (ro (V := fun _ => Four) (fun _ => Common.unif Four) (x.1, a) s.own).map fun r => ((0, r.1), { s with own := r.2 })
  else if priv ∧ a ∉ C ∧ b ∉ C then s.readHidden (.pads 0 x.1 (min a b) (max a b) x.2.2.2)
  else s.readPub (.pads (s.pair a b) x.1 (min a b) (max a b) x.2.2.2)
def keyHost (priv : Bool) : (x : KeyOp Γ) → KeySt Γ → PMF (x.Ans × KeySt Γ)
  | .ora z, s => s.readOra z
  | .pub z, s => s.readPub z
  | .key a b, s => .pure (if a ∈ C ∨ b ∈ C then s.pair a b else 0, s)
  | .mask a b label, s => if a = b then .pure (0, s) else s.readOra (.mask (s.pair a b) label)
  | .known id a b g, s => if a ≠ b ∧ (a ∈ C ∨ b ∈ C) then padHost C priv (id, a, b, g) s else .pure (0, s)

/-! ## Secrets and their commitments -/
abbrev Name (Γ : Setting) := Sid × Party Γ.ρ
abbrev Point (Γ : Setting) := Name Γ × B32
inductive SecOp (Γ : Setting) | ask (z : Point Γ) | make (h : Name Γ) | «show» (h : Name Γ) | seen | accept (h : Name Γ) (d : Dig)
abbrev SecOp.Ans : SecOp Γ → Type | ask _ | make _ => Dig | «show» _ => B32 | seen => Point Γ → Option Dig | accept .. => Unit
/-- `seen` holds the points that were asked in public, and those of shown secrets. `dup` says that a new output was accepted before, or was the output of another point under its name. -/
structure SecSt (Γ : Setting) where
  (names : Name Γ → Option B32 := fun _ => none) (table seen : Point Γ → Option Dig := fun _ => none)
  (made : Name Γ → Option Dig := fun _ => none) (accepted : Set (Name Γ × Dig) := ∅) (dup : Prop := False)
/-- Reads the table at a point. -/
def SecSt.read (s : SecSt Γ) (z : Point Γ) : PMF (Dig × SecSt Γ) :=
  (ro (V := fun _ => Dig) (fun _ => Common.unif Dig) z s.table).map fun r =>
    (r.1, { s with table := r.2, dup := s.dup ∨ s.table z = none ∧ ((z.1, r.1) ∈ s.accepted ∨ ∃ x, s.table (z.1, x) = some r.1) })
def secHost : (x : SecOp Γ) → SecSt Γ → PMF (x.Ans × SecSt Γ)
  | .ask z, s => (s.read z).map fun r => (r.1, { r.2 with seen := update s.seen z (some r.1) })
  | .make h, s => (ro (V := fun _ => B32) (fun _ => Common.unif B32) h s.names).bind fun a =>
      (s.read (h, a.1)).map fun r => (r.1, { r.2 with names := a.2, made := update s.made h (some r.1) })
  | .show h, s => (ro (V := fun _ => B32) (fun _ => Common.unif B32) h s.names).map fun a =>
      (a.1, { s with names := a.2, seen := (s.made h).elim s.seen fun m => update s.seen (h, a.1) (some m) })
  | .seen, s => .pure (s.seen, s)
  | .accept h d, s => .pure ((), { s with accepted := insert (h, d) s.accepted })

/-! ## Tosses -/
/-- For each cheater and block, by how much the values of the block miss those of the key block. -/
abbrev Gaps (Γ : Setting) := Party Γ.ρ → ℕ → Option ((Fin 128 → Score) × Four)
inductive TossOp (Γ : Setting)
  | ask (z : Ora₂ Γ)
  | fix (id : Sid) (tr : Bytes) (B : Order Γ) (lines : Party Γ.ρ → Option Listed) (secrets : Party Γ.ρ → Option B32) (off : Gaps Γ)
abbrev TossOp.Ans : TossOp Γ → Type | ask z => z.Ans | fix .. => Unit
structure TossSt (Γ : Setting) where
  table : Tab (Ora₂.Ans (Γ := Γ)) := fun _ => none
  (tags : Sid → Option Dig := fun _ => none) (tossed : Dig → Option Sid := fun _ => none) (order : Sid → Order Γ := 0)
  (off : Sid → Gaps Γ := fun _ _ _ => none) (spins : Sid × ℕ → Option (Party Γ.ρ → Spin Γ.R) := fun _ => none)
  /-- The input of a toss was read before it was set; a tag was in use; a matrix `Υ` fits a false tie. -/
  (early reused tied : Prop := False)
namespace TossSt
variable (s : TossSt Γ)
def read (z : Ora₂ Γ) : PMF (z.Ans × TossSt Γ) := (ro Ora₂.law z s.table).map fun r => (r.1, { s with table := r.2 })
/-- The rotations and shifts of block `b` of the pool `id`. -/
def spin (id : Sid) (b : ℕ) : PMF ((Party Γ.ρ → Spin Γ.R) × TossSt Γ) :=
  (ro (V := fun _ => Party Γ.ρ → Spin Γ.R) (fun _ => spun _ Γ.R (s.order id).K) (id, b) s.spins).map fun r => (r.1, { s with spins := r.2 })
/-- The matrix fits a false tie of `l` in a block of the pool `id`. -/
def Fits (id : Sid) (l : Party Γ.ρ) (Υ : Tie) : Prop := ∃ b < (s.order id).blocks, ∃ d ∈ s.off id l b, d.1 ≠ 0 ∧ d.2 + Υ *ᵥ d.1 = 0
/-- The seeds under which some value was read. -/
def used : Set Dig := {t | s.tossed t ≠ none ∨ s.table (.link t) ≠ none ∨ (∃ i, s.table (.tie t i) ≠ none) ∨ ∃ i n, s.table (.turn t i n) ≠ none ∨ s.table (.shifts t i n) ≠ none}
/-- The state once a toss is set. -/
def fixed (id : Sid) (tr : Bytes) (B : Order Γ) (lines : Party Γ.ρ → Option Listed) (secrets : Party Γ.ρ → Option B32) (off : Gaps Γ) (x : Dig × Columns) : TossSt Γ :=
  { s with
    table := update (update s.table (.toss tr B.sn id lines secrets) (some x.1)) (.link x.1) (some x.2), tags := update s.tags id (some x.1)
    tossed := update s.tossed x.1 (some id), order := update s.order id B, off := update s.off id off
    early := s.early ∨ s.table (.toss tr B.sn id lines secrets) ≠ none, reused := s.reused ∨ x.1 ∈ s.used }
end TossSt
/-- Without `set` the oracles are plain, and `fix` does nothing. -/
def tossHost (set : Bool) : (x : TossOp Γ) → TossSt Γ → PMF (x.Ans × TossSt Γ)
  | .ask (.turn seed l b), s => match s.tossed seed with
    | some id => if b < (s.order id).blocks then (s.spin id b).map fun r => ((r.1 l).1, r.2) else s.read (.turn seed l b)
    | none => s.read (.turn seed l b)
  | .ask (.shifts seed l n), s => match s.tossed seed with
    | some id => if n < (s.order id).size then (s.spin id (n / (s.order id).K)).map fun r => ((r.1 l).2 (n % (s.order id).K), r.2)
        else s.read (.shifts seed l n)
    | none => s.read (.shifts seed l n)
  | .ask (.tie seed l), s => (s.read (.tie seed l)).map fun r => (r.1, { r.2 with
      tied := s.tied ∨ s.table (.tie seed l) = none ∧ ∃ id ∈ s.tossed seed, s.Fits id l r.1 })
  | .ask z, s => s.read z
  | .fix id tr B lines secrets off, s => if set ∧ s.tags id = none then (Common.unif (Dig × Columns)).map fun x => ((), s.fixed id tr B lines secrets off x)
      else .pure ((), s)

/-! ## The base -/
abbrev Rest (Γ : Setting) := KeyOp Γ ⊕ SecOp Γ ⊕ TossOp Γ
abbrev Rest.Ans : Rest Γ → Type := Two KeyOp.Ans (Two SecOp.Ans TossOp.Ans)
abbrev BaseSt (Γ : Setting) := KeySt Γ × SecSt Γ × TossSt Γ
def base (priv set : Bool) : (x : PadOp Γ ⊕ Rest Γ) → BaseSt Γ → PMF (Two (fun _ => Quartet) Rest.Ans x × BaseSt Γ)
  | .inl x, s => (padHost C priv x s.1).map fun r => (r.1, r.2, s.2)
  | .inr (.inl x), s => (keyHost C priv x s.1).map fun r => (r.1, r.2, s.2)
  | .inr (.inr (.inl x)), s => (secHost x s.2.1).map fun r => (r.1, s.1, r.2, s.2.2)
  | .inr (.inr (.inr x)), s => (tossHost set x s.2.2).map fun r => (r.1, s.1, s.2.1, r.2)

end Glaze.Game.Joined.Hybrid
