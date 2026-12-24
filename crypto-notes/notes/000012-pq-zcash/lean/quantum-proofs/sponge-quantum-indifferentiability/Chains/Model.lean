import Indifferentiability.Model
/-! Chains over a random function: the two worlds and the simulator. -/
open Finset Matrix Classical SpongeIndiff
open QueryEngine (pm UniM)
noncomputable section
namespace ChainIndiff

/-- A chain.  Strings list their blocks last first; the point x(m) of a single block is x [m] 0. -/
structure Chain (M X C : Type) [Zero C] where
  S : Finset (List M)
  ne : [] ∉ S
  closed : ∀ m v, m :: v ∈ S → v ≠ [] → v ∈ S
  input : List M → Prop
  last : ∀ m v, m :: v ∈ S → ¬ input v
  x : List M → C → X
  one : ∀ m m', [m] ∈ S → [m'] ∈ S → x [m] 0 = x [m'] 0 → m = m'
  other : ∀ m v κ m', m :: v ∈ S → v ≠ [] → κ ≠ 0 → [m'] ∈ S → x (m :: v) κ ≠ x [m'] 0
  slot : ∀ m v κ m' v' κ', m :: v ∈ S → v ≠ [] → κ ≠ 0 → m' :: v' ∈ S → v' ≠ [] → κ' ≠ 0 → x (m :: v) κ = x (m' :: v') κ' → κ = κ'
  block : ∀ m m' v κ, m :: v ∈ S → m' :: v ∈ S → v ≠ [] → κ ≠ 0 → x (m :: v) κ = x (m' :: v) κ → m = m'

/- A value is a pair in R × C, and C holds its inner part. -/
variable {M X R C W : Type} [Fintype X] [DecidableEq X] [AddCommGroup R] [Fintype R] [DecidableEq R] [AddCommGroup C] [Fintype C] [DecidableEq C]
  [Fintype W] (c : Chain M X C) {J : ℕ}
namespace Chain
def Str : Type := {w // w ∈ c.S}
def Inp : Type := {w : c.Str // c.input w.1}
def Inn : Type := {w : c.Str // ¬ c.input w.1}
instance : DecidableEq c.Str := Classical.decEq _
instance : DecidableEq c.Inp := Classical.decEq _
instance : DecidableEq c.Inn := Classical.decEq _
instance : Fintype c.Str := Finset.fintypeCoeSort _
instance : Fintype c.Inp := Subtype.fintype _
instance : Fintype c.Inn := Subtype.fintype _
/-- The value at the end of a string, and the function on inputs. -/
def u (h : X → R × C) : List M → R × C
  | [] => 0
  | m :: v => h (c.x (m :: v) (u h v).2)
def hash (h : X → R × C) (w : c.Inp) : R × C := c.u h w.1.1
end Chain

/-- Work space, the output z of primitive queries, the outputs z_i of construction queries. -/
abbrev Regs (W R C : Type) (J : ℕ) := W × (R × C) × (Fin J → R × C)
/-- A primitive query has a point, or none if the control is off.  A construction query of length k and width j + 1. -/
inductive Query (W : Type) (J : ℕ)
  | prim (ad : W → Option X)
  | cons (k j : ℕ) (on : W → Bool) (str : W → Fin (j + 1) → c.Inp) (short : ∀ a i, (str a i).1.1.length ≤ k)
      (same : ∀ a i, (str a i).1.1.tail = (str a 0).1.1.tail)
def Query.cost : Query c W J → ℕ
  | .prim _ => 1
  | .cons k j _ _ _ _ => 2 * (k - 1) + (j + 1)
structure Dist (W R : Type) [Fintype W] [Fintype R] (J : ℕ) where
  init : Regs W R C J → ℂ
  unit : nm init = 1
  prog : List (Query c W J × Matrix (Regs W R C J) (Regs W R C J) ℂ)
  uni : ∀ s ∈ prog, UniM s.2
variable {c}
def Dist.cost (A : Dist c W R J) : ℕ := (A.prog.map (·.1.cost)).sum
def addZ (a : Regs W R C J) (y : R × C) : Regs W R C J := (a.1, a.2.1 + y, a.2.2)
/-- Add f of input i to z_i. -/
def addF (f : c.Inp → R × C) {j : ℕ} (on : W → Bool) (str : W → Fin (j + 1) → c.Inp) (a : Regs W R C J) : Regs W R C J :=
  (a.1, a.2.1, fun i => a.2.2 i + if h : on a.1 ∧ i < j + 1 then f (str a.1 ⟨i, h.2⟩) else 0)
section run
variable {N : Type} [Fintype N] (f : c.Inp → R × C) (P : (W → Option X) → Matrix (Regs W R C J × N) (Regs W R C J × N) ℂ)
def Query.mat : Query c W J → Matrix (Regs W R C J × N) (Regs W R C J × N) ℂ
  | .prim ad => P ad
  | .cons _ _ on str _ _ => pm fun x => (addF f on str x.1, x.2)
def run : List (Query c W J × Matrix (Regs W R C J) (Regs W R C J) ℂ) → (Regs W R C J × N → ℂ) → Regs W R C J × N → ℂ
  | [], ψ => ψ
  | s :: l, ψ => run l (lft s.2 *ᵥ (s.1.mat f P *ᵥ ψ))
def Dist.out (A : Dist c W R J) (m : N) : Regs W R C J × N → ℂ := run f P A.prog fun x => if x.2 = m then A.init x.1 else 0
end run
def Dist.real (A : Dist c W R J) : Matrix (Regs W R C J) (Regs W R C J) ℂ := dens fun h : X → R × C =>
  A.out (c.hash h) (fun ad => pm fun x => (addZ x.1 (((ad x.1.1).map h).getD 0), x.2)) ()

/-! The simulator. -/
/-- The tables K and O. -/
abbrev Mem (c : Chain M X C) (R : Type) := (c.Inn → Option (R × C)) × (X → Option (R × C))
/-- What a query does: nothing; add F(w); R_w^B with B the values whose inner part is not κ; CPC on O_x. -/
inductive Case (c : Chain M X C)
  | off
  | ask (w : c.Inp)
  | node (w : c.Inn) (κ : Option C)
  | free (x : X)
def reading (w : c.Str) (κ : Option C) : Case c := if h : c.input w.1 then .ask ⟨w, h⟩ else .node ⟨w, h⟩ κ
/-- The chain of w reaches x from the inner string v, whose value has the inner part κ. -/
def Fits (x : X) (v : c.Inn) (w : c.Str) (κ : C) : Prop := w.1.tail = v.1.1 ∧ κ ≠ 0 ∧ c.x w.1 κ = x
def Starts (x : X) (w : c.Str) : Prop := w.1.tail = [] ∧ c.x w.1 0 = x
/-- The least inner string that matches x. -/
def hit (K : c.Inn → Option (R × C)) (x : X) : Option c.Inn := least fun v => ∃ w y, K v = some y ∧ Fits x v w y.2
def case (K : c.Inn → Option (R × C)) : Option X → Case c
  | none => .off
  | some x => match least (Starts (c := c) x), hit K x with
    | some w, _ => reading w none
    | none, some v => ((least fun e : c.Str × C => Fits x v e.1 e.2).map fun e => reading e.1 (some e.2)).getD .off
    | none, none => .free x
def Case.par (s : Mem c R) : Case c → Option (Mem c R)
  | .node w κ => (s.1 w).bind fun y => if some y.2 = κ then none else some (Function.update s.1 w none, s.2)
  | .free x => (s.2 x).map fun _ => (s.1, Function.update s.2 x none)
  | _ => none
def Case.val (s : Mem c R) : Case c → R × C
  | .node w _ => (s.1 w).getD 0
  | .free x => (s.2 x).getD 0
  | _ => 0
def Case.name : Case c → Option c.Inp
  | .ask w => some w
  | _ => none
variable (F : c.Inp → R × C) (ad : W → Option X)
/-- The one query to F. -/
def ask : Matrix (Regs W R C J × Mem c R) (Regs W R C J × Mem c R) ℂ :=
  pm fun x => (addZ x.1 (((case x.2.1 (ad x.1.1)).name.map F).getD 0), x.2)
def cmp : Matrix (Regs W R C J × Mem c R) (Regs W R C J × Mem c R) ℂ := bk fun a => swp fun s => (case s.1 (ad a.1)).par s
def read : Matrix (Regs W R C J × Mem c R) (Regs W R C J × Mem c R) ℂ := pm fun x => (addZ x.1 ((case x.2.1 (ad x.1.1)).val x.2), x.2)
def sim : Matrix (Regs W R C J × Mem c R) (Regs W R C J × Mem c R) ℂ := ask F ad * (cmp ad * read ad * cmp ad)
def Dist.idealWith {N : Type} [Fintype N] (A : Dist c W R J)
    (S : (c.Inp → R × C) → (W → Option X) → Matrix (Regs W R C J × N) (Regs W R C J × N) ℂ) (m : N) :
    Matrix (Regs W R C J) (Regs W R C J) ℂ := dens fun F : c.Inp → R × C => A.out F (S F) m
def Dist.ideal (A : Dist c W R J) : Matrix (Regs W R C J) (Regs W R C J) ℂ := A.idealWith sim (fun _ => none, fun _ => none)

end ChainIndiff
