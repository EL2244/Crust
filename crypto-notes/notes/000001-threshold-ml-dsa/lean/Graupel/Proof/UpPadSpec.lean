import Graupel.Statement.Reductions.Pads
open Common.Hop
noncomputable section
namespace Graupel.Proof.Up.Pad
open Classical Finset Function Common
open Common (Game Nothing)
open Common.Hop (box)

structure Setup where
  (X M V : Type) [group : AddCommGroup V] [finite : Fintype V] (name : X → M) (hon : X → Finset Party) (clash : X → X → Prop)
attribute [instance] Setup.group Setup.finite
variable (P : Setup)
def Clear (l : List P.X) : Prop := ∀ x ∈ l, ∀ y ∈ l, ¬ P.clash x y
def real : Game Unit (fun _ : P.X × Party => P.V) Bool :=
  Hop.box (V := fun _ : P.M × Party × Party => P.V) (fun _ => unif P.V) ([] : List P.X)
    (fun c l => (·, c.1 :: l) <$> among call (P.name c.1) (P.hon c.1) c.2) (Clear P)
abbrev Memo := P.X → Party → Option P.V
def next (m : Memo P) (x : P.X) (j : Party) : PMF P.V := (m x j).elim
  (if ∀ k ∈ (P.hon x).erase j, (m x k).isSome then .pure (-∑ k ∈ (P.hon x).erase j, (m x k).getD 0) else unif P.V) .pure
def serve (c : P.X × Party) (s : List P.X × Memo P) : Prog Empty Nothing (P.V × List P.X × Memo P) :=
  if c.2 ∈ P.hon c.1 then (fun v => (v, c.1 :: s.1, update s.2 c.1 (update (s.2 c.1) c.2 (some v)))) <$>
    sample (next P s.2 c.1 c.2) else pure (0, c.1 :: s.1, s.2)
def ideal : Game Unit (fun _ : P.X × Party => P.V) Bool :=
  Hop.box (V := Nothing) (fun e => e.elim) (([], fun _ _ => none) : List P.X × Memo P) (serve P) fun s => Clear P s.1
def Uniform : Prop := ∀ P : Setup, (∀ x y, P.name x = P.name y → x = y ∨ P.clash x y) →
  ∀ B, (real P).chance B ≤ (ideal P).chance B
end Graupel.Proof.Up.Pad
