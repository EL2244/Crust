import NistP.Small.Check.Net
import NistP.SmallBase.Trace.Poly
/-! # What the lanes of a unit say (part of the statements) -/
namespace NistP.Small
open Isa (W)
open NistP.SmallBase.Trace (Ideal)

/-- How words hold elements (by classes of bounds) and data other than numbers. -/
structure Format (p : ℕ) where
  le : ℕ → ℕ → Bool
  rep : ℕ → List W → ZMod p → Prop
  is : ℕ → List W → List ℕ → Prop
  rep_mono : ∀ {c c' l v}, le c c' → rep c l v → rep c' l v

def number : List W → ℕ
  | [] => 0
  | w :: r => w.toNat + 2 ^ 64 * number r

def Fields : ℕ → List (ℕ × List ℕ) → Prop
  | _, [] => True
  | w, f :: r => f.2 = [w % 2 ^ f.1] ∧ Fields (w / 2 ^ f.1) r

variable {p : ℕ} (X : Format p) (D : Ideal)

def Format.has (kind : ℕ) (l : List W) (d : List ℕ) : Prop := if kind = 0 then d = [number l] else X.is kind l d

def words (x : List W) (pos : List ℕ) : List W := pos.map (x.getD · 0)

/-- The group holds the residue v.1, or the data v.2. -/
def Arg.Holds (x : List W) : Arg → ZMod p × List ℕ → Prop
  | .elem c pos, v => X.rep c (words x pos) v.1 ∧ v.2 = [v.1.val]
  | .data k pos, v => X.has k (words x pos) v.2
  | .bits pos lo len, v => v.2 = [(x.getD pos 0).toNat / 2 ^ lo % 2 ^ len]
  | .const n, v => v.2 = [n]

def Expr.value (vs : List (ZMod p × List ℕ)) (r : ℕ → List ℕ) : Expr → ZMod p
  | .var i => (vs.getD i (0, [])).1
  | .cast j => ((r j).headD 0 : ℕ)
  | .num n => n
  | .add a b => a.value vs r + b.value vs r
  | .sub a b => a.value vs r - b.value vs r
  | .mul a b => a.value vs r * b.value vs r

def Out.Holds (y : List W) (vs : List (ZMod p × List ℕ)) (r : ℕ → List ℕ) : Out → Prop
  | .elem c pos e => X.rep c (words y pos) (e.value vs r)
  | .data k pos j => X.has k (words y pos) (r j)
  | .fields pos l => Fields (y.getD pos 0).toNat (l.map fun f => (f.1, r f.2))

/-- If the arguments x hold the values vs and these meet the condition of the lane's function, the results y hold what the lane says. -/
def Lane.Holds (x y : List W) (L : Lane) : Prop :=
  (∀ e ∈ L.fixed, x.getD e.1 0 = e.2) → ∀ vs, List.Forall₂ (Arg.Holds X x) L.ins vs →
    let ds := if L.name = "" then [] else vs.map (·.2)
    (L.name ≠ "" → D.pre L.name ds) → ∀ o ∈ L.outs, o.Holds X y vs ((D.fn L.name ds).getD · [])

/-- The function with k results means the lanes. -/
def Means (f : List W → List W) (k : ℕ) (l : List Lane) : Prop :=
  ∀ x, ∀ L ∈ l, L.Holds X D x ((List.range k).map ((f x).getD · 0))

def Given.Holds (ι : ℕ → List ℕ) (x : List W) : Given → Prop
  | .elem c pos h => X.rep c (words x pos) ((ι h).headD 0 : ℕ)
  | .data k pos h => X.has k (words x pos) (ι h)
  | .num c pos n => X.rep c (words x pos) n
  | .bytes pos h first count => Fields (x.getD pos 0).toNat ((List.range count).map fun j => (8, ((ι h).map ([·])).getD (first + j) []))

/-- The functions on data that the checker knows. -/
structure Basic : Prop extends D.Basic where
  id : ∀ l, D.fn "id" l = l
  ext : ∀ w lo len, D.fn "ext" [[w], [lo], [len]] = [[w / 2 ^ lo % 2 ^ len]]
  join : ∀ l : List W, D.fn "join" (l.map ([·.toNat])) = [[number l]]
  items : ∀ b, D.fn "items" [b] = b.map ([·])

end NistP.Small
