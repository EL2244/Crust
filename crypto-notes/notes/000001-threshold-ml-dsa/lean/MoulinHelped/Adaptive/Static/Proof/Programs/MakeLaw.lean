-- Counterpart under static corruption: `MoulinHelped.Proof.Programs.MakeLaw`.
import MoulinHelped.Adaptive.Static.Model.Steps
open Common Moulin MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)

def makeSignAt (y : Vals) (v : Dealt) (n : ℕ) : Fp := read v (signsOf y n)
def Rooted (y : Vals) (v : Dealt) : Prop := ∀ n < 30984, (y n).1 ≠ 0 ∧ v false n * v false n = (y n).1
def bitNat (y : Vals) (v : Dealt) (i : ℕ) : ℕ := if makeSignAt y v i = 1 then 1 else 0
def tritOf (a : Fp) : Fp := (omega - omega ^ 2)⁻¹ * ((cubeRoot (a * (a * a)))⁻¹ * a - (cubeRoot (a * (a * a)))⁻¹ ^ 2 * (a * a))
def digit3 (a : Fp) : Fin 3 := if tritOf a = -1 then 0 else if tritOf a = 0 then 1 else 2
def digit9 (v : Dealt) (i : ℕ) : Fin 9 := ⟨3 * (digit3 (v true (33 + 2 * i))).val + (digit3 (v true (33 + (2 * i + 1)))).val, by
  have := (digit3 (v true (33 + 2 * i))).2; have := (digit3 (v true (33 + (2 * i + 1)))).2; omega⟩
def digitsAt (v : Dealt) : Signs := (fun i => digit9 v i, fun i => digit9 v (1280 + i))
def keyAt (_y : Vals) (v : Dealt) : Pair := keyOf (digitsAt v)
def Cubed (v : Dealt) (g : ℕ → Fp) : Prop :=
  ∀ j < 5632, g (6 + j) ≠ 0 ∧ g (6 + j) = v true (33 + j) * (v true (33 + j) * v true (33 + j))
def qmNat (y : Vals) (v : Dealt) (c : ℕ) : ℕ := ∑ j ∈ range 20, 2 ^ j * bitNat y v (20 * c + j)
def candAt (y : Vals) (v : Dealt) (c : ℕ) : ℕ := ∑ j ∈ range 44, 2 ^ j * bitNat y v (30720 + 44 * c + j)
def foundOf (g : ℕ → Fp) : List ℕ := (List.range 6).filter fun c => g c = 1
def testX (r : Row) (s : Pair) (i : ℕ) : Fp := if i = 0 then (gram' r s 0 : Fp) else (sides (gram' r s · ^ 2) : Fp)
def CondMake (r : Row) (y : Vals) (v : Dealt) (g o : ℕ → Fp) : Prop :=
  (∀ c < 6, g c = if candAt y v c < Moulin.P then 1 else 0) ∧
    (2 ≤ (foundOf g).length → ∀ i < 2, o i = testX r (keyAt y v) i + (candAt y v ((foundOf g).getD i 0) : Fp)) ∧ Cubed v g
def gatesShown (ys : List (List Fp)) (c : ℕ) : Fp := if c < 6 then (ys.getD 6 []).getD c 0 else (ys.getD 1 []).getD (c - 6) 0
def testShown (ys : List (List Fp)) (i : ℕ) : Fp := (ys.getD 7 []).getD i 0
def idealVal (r : Row) (y : Vals) (v : Dealt) : Output → ℕ → Fp
  | .key => fun k => (cut (2944, 0) (keyAndGram r (keyAt y v)) k).1
  | .quotient => fun k => nth (fun c : Fin 1536 => ((qmNat y v c : ℕ) : Fp)) k
  | .seedCoin => fun k => if k < 12 then v true (21 + k) else 0
  | .testBits => fun k => nth ![((bits r (keyAt y v)).1.toNat : Fp), ((bits r (keyAt y v)).2.toNat : Fp)] k
  | .tieMask => fun k => if k < 21 then v true k else 0
  | _ => fun _ => 0
def idealFirst (r : Row) : PMF (Output → ℕ → Fp) := do
  let s ← keyLaw; let qm ← unif Proof.Quotient; let ω ← unif Omega; let u ← unif (Fin 21 → Fp)
  pure fun
    | .key => fun k => (cut (2944, 0) (keyAndGram r s) k).1
    | .quotient => fun k => nth (fun c => ((qm c).val : Fp)) k
    | .seedCoin => fun k => nth ω k
    | .testBits => fun k => nth ![((bits r s).1.toNat : Fp), ((bits r s).2.toNat : Fp)] k
    | .tieMask => fun k => nth u k
    | _ => fun _ => 0

end MoulinHelped.Adaptive
