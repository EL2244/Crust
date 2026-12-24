import Refine.SeedEngine.Statement.Levels
/-! # The check rings of firm programs and accounts

Section 3 of specs/exact-robust.md and sections 2 and 3 of specs/frazil-robust.md. Over 2^n the code computes modulo 2^32, and
only the low n bits of a word count. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)

/-- A check ring R with its words T: which words are elements, their reading and their vectors, the rings of small lines, the factor
of the weights of a line, and the weight of a sender over a panel at a slot. -/
structure Field (R T : Type) extends Checks R where
  good : T → Prop
  el : T → R
  data : alloc.vec.Vec T → store.Data
  narrow : Ring → Prop
  shift : Ring → R
  weight : keys.Terms → ℕ → ℕ → ℕ → R

/-- Points and values modulo a power of two keep their coordinates. -/
def lifted (m n : ℕ) : Vec → List (Lam n)
  | .two h l => l.map fun y => along (zetaL m n) m ((coordsZ m h y)[·]!)
  | _ => []
/-- count elements from place i of a stream on, each from 256 values of 22 bits. -/
def drawn (n : ℕ) (t : Tape) (count i : ℕ) : List (Lam n) :=
  (List.range count).map fun a => along (genL n) 256 ((split 22 256 (number (read t (i + 704 * a) 704)))[·]!)

def fieldK : Field K k.K := ⟨checkK, fun _ => True, elK, .K, (· = .Bit), fun _ => 1, weightE⟩
def fieldF : Field F fq.F := ⟨checkF, fun a => Red a.val, elF, .F, (· = .Residue), fun _ => 1, fun _ U j s => inF (weightQ U j s)⟩
def fieldP : Field P26 fp.P :=
  ⟨checkP, fun a => RedS a.val, elP, .P, (· = .Short), fun _ => 1, fun _ U j s => inP (weight pointS (-s) U j)⟩
def fieldG : Field Large.Six large.Six :=
  ⟨checkLarge, fun a => Large.RedP a.val, Large.elSix, .Large, (· = .Large), fun _ => 1, fun _ U j _ => Large.inSix (weight Large.pointP 0 U j)⟩
/-- The ring over 2^n, for points of degree m. A line modulo 2^k has its weights times 2^(n - k). -/
def fieldL (m n : ℕ) : Field (Lam n) lam.Lam where
  toChecks := ⟨zRing n, .L ⟨.ofNat _ n⟩, 256, genL n, nodeL n, lifted m n, Vec.ls n, .two n,
    fun t count i => some (drawn n t count i, i + 704 * count)⟩
  good _ := True
  el := elL n
  data := .L
  narrow r := ∃ k, r = .Z k ∧ 1 ≤ k.val ∧ k.val ≤ n
  shift r := match r with
    | .Z k => 2 ^ (n - k.val)
    | _ => 1
  weight t := weightZ t n

namespace Field
variable {R T : Type} (C : Field R T)
/-- The word a is the element y, the words l are the elements y, and so is the vector d. -/
def Is (a : T) (y : R) : Prop := C.good a ∧ C.el a = y
def Are (l : List T) (y : List R) : Prop := (∀ a ∈ l, C.good a) ∧ l.map C.el = y
def Holds (d : store.Data) (y : List R) : Prop := ∃ l, d = C.data l ∧ C.Are l.val y
/-- The ring as a small line reads it. -/
def on (L : Line) : Checks R := { C.toChecks with small := L.ring }
end Field

/-- The class of a ring. -/
def classOf : Ring → ℕ
  | .Residue | .F => 1
  | .Short | .P26 => 2
  | .Z _ | .L _ => 3
  | .Large | .Large6 => 4
  | _ => 0
/-- The coins of the digest g for one ring of check number c. -/
def coinsOf (g : Bytes) (c : ℕ) (ring : Ring) : Tape := oracle "seed-engine/firm-coins" (g ++ le 2 c ++ le 1 (classOf ring))

end Refine.SeedEngineFirm
