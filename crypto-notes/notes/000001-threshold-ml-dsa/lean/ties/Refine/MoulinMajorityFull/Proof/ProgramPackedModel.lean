import Refine.MoulinMajorityFull.Proof.ProgramModel
open Moulin
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
namespace Prog
variable (m : Prog)

def noWires : Wv := ⟨0, 0, 1, 0⟩

def showProducts (x y : Wv) (v : Option Wv) (count : ℕ) : (ℕ × ℕ) × Prog :=
  m.claim x y (v.getD noWires) count (if count = 0 then 0 else x.len / count) false none

def given (count : ℕ) (pts : List Fp) : Wv × Prog := m.node count (fun _ j => pts.getD j 0) false

def pointsAt (ys : ℕ → Fp) (v : Wv) : List Fp :=
  if m.follows then [] else (v.all m.lists).map fun w => if m.wait w then 0 else m.val (m.path ys) w

def addForm (fs : List (ℕ × ℕ)) (len per : ℕ) : List (ℕ × ℕ) := if len = 0 then fs else fs ++ [(len, per)]
def formStart (fs : List (ℕ × ℕ)) (f : ℕ) : ℕ := ((fs.take f).map (·.1)).sum
def per (fs : List (ℕ × ℕ)) (f : ℕ) : ℕ := (fs.getD f (0, 0)).2
def claimAt (fs : List (ℕ × ℕ)) (f i : ℕ) : CW := m.claims.getD (formStart fs f + i) ⟨[], none, false, none⟩
def product (ys : ℕ → Fp) (fs : List (ℕ × ℕ)) (f i p : ℕ) : Fp × Fp :=
  let w := (m.claimAt fs f i).pairs.getD p (0, 0); (m.val (m.path ys) w.1, m.val (m.path ys) w.2)
def addedAt (ys : ℕ → Fp) (fs : List (ℕ × ℕ)) (f i : ℕ) : Fp := m.added (m.path ys) (m.claimAt fs f i)
def formsWaiting (fs : List (ℕ × ℕ)) (nl : ℕ) : List (ℕ × ℕ) := (fs.drop nl).map fun f => (f.1, f.1 * f.2)

def PreShowProducts (x y : Wv) (v : Option Wv) (count : ℕ) : Prop :=
  x.len = y.len ∧ x.len = (if count = 0 then 0 else x.len / count) * count ∧ (∀ w ∈ v, w.len = 0 ∨ w.len = count) ∧
    m.PreClaim x y (v.getD noWires) ∧ count < 2 ^ 32
def PreGiven (count : ℕ) (pts : List Fp) : Prop := m.PreNode count ∧ (m.follows = false → pts.length = count)

theorem showProducts_fst (x y : Wv) (v : Option Wv) (count : ℕ) :
    (m.showProducts x y v count).1 = (m.count, m.count + count) := rfl
end Prog
end Refine.MoulinMajorityFull
