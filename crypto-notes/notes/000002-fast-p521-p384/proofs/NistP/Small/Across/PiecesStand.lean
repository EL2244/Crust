import NistP.Small.Across.Pieces
import NistP.Small.Across.Like
import NistP.Small.Init.Sound
/-! # The writers while something stands for the machine (statements of a step) -/
namespace NistP.Small.Across
variable [Routines] [Paces]
open NistP.Edge

/-- The names that only the stand-in calls -/
def mine (f : String) : Bool := f == "fastp_control" || f.startsWith "fastp_piece"
/-- P defines neither these nor fastp_code, and does not name them. -/
def Lacks (P : Program) : Prop := P.funcs.all fun f => f.1 != "fastp_code" && !mine f.1 && avoids mine f.2.body

def Readies (C : Curve) (X : Format C.p) (D : Dump) (free : List ℕ) (pace : ℕ) (P : Program) (i : ℕ) : Prop :=
  Lacks P ∧ Prep.Prepares C X D (P.with "fastp_code" (pieces D i free pace)) i
def Starts (C : Curve) (X : Format C.p) (D : Dump) (free : List ℕ) (pace : ℕ) (P : Program) (head : List ℕ) (known : ℕ) : Prop :=
  Lacks P ∧ Small.Init.Makes C X D (P.with "fastp_code" (pieces (Small.Init.both D) 0 free pace)) head known

theorem stood {P Q : Program} {F G} (e : F = G) (q : Q = P.with "fastp_code" F) (p : Program → Prop) (h : p Q) : p (P.with "fastp_code" G) := e ▸ q ▸ h
theorem for_all {α} {a : Prop} {b : α → Prop} (h : a) (k : ∀ x, b x) : ∀ x, a ∧ b x := fun x => ⟨h, k x⟩

end NistP.Small.Across
