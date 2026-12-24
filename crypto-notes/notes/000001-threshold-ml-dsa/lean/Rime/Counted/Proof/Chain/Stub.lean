import Rime.Counted.Proof.Library.Programs.LawSplit
import Rime.Counted.Proof.Plan
open Cost
noncomputable section
set_option synthInstance.maxSize 2000
namespace Rime.Counted
open Classical Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat sample)
open Cost.Data (code)
open Rime.Counted.Library.Programs (Routes)
variable (x : Caps)

def Tolls (E : Library) (φ : Fees) : Prop := (∀ v, E.toll (.inr (3, v)) ≤ φ.big + φ.bit * v.size) ∧
  (∀ v, E.toll (.inr (2, v)) ≤ φ.call + φ.bit * v.size) ∧
  ∀ k n, n < 2 ^ 32 → E.toll (.inr (1, pair k (num (8 * n)))) ≤ (n / 136 + 2) * φ.cell + φ.bit * k.size
def way (r : Rates) (c : Price) (φ : Fees) : Fees := { r.at φ with cell := c.at φ, op := 0, req := 0 }
def Way {Z : Type} {V : Z → Type} (W : Ghost x → Fees → Port Z V) (route : (z : Z) → Own x (V z)) (s : ℕ) (r : Rates) (c : Price) : Prop :=
  Made s fun k => ∀ E φ [Lends E x φ], Tolls E φ → ∀ θ, Routes E (W θ (way r c φ)) route (pieceAt θ) (pieceOf x.L) k
def BoxWay (spare : Bool) := Way x lowPort (boxWay x spare)
def SideWay := Way x sidePort (sideWay x)
def KeyWay := Way x (fun _ => keyPort x) (keyWay x)
def PairWay := Way x (fun _ => seedPort x) (pairWay x)
def FipsWay := Way x (fun _ => fipsPort) fun y => oraWay x false (.f y)
def PatchCert (s : ℕ) (p : Price) : Prop := Made s fun k => ∀ E φ [Lends E x φ] δ (Q : Type) (R : Q → Type) (J : Port Q R) (A : Mat),
  _root_.Cost.Ex E δ J (code A) (sample (patch A)) exact k (p.at φ)
def Declines {Q : Type} {R : Q → Type} (E : Library) (U : Port Q R) (o : Q → Bool) (d : (z : Q) → R z) (c : Code) (n : ℕ) : Prop :=
  ∀ z v, ¬ o z → U.call z (.inl v) → Ev E v (d z) (U.reply z) c n
end Rime.Counted
