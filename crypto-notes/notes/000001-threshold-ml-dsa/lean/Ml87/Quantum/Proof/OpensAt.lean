import Ml87.Quantum.Proof.OpensPlan
import Common.Prog
-- A copy of `Quantum.Proof.OpensAt` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The bound on Opens at one value of the public data -/
noncomputable section
namespace Quantum.Opened
open Classical Common Common.Tell Finset Matrix
open scoped ENNReal
variable {Q α Z Y J K C : Type} {R : Q → Type} {S : Regs} [Fintype Y] [Fintype J] [Fintype K]
variable (G : Opening R Z Y J K C) (z : Z)

/-- The weight of the leaves that meet win, in game b. -/
def real (o : Q → Bool) (b : Bool) (win : α → List Q → Prop) :
    Tree S (Bool × Q) (Flag R) α → St J K Y S → List Q → ℝ≥0∞
  | .ret a, Ψ, xs => if win a xs then .ofReal (nrm Ψ) else 0
  | .draw p k, Ψ, xs => ∑' i, p i * real o b win (k i) Ψ xs
  | .act _ op k, Ψ, xs => ∑ i, real o b win (k i) (fun w => op i *ᵥ Ψ w) xs
  | .layer l f k, Ψ, xs => real o b win k (fun w => shift l (fun x => Joint.value
      (fun c : Bool × Q => some (G.oracle (z, w.2, w.1) xs c.2)) (f x)) (Ψ w)) xs
  | .ask c k, Ψ, xs => if asks o c then ∑' r, real o b win (k r) (keep (fun w => G.oracle (z, w.2, w.1) xs c.2 = r) Ψ) xs
      else ∑' r, real o b win (k r) (keep (fun w => (G.step b (z, w.2, w.1) c.2 xs).1 = r) Ψ) (c.2 :: xs)
/-- Twice the gap at z, written with no difference. -/
def AtZ : Prop := ∀ (Q α Z Y J K C : Type) (R : Q → Type) (S : Regs) [Fintype Y] [Nonempty Y] [Fintype J] [Fintype K]
  [Nonempty K] (G : Opening R Z Y J K C) z o (t : Tree S (Bool × Q) (Flag R) α) ψ (q d h : ℕ) (win : α → List Q → Prop),
  G.Law → mass ψ = 1 → t.Caps (asks o) (fun f => Names G o (named G f) f) q d h →
  let P := fun b (E : α → List Q → Prop) => real G z o b E t (fun _ => ψ) []
  P true win + P false (fun a xs => ¬ win a xs) ≤
    P true (fun a xs => ¬ win a xs) + P false win + .ofReal (32 * (√(d * q) + h) ^ 2 / Fintype.card K)
end Quantum.Opened
