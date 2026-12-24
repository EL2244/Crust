import Aggregate.Descent.Proof.Whole
/-! The theorems on the descent through a tree of proofs. The claims stand in `Aggregate.Descent.Statement` and the files
under it. -/
namespace Aggregate.Descent
section
variable {S : Shape} {Size : Type} [Preorder Size] (C : Programs S Size)
theorem bound : Bound C := Proof.bound C
theorem boundAdditive : BoundAdditive C := Proof.boundAdditive C
theorem unroll : Unroll C := Proof.unroll C
theorem steps : Steps C := Proof.steps C
theorem hardness : Hardness C := Proof.hardness C
theorem direct : Direct C := Proof.direct C
theorem linear [CommSemiring Size] : Linear C := Proof.linear C
theorem join : Join := Proof.join
theorem tuples (ι κ : Type) (P : ℕ) : Tuples ι κ P := Proof.tuples
theorem depthZero (ι κ : Type) (P : ℕ) : DepthZero ι κ P := Proof.depthZero
end
variable {Γ : Scheme} {Place : Type} {D : DigestScheme Place} {F : Form Γ D} {S : Shape} {Named : Type}
  (run : F.Held → Named → S.Run)
theorem stepsDown : StepsDown run := Proof.stepsDown run
theorem idles (Size : Type) : Idles (Size := Size) run := Proof.idles run
theorem enters : Enters run := Proof.enters run
theorem printed : Printed run := Proof.printed run
variable {ι κ : Type} {P : ℕ} (T : Parts ι) (tests : T.Node → Prop) (salt : T.Pub → F.Salt) (list : Named → F.List')
  (view : F.Held → Named → T.Run κ P)
theorem printedTree : PrintedTree T tests salt list view := Proof.printedTree T tests salt list view
theorem whole (Size : Type) [Preorder Size] : Whole T tests salt list view Size := Proof.whole T tests salt list view Size
end Aggregate.Descent
