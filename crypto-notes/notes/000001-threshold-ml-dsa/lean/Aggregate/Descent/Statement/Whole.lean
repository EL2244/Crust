import Aggregate.Descent.Statement.Tuples
import Aggregate.Descent.Statement.Players
/-! # The tree on tuples, against the challenger

The relations of `Statement.Tuples` and the players of `Statement.Players`, put together. -/
noncomputable section
namespace Aggregate.Descent
open Classical Common Finset
variable {Γ : Scheme} {Place : Type} {D : DigestScheme Place} {F : Form Γ D} {ι κ Named : Type} {P : ℕ} (T : Parts ι)
  (tests : T.Node → Prop) (salt : T.Pub → F.Salt) (list : Named → F.List') (view : F.Held → Named → T.Run κ P)
/-- The run that `view` writes is valid only if the challenger gave its salt for the named list. -/
def registered (h : F.Held) (n : Named) : (T.shape κ P tests).Run :=
  { view h n with valid := (view h n).valid ∧ (list n, salt (view h n).pub) ∈ h.lists }
/-- **Printed wins are rare in the tree game.** -/
def PrintedTree : Prop := ∀ (X : Finset F.Salt) Z (q J : ℕ), (∀ z K t s, (Z.plays z K t s).Calls (fun _ => true) q) →
  pr (law (registered T tests salt list view) Z) (fun o => Win _ J o ∧ salt o.node.head.1 ∈ X) ≤
    q * (#X / Fintype.card F.Salt)
/-- **From the inner game to depth 0.** The first premise has the shape of `Tree.Top`, with the chance of a wide trapdoor for `x`,
and `Tree.enters` proves it for the built tree. Sound
folds and one extractor for each level stay premises, and the three laws are proved for these relations. -/
def Whole (Size : Type) [Preorder Size] : Prop := let run := registered T tests salt list view
  ∀ size h (read : F.Held → F.Candidate → Move _ Named) lose (Z : F.Player (Option F.Candidate)) ext (grow : Size → Size)
    (εF εK a : Size → ℝ) (J : ℕ) (g : Size) (x : ℝ),
  let C := players run size h
  let Z' := thenApply Z fun h y => y.elim lose (read h)
  Form.inner Z ≤ x + Z.wins (fun h y => Win _ J (out run h (read h y))) → ¬ (T.shape κ P tests).rel lose.2.1 →
  (∀ g, 0 ≤ εF g ∧ 0 ≤ εK g ∧ 0 ≤ a g) →
  (∀ j < J, FoldSound C εF j ∧ Grows C (extract C ext j) grow ∧ Knowledge C (ext j) εK a j) → size Z' ≤ g →
  Form.inner Z ≤ x + (√(∑ k ∈ range J, (εF (grow^[k] g) + εK (grow^[k] g)) +
    pr (law run (descend C (extract C ext) J Z')) (Win _ 0)) + ∑ k ∈ range J, a (grow^[k] g)) ^ 2
end Aggregate.Descent
