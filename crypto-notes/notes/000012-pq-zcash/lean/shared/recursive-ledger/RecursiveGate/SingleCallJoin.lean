import RecursiveGate.Join
import RecursiveGate.ClosedLift
import RecursiveGate.OneTable
/-! The join on a log of single calls, with no extractor in the premise: a run names one table. No chance is stated here. -/
namespace RecursiveGate.CipherLift
open TowerProofs RecursiveVerifier.WholeMessageStep
variable (R : Rg) (T : Rd) (Cl : ℕ → Asg → Cu → Prop) (D : Finset (Rows.In × ChildLayoutSteps.Cell))
/-- D holds the calls of the table w of id i, and so on for the tables that it decodes below: it ends -/
inductive Unf : ℕ → Asg → Prop
  | mk {i w} : (∀ u, Cl i w u → Has D u) ∧ T.Ex i w → (∀ y ∈ T.kd i w, ∀ v, R.Named (· ∈ W D) y v → Unf y.id (T.nar y.id v)) → Unf i w
variable {R T Cl D} {c : CompiledCircuits.Cf} (m : ∀ i w, T.Ms i w = WB c (Cl i w)) (s : Shows D c) (g : R.Step (W D) ∧ R.Last (· ∈ W D))
include m s g
theorem Unf.gd {i w} (u : Unf R T Cl D i w) (a : i ∈ R.ids) : ∃ X, R.Gd T (· ∈ W D) X i w := (Rg.finds g.1).imp fun X f => by
  induction u with | mk h _ ih => exact .mk ⟨fun e y => holdsB s h.1 e (m .. ▸ y), h.2⟩ (g.2.2 _ a _ _) (fun y _ => f y) fun y z b => ih y z _ (f y b) b.1
/-- accepted under c on calls that D holds: one named table, and joinL's premises -/
theorem joinC (o : R.Ok) {n} (a : R.Acc (WB c (Has D)) n) (u : ∀ v, R.Named (· ∈ W D) n v → Unf R T Cl D n.id (T.nar n.id v)) :
    R.Acc (· ∈ W D) n ∧ ∃! v, R.Named (· ∈ W D) n v ∧ ∃ X, R.Gd T (· ∈ W D) X n.id (T.nar n.id v) := have b := a.mono fun _ => holds s; have ⟨_, f⟩ := Rg.finds g.1
  ⟨b, _, ⟨f n b, (u _ (f n b)).gd m s g b.1⟩, fun _ y => y.1.one g.2.1 o (f n b)⟩
#print axioms joinC
end RecursiveGate.CipherLift
