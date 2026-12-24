import Aggregate.Costed.Proof.Descent
/-! The descent for programs. The claims stand in `Aggregate.Costed.Statement`. -/
namespace Aggregate.Costed
open Cost
variable {Γ : Scheme} {Place : Type} {D : DigestScheme Place} {F : Form Γ D} {S : Descent.Shape} {Named : Type} [Data Place]
  [Nonempty Place] [Data F.List'] [Data F.Salt] [Data D.Entry] [Data D.Trapdoor] [Nonempty D.Trapdoor]
  (M : Format F S Named) (run : F.Held → Named → S.Run)
theorem descends : M.Descends run := Proof.descends M run
theorem counts : M.Counts run := Proof.counts M run
theorem idles : M.Idles run := Proof.idles M run
theorem circle : M.Circle run := Proof.circle M run
theorem tests {ι κ : Type} {P : ℕ} (T : Descent.Trapdoor ι κ) (t : Descent.Tuple ι κ P) : Tests T t := Proof.tests T t
end Aggregate.Costed
