import Common.Hops.Proof.Eval
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Cost.Proof.Quantum.Row
import Rime.Counted.Proof.Library.Field.Base
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Oracle.Lifted.Base
import Shared.Shell.Base
import Shared.Shell.Base.Via
/-! # What the quantum row gives a program that meets its costs -/
noncomputable section
set_option exponentiation.threshold 1100
namespace Cost.Superposed
open Classical Shared.Games Shared.GamesRime Common Quantum Cost.Val
open Cost.Data (code)

section
variable {I Q α Q' : Type} (I' α' : Type) {R : Q → Type} (R' : Q' → Type) [Data I] [Nonempty I] [Data Q] [∀ x, Data (R x)]
  [∀ x, Nonempty (R x)] [Data α] [Data I'] [Data Q'] [∀ x, Data (R' x)] [Data α'] [Nonempty α'] (E : Library) (M : Reduction)
  (o : Q → Bool) (A : Attacker I Q R α) (below : Q' → Bool) (k ρ ι T : ℕ)
/-- Around a quantum adversary with q queries in d layers, the program is a quantum program with the stated calls below,
and ok holds in each state that it can reach. A floor g on the tolls bounds its classical calls by T / g. -/
def _root_.Rime.Counted.Covered (ok : Val → Prop) : Prop := ∀ j q d h, A.Caps o j q d h → ∀ i : I', Lifted α' R' E M o A i below k j q d ∧
  ((code i).size ≤ ι → ∀ (c : _ → Bool) g, 0 < g → (∀ z, c z → g ≤ E.toll (z.map code id)) → Lives α' R' E ρ c M o A i ok (T / g + k * h))
/-- Each call of an oracle pays g or more. -/
def _root_.Rime.Counted.Floor (g : ℕ) : Prop := ∀ z : Q' ⊕ ℕ × Val, (Sum.elim below (fun _ => true) z : Bool) → g ≤ E.toll (z.map code id)
variable {I' α' R' E M o A below k ρ ι T}
theorem _root_.Rime.Counted.covered_of_costs {b ok} (hk : Law.Pointwise o (Sum.elim below fun _ => true) k (M.layer E o : Layer I R α I' R' α').host)
    (hT : M.Costs I' α' R' E o ρ b A.shadow ι T ok) : Rime.Counted.Covered I' α' R' E M o A below k ρ ι T ok := fun j q d h hA i =>
  let r := row I Q α I' Q' α' R R' E M o below k i A j q d h hA hk; ⟨r.1, r.2 ρ b ι T ok hT⟩
end

end Cost.Superposed
