import Sylvanite.Proof.Math.Quantum.OmuDefs
/-! Online extraction with a finer count of the calls that can complete a bad challenge. -/
open ENNReal
namespace Sylvanite.ProofSys
open Quantum
open Sylvanite.Comp hiding pure
variable {St Ctx Wit Q₂ Y : Type} {P : ProofSys St Ctx Wit} {R₂ : Q₂ → Type} {RY : Y → Type}
  [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)]

/-- A classical query `q` to the proof system's oracle weighs `c q`, a verification `cc`. -/
def wHot (c : P.Q → ℕ) (cc : ℕ) : P.VQ Q₂ Y → ℕ
  | .inl (.inl q) => c q
  | .inr (.inl _) => cc
  | _ => 0

/-- `QExt.Sound.bound` when `H` bounds these weights, with four for a superposition query. -/
def QExt.Fine (X : P.QExt R₂ Y RY) (c : P.Q → ℕ) (cc : ℕ) (dl : ℕ → ℕ → ℕ → ℝ≥0∞)
    (cm : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ ctx M {α σ : Type} (A : Prog (SumR P.R R₂) M (P.VQ Q₂ Y) (P.VR R₂ Y RY Bool) α)
    (H T n : ℕ), A.Cost (weight 4 (wHot c cc)) H → A.Cost (weight 1 wH) T →
    A.Cost (weight 0 wVer) n →
    ∀ (k : ∀ y, σ → Comp Q₂ R₂ (RY y × σ)) (s : σ) (L : Log Q₂ R₂) (E : α × σ → Prop),
    rt (Pr (((den (fun q => ask (R := P.VR R₂ Y RY Bool) (Sum.inl q)) A).sim (P.serveV ctx k) s).run
        (prodH P.ro (Sylvanite.ro (unif R₂))) ([], L)) fun o => E o.1)
      ≤ rt (Pr (((den (fun q => ask (R := SumR R₂ RY) (Sum.inl q))
          ((A.subst P.verdict).sim (X.step ctx) X.init)).sim (serve₂ k) s).run
          (Sylvanite.ro (unif R₂)) L) (fun o => X.ok o.1.1.2 ∧ E (o.1.1.1, o.1.2)) + dl H T n ^ 2)
        + cm T n

end Sylvanite.ProofSys
