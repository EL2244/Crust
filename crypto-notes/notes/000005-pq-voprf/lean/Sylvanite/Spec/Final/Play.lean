import Sylvanite.Spec.Final.Password
import Sylvanite.Spec.Final.Batch
import Sylvanite.Spec.Bridge
/-!
The probabilities from which all advantages are built, for a scheme in a model, and for code that
computes its hash function itself, averaged over that function.
-/
open ENNReal MeasureTheory
namespace Sylvanite.Final
open Scheme
variable {Q : Type} {R : Q → Type} {Leak : Type}

structure Play (M : Model Q R) (Leak : Type) where
  /-- The adversary outputs `true` against the servers, or against the clients. -/
  servers : M.Adv Srv (Srv.Ans Leak) Bool → ℝ≥0∞
  clients : ℕ∞ → Env M Leak Bool → ℝ≥0∞
  pw : ℕ → ℝ≥0∞ → M.Adv Pw (Pw.Ans Leak) Bytes → ℝ≥0∞
  (verif uniq : ℕ∞ → Env M Leak Unit → ℝ≥0∞)
  key : Env M Leak Unit → ℝ≥0∞

noncomputable def Scheme.play (S : Scheme Q R Leak) (good : Bytes → Bytes → Comp Q R Bool)
    (M : Model Q R) : Play M Leak where
  servers A := S.real A true
  clients lim A := S.withClients lim A true
  pw := S.pwAdv
  verif := S.verifAdv
  uniq := S.uniqAdv
  key := S.keyAdv good

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

/-- The mean of `f` at a uniformly random function. -/
noncomputable def mean (f : (∀ q, R q) → ℝ≥0∞) : ℝ≥0∞ :=
  letI : ∀ q, MeasurableSpace (R q) := fun _ => ⊤
  ∫⁻ H, f H ∂Measure.infinitePi fun q => (unif R q).toMeasure

/-- `S H` is played with the function `H`, which the adversary may query too. -/
noncomputable def playMean (S : (∀ q, R q) → Scheme Q R Leak)
    (good : Bytes → Bytes → Comp Q R Bool) : Play (rom Q R) Leak where
  servers A := mean fun H => ((S H).play good (fixed H)).servers A
  clients lim A := mean fun H => ((S H).play good (fixed H)).clients lim A
  pw g p A := mean fun H => ((S H).play good (fixed H)).pw g p A
  verif lim A := mean fun H => ((S H).play good (fixed H)).verif lim A
  uniq lim A := mean fun H => ((S H).play good (fixed H)).uniq lim A
  key A := mean fun H => ((S H).play good (fixed H)).key A

end Sylvanite.Final
