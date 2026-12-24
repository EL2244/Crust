import Sylvanite.Spec.Leak.Extra
import Sylvanite.Spec.Final.QDefined
/-!
The claims of Spec/Final/Defined.lean in any model, for parties that show their leakage: `key`, `value`,
`session` and `start` return values on admissible arguments.
-/
open ENNReal
namespace Sylvanite.Final
open Model Scheme
variable {Leak : Type} {M : Model Bytes (Bridge.RB Bytes Block)} (Γ : Play M Leak)
  (S : Scheme Bytes (Bridge.RB Bytes Block) Leak) (ok : Bytes → List Bytes → Prop)
  (within : ∀ {G RG α}, M.Adv G RG α → (G → List Srv) → Count → ℕ → Prop)
  (seen : Count → Count) (g : ℕ) (F P : Count → ℕ → ℕ → ℝ≥0∞)

/-- `within A calls n N` bounds the calls of `A`, and `seen n` adds the hash calls that the model and
the traces cost. `F` bounds failure, at the counts `n` themselves, and `P` is the cost of the sessions in POPRIV1, which counts `g`
more in `T` per session. -/
structure DefinedIn : Prop where
  real : ∀ (A : M.Adv Srv _ Unit) n N T, within A ([·]) n N → (seen n).work ≤ T →
    Γ.servers (S.failing ok A) ≤ F n N T
  /-- Watching for failures costs nothing, so the claims on POPRF apply to `S.failing ok A`. -/
  counts : ∀ (A : M.Adv Srv (Srv.Ans Leak) Unit) n N, within A ([·]) n N → within (S.failing ok A) ([·]) n N
  /-- In any world `I` that is `ε` from the real one for adversaries with these counts, such as the
  ideal world of a POPRF claim, an admissible call is refused with at most `ε` more. -/
  ideal : ∀ (A : M.Adv Srv _ Unit) n N T (I ε : M.Adv Srv (Srv.Ans Leak) Bool → ℝ≥0∞),
    within A ([·]) n N → (seen n).work ≤ T →
    (∀ B, within B ([·]) n N → gap (Γ.servers B) (I B) ≤ ε B) →
    I (S.failing ok A) ≤ F n N T + ε (S.failing ok A)
  popriv1 : ∀ A n N T, within A Pop1.calls n N → (seen n).work + g * n.session ≤ T →
    gap (Γ.servers (Prod.fst <$> wrap (transEach false) A ()))
      (Γ.servers (Prod.fst <$> wrap (transEach true) A ())) ≤ 2 * P (seen n) N T + 2 * F n N T

/-- `qfailBound` when a test of an output reads the hash of its tag twice, and computing the trace of a
request reads up to 65 strings of the hash of its tag. -/
noncomputable def qfailShown (f t m : ℕ) (n : Count) (T : ℕ) : ℝ≥0∞ :=
  qfailBound f t n (n.tags m + n.check + 65 * (n.eval + n.session)) T

end Sylvanite.Final
