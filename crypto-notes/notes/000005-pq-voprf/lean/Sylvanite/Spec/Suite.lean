import Sylvanite.Spec.SuiteId
import Sylvanite.Spec.Lemmas.Math.Protocol.InstancesMore
import Sylvanite.Spec.Lemmas.Math.Protocol.KeySuites
import Sylvanite.Spec.Math.Cost.SampGaussSuites
import Sylvanite.Spec.Final.Claims
/-! The constants of each suite, and the facts about them that definitions need. -/
namespace Sylvanite.SuiteId
open Suites Nizk
set_option maxRecDepth 8000

@[reducible] protected noncomputable def P : SuiteId → Params | .P192T => Suites.P192T | .V192 => Suites.V192 | .V192T => Suites.V192T | .B192 => Suites.B192
@[reducible] protected noncomputable def C : (s : SuiteId) → Consts s.P
  | .P192T => consts_P192T | .V192 => consts_V192 | .V192T => consts_V192T | .B192 => consts_B192
/-- The extension field of the client's proof, and the parameters of both proofs. -/
@[reducible] protected def deg : SuiteId → ℕ
  | .P192T => Par.deg_P192T | .V192 => Par.deg_V192 | .V192T => Par.deg_V192T | .B192 => Par.deg_B192
instance (s : SuiteId) : Fact (Irreducible (Polynomial.X ^ s.deg - Polynomial.C (2 : ZMod s.P.q))) := by
  cases s; exacts [irr_P192T, irr_V192, irr_V192T, irr_B192]
instance (s : SuiteId) : NeZero s.deg := ⟨by cases s <;> decide⟩
protected abbrev F (s : SuiteId) : Type := Kx s.deg (2 : ZMod s.P.q)
noncomputable instance (s : SuiteId) : Fintype s.F := Module.fintypeOfFintype (Kx.basis ..)
@[reducible] protected noncomputable def cl : (s : SuiteId) → ClientCfg s.P s.F | .P192T => cl_P192T | .V192 => cl_V192 | .V192T => cl_V192T | .B192 => cl_B192
@[reducible] protected noncomputable def layout : (s : SuiteId) → KeyLayout s.P
  | .P192T => keyLayout_P192T | .V192 => keyLayout_V192 | .V192T => keyLayout_V192T | .B192 => keyLayout_B192
@[reducible] protected noncomputable def key : (s : SuiteId) → KeyCfg s.P
  | .P192T => keyCfg_P192T | .V192 => keyCfg_V192 | .V192T => keyCfg_V192T | .B192 => keyCfg_B192
/-- The constants of the privacy analysis, and of the Gaussian sampler of the key simulator. -/
@[reducible] protected def priv : SuiteId → Privacy.Consts
  | .P192T => Privacy.cP192T | .V192 => Privacy.cV192 | .V192T => Privacy.cV192T | .B192 => Privacy.cB192
@[reducible] protected def gaussC : SuiteId → List ℕ
  | .P192T => Cost.gaussC_P192T | .V192 => Cost.gaussC_V192 | .V192T => Cost.gaussC_V192T | .B192 => Cost.gaussC_B192
@[reducible] protected def gaussB : SuiteId → ℕ
  | .P192T => Cost.gaussB_P192T | .V192 => Cost.gaussB_V192 | .V192T => Cost.gaussB_V192T | .B192 => Cost.gaussB_B192

variable (s : SuiteId)

/-- The constants in the bounds: without traces, with traces, and with traces against quantum adversaries. -/
protected noncomputable abbrev plain : Final.Numbers := ⟨(s.K : ℕ), s.simBits, s.e⟩
protected noncomputable abbrev traced : Final.Numbers := ⟨(s.K + 1 : ℕ), s.simBits - 1, s.e⟩
protected noncomputable abbrev qtraced : Final.Numbers := ⟨(s.K : ℕ), s.simBits - 5, s.e⟩

protected noncomputable abbrev suite : Suite := s.C.full s.cl s.key
protected noncomputable abbrev seeded : Seeding s.suite := s.C.seeded s.cl s.key

protected theorem fits : s.C.Fits := by
  cases s; exacts [P192T_fits, V192_fits, V192T_fits, B192_fits]
protected theorem proofFits : Consts.ProofFits s.cl s.key := by
  cases s; exacts [P192T_proofFits, V192_proofFits, V192T_proofFits, B192_proofFits]
protected theorem clOk : s.cl.Ok := by
  cases s; exacts [cl_P192T_ok, cl_V192_ok, cl_V192T_ok, cl_B192_ok]
protected theorem clNorms : s.cl.Norms num(level) := by
  cases s; exacts [cl_P192T_norms, cl_V192_norms, cl_V192T_norms, cl_B192_norms]
protected theorem numA : NumA s.P.q s.cl.bits s.cl.logN s.cl.ψ.val s.cl.k s.cl.nr s.cl.l s.cl.η s.cl.g s.clThr num(level) s.cl.e s.cl.μ s.zk := by
  cases s
  · convert numA_P192T using 1 <;> decide +kernel
  · convert numA_V192 using 1 <;> decide +kernel
  · convert numA_V192T using 1 <;> decide +kernel
  · convert numA_B192 using 1 <;> decide +kernel
protected theorem keyOk : s.key.Ok num(level) s.keyThr := by
  cases s; exacts [keyCfg_P192T_ok, keyCfg_V192_ok, keyCfg_V192T_ok, keyCfg_B192_ok]
protected theorem noWrap : s.P.NoWrap := by
  cases s; exacts [P192T_noWrap, V192_noWrap, V192T_noWrap, B192_noWrap]
protected theorem t_l1 : ∑ i, |Neg.coeff s.P.t i| = s.l1 := by
  cases s; exacts [P192T_t_l1, V192_t_l1, V192T_t_l1, B192_t_l1]
protected theorem blindFits : s.C.BlindFits := by
  cases s; exacts [P192T_blindFits, V192_blindFits, V192T_blindFits, B192_blindFits]
protected theorem bounded : s.suite.Bounded s.C.ladW.bound.toNat s.βMax := by
  cases s; exacts [P192T_bounded, V192_bounded, V192T_bounded, B192_bounded]
protected theorem faithful : s.seeded.Faithful (s.C.coinsCl s.cl s.key) (s.C.coinsPk s.cl s.key) ((2 ^ 16 : ℕ) * (2 ^ 256)⁻¹) := by
  cases s; exacts [P192T_faithful, V192_faithful, V192T_faithful, B192_faithful]
protected theorem keyDetermined : s.suite.KeyDetermined s.priv.Good := by
  cases s; exacts [P192T_keyDetermined, V192_keyDetermined, V192T_keyDetermined, B192_keyDetermined]
protected theorem good : s.key.C.Good (P := s.P) = s.priv.Good := by
  cases s; exacts [Privacy.good_P192T, Privacy.good_V192, Privacy.good_V192T, Privacy.good_B192]
instance : Nonempty (Fin s.suite.P.m) := ⟨⟨0, by cases s <;> decide⟩⟩

/-- All hash queries of the suite as strings. -/
protected noncomputable def bridge : Bridge (List Byte) Block s.seeded.Q s.seeded.R :=
  Consts.bridge s.fits (Consts.proofBytes s.fits s.proofFits)

end Sylvanite.SuiteId
