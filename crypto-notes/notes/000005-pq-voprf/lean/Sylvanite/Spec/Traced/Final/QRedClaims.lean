import Sylvanite.Spec.Traced.Final.QClaims
import Sylvanite.Spec.Traced.Bound.Logic
import Sylvanite.Spec.Traced.Views
import Sylvanite.Spec.Code.Final.Suites
import Sylvanite.Spec.Leak.QExtraRed
import Sylvanite.Spec.Math.Quantum.ThinServers
import Sylvanite.Spec.Math.Leak.QPrfClaims
/-! The claims for the traced API with reductions on lists (Spec/Leak/QExtraRed.lean). -/
open Aeneas Aeneas.Std sylvanite_core ENNReal
namespace Sylvanite.Impl.Code
open Final Bridge Leak Nizk Quantum Scheme Seeding QPrf
variable [Leak.Dict] {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {cl : ClientCfg P K} {k : KeyCfg P} (D : Data C (proofs C.hashes cl k)) (cx : params_ctx.Ctx)
  (lo hi c : ℕ) (n : Numbers) (M : Reg Final.Bytes) (s : Count → ℕ) (U : Thin C (proofs C.hashes cl k))

/-- Forging with all calls, and guessing under one key. -/
def QSeekT (κ₁ : (carve U.β U.E).dom M ↪ ℕ) (κ₂ : M.D ↪ ℕ)
    (omu : ℕ → (Qrom M).Adv Srv (Srv.Ans Shown) Forgery → U.Body M)
    (one : ℕ → ℕ → (Qrom M).Adv Pw (Pw.Ans Shown) Final.Bytes → U.Body M) : Prop := ∀ (m : Mode),
  let E := completeIn cx P lo hi c m
  let Γ := qtracedPlay D cx M m
  U.UnforgeableAllAt κ₁ κ₂ c Γ (D.specL.addLeak E) n s (Tell.srv.told E) omu ∧
  U.GuessingOneAt κ₁ κ₂ c Γ n s ((Tell.pw D.specL.nOut).told E) one

/-- Pseudorandomness and password guessing. -/
def QStopT (T : Setting C (proofs C.hashes cl k)) (π : (C.suite (proofs C.hashes cl k)).pk.Proof)
    (κ₁ : ∀ u, (regE T U.E (u + 1) M).D ↪ ℕ) (κ₂ : ∀ u, domO C (proofs C.hashes cl k) (u + 1) M ↪ ℕ)
    (J : Maker C (proofs C.hashes cl k))
    (prf : (Qrom M).Adv Srv (Srv.Ans Shown) Bool → RestS T M Bool)
    (pw : ℕ → (Qrom M).Adv Pw (Pw.Ans Shown) Final.Bytes → RestS T M Bool)
    (Y : ℕ → ℕ → QSim (RB Final.Bytes Block) (RB Final.Bytes Block) M Shown) : Prop := ∀ (m : Mode),
  let E := completeIn cx P lo hi c m
  let Γ := qtracedPlay D cx M m
  U.PseudorandomAt T π κ₁ κ₂ J c Γ (D.specL.addLeak E) n s (toldFirst E) prf (fun u V => (Y u V).addLeak E) ∧
  U.GuessingAt T π κ₁ κ₂ J c Γ n s ((Tell.pw D.specL.nOut).told E) pw

/-- The operations of the forgers of `QSecureT`. -/
def QBriskT (P : Params) (red : ℕ → (Qrom M).Adv Srv (Srv.Ans Shown) Forgery → U.Forger M) : Prop := ∀ (m : Mode),
  U.Brisk (·.told c) fun u A => red u (Tell.srv.told (completeIn cx P lo hi c m) A)

/-- The hash calls that the adversary that computes the traces adds to those of `A`. Its classical work
(it runs the verifier again after each answer, and the simulators on zeros) is not counted. -/
def QAddsT (P : Params) : Prop := ∀ (m : Mode), Telling (completeIn cx P lo hi c m) c M

end Sylvanite.Impl.Code
