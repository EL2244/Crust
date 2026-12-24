import Sylvanite.Proof.Impl.ReduceOmuBase
import Sylvanite.Proof.Impl.ReduceOmuWithin
/-!
The machines of Spec/Cost/Claims.lean draw only uniform words if the forger does, each after a tick (`machines_fair`).
For a forger within its `Limits` they run within the claimed cost, if it covers the sum of the two parts
(`machines_cheap`).
-/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce ENNReal

namespace Sylvanite.Impl
open Params Cost Nizk Consts Seeding Final

theorem machines_fair {Z : Suite} {Lk} {M : Machines Z Lk} {A : Forger Z} (hA : ∀ pk, Words isTick (A pk)) : M.Fair A :=
  ⟨fun _ _ _ => omuMachine_words _ _ _ _ _ _ hA, fun _ _ _ => omuMachine_words _ _ _ _ _ _ hA,
    omuMachine_words _ _ _ _ _ _ hA⟩

variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P} {e : ℕ} [NeZero e] {b₀ : ZMod P.q}
  [Fact (Irreducible (Polynomial.X ^ e - Polynomial.C b₀))] [Fintype (Kx e b₀)]
  {c : ClientCfg P (Kx e b₀)} {kc : KeyCfg P} {wf : Ctx.WF cx C} {h : C.Fits} {f : ProofFits c kc}
  {F : Links wf h f} {nc : Usize} {cs : Array U64 nc} {bits : U32} {A : Forger (C.full c kc)} {t qH qE qV l : ℕ}
  (hC : CodeOk F cs bits omuBudget) {Lk} {M : Machines (C.full c kc) Lk} (hM : Named cx M cs bits)
  (hA : Limits (S := C.full c kc) encD A t qH qE qV l)
include hC hM hA

theorem machines_cheap (hc : frontCost (2 ^ 20) (2 ^ 23) (2 ^ 33) (2 ^ 40) (2 ^ 33) (2 ^ 39) +
      backCost P omuBudget (pubCoins C c kc cs) t qH qE qV l ≤
      t + 2 ^ 58 + 2 ^ 13 * l + 2 ^ 17 * qH + 2 ^ 39 * qE + 2 ^ 33 * qV) :
    M.Run A (t + 2 ^ 58 + 2 ^ 13 * l + 2 ^ 17 * qH + 2 ^ 39 * qE + 2 ^ 33 * qV) qE qV := by
  obtain ⟨r1, r2, r3, r4⟩ := machines_run hM (hC.sized hA)
  exact ⟨fun i x y => (r1 i x y).mono hc fun _ h => h, fun i x y => (r2 i x y).mono hc fun _ h => h,
    r3.mono hc fun _ h => h, r4⟩

end Sylvanite.Impl
