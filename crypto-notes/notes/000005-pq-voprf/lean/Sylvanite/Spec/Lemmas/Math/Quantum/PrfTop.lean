import Sylvanite.Spec.Math.Quantum.PrfTrans
import Sylvanite.Spec.Math.Quantum.PrfSimDefs
import Sylvanite.Spec.Math.Quantum.ExtPhys
/-!
The physical extractor as a transformer `physX` whose step is the extractor's step; lifted computations satisfy
`Commutes`, and simulation by a `Local` preserves it.
-/
open ENNReal Matrix
namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Model Function Bridge
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {u : ℕ}
variable (X : QExtractor C N u) (M : Reg (TQ C N))
variable {M}
variable {X}
variable (X)
section
variable {X} (hX : X.Physical)
/-- The extractor as a transformer. -/
noncomputable def physX (ctx : ClSt (C.suite N).H → (C.suite N).P.FullKey) (M : Reg (QV C N)) : Phys (RV C N) (R₂ C N) M (VQ C N u)
    (VR C N u (Option (C.suite N).P.ClWit)) (Q₂ C N ⊕ PQ (C.suite N) u) (SumR (R₂ C N) (PR (C.suite N) u)) where
  Z := hX.Z M
  reg := X.reg M
  e := hX.e M
  z₀ := hX.z₀ M
  init_eq := hX.init_eq M
  σ := X.τ
  init := X.init
  query q t := Prod.snd <$> X.step ctx (.inl (.query q)) t
  call x := X.step ctx (.inr x)
  query_local q t K h := (hX.query ctx M q t K h).map _
  call_local x t K := hX.call ctx M x t K

theorem physX_step (ctx M) : (physX hX ctx M).step = X.step ctx := by
  funext x t
  rcases x with (I | q) | x
  · exact (hX.act ctx M I t).symm
  · exact (Functor.map_map _ _ _).trans (id_map _)
  · rfl

theorem liftR_local {Q Y α} {R : Q → Type} {RY : Y → Type} {M : Reg Q} (c : Comp Y RY α) (K) :
    Prog.Commutes (R := R) (M := M) K (liftR c) := by
  induction c with
  | pure a => exact .pure _
  | query q k ih => exact .call _ _ ih
  | sample p k ih => exact .sample p _ ih

theorem local_sim {Q Q₁ Q₂ α} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} [DecidableEq Q₁]
    [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)] (S : Local R R₁ R₂) {M : Reg Q} {K}
    {c : Quantum.Prog R M Q R α} (h : c.Commutes K) (L) :
    Prog.Commutes (M := S.reg M) K (c.sim S.step L) := by
  induction h generalizing L with
  | pure a => exact .pure _
  | sample p k _ ih => exact .sample p _ fun b => ih b L
  | call y k _ ih => exact (liftR_local _ _).bind fun o => ih _ _
  | op o k h _ ih =>
    refine Prog.Commutes.bind ?_ fun o => ih _ _
    cases o with
    | act I => exact (Prog.Commutes.askOp (M := S.reg M) (o := .act I) h).map _
    | query q => exact .sample _ _ fun o => (Prog.Commutes.askOp (o := .query (S.query q o.1))
        ⟨fun H => h.1 _, fun v w e => congrArg (Option.bind · _) (h.2 v w e)⟩).map _

end

end Sylvanite.Final.QPrf
