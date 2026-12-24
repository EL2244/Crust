import Model.S2.Stmt
import Model.QT.Sim
namespace E2E.S2.Sim
open MM Fields Classical Skel Skel.Q Skel.Dist Skel.Prog E2E.RO E2E.QM E2E.QT
variable {K : Kem1}

section
variable [Tb K] {R : HReg} (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (named : Bool) {α : Type}
def prjS : TR.SA K → Option Y | .ans (.y y) _ => some y | _ => none
def injS (x : Bytes) : TR.SQ K := .idl [] (.hash x)
noncomputable def run (A : QRAdv R K α) (E : Env) :=
  ((A E).via (TR.sstep cd U cap E c.np c.nk c.cm named) (fun _ => []) ({}, ({}, {}))).via TR.implS (fun _ => []) ([], [])
theorem sstep_passes (E : Env) (z : TR.Sh K × TR.SB K) :
    Passes RCmd.hash prjR injS prjS (TR.sstep cd U cap E c.np c.nk c.cm named) z :=
  ⟨fun a => (prjS a).map .y, fun a => by
      cases a with
      | ans a r => cases a <;> rfl
      | _ => rfl, fun x =>
    congrArg (Prog.ask (injS x)) (funext fun a => by
      cases a with
      | ans a r => cases a <;> first | rfl | exact fail_eq _ _
      | _ => exact fail_eq _ _)⟩
theorem lift_implS (g : Table (TR.GK K) Big × List (TR.GK K)) (P : Prog Bytes Y α) :
    PEq ((liftG injS prjS P).via TR.implS g) ((liftC P).map fun x => (x, g)) := by
  induction P with
  | ret x => exact fun _ _ _ _ => rfl
  | coin d k ih =>
    intro σ st s f
    exact (E_bind _ _ _).trans ((E_congr _ fun b => ih b σ st s f).trans (E_bind _ _ _).symm)
  | ask x k ih =>
    intro σ st s f
    rw [liftC]
    refine ((E_bind _ _ _).trans (E_pure _ _)).trans ((E_bind _ _ _).trans ((E_congr _ fun r => ?_).trans (E_bind _ _ _).symm))
    obtain ⟨a, s'⟩ := r
    cases a with
    | y y => exact ih y σ st s' f
    | _ => exact (E_bind _ _ _).trans ((E_zero_dist _).trans ((E_bind _ _ _).trans (E_zero_dist _)).symm)
theorem run_den (A : QRAdv R K α) (E : Env) :
    PEq ((TR.simRun K cd U cap c.np c.nk c.cm named A.den E).via TR.implS ([], [])) ((run cd U cap c named A E).den liftC) := by
  unfold TR.simRun run QRAdv.den
  rw [den_via isLift_R (isLift_G injS prjS) (sstep_passes cd U cap c named E _)]
  unfold QP.den
  rw [pvia_bind]
  intro σ st s g
  rw [((lift_implS _ _).bind _) σ st s g, Prog.map, pbind_assoc]
  exact congrArg (fun T : Prog Cmd Ans _ => (T.run st s).E g) (congrArg _ (funext fun h => (QP.born_via h _ _ _ _).symm))
end

end E2E.S2.Sim

namespace E2E.S2
open MM Fields Classical Skel Skel.Q E2E.RO E2E.QM E2E.QT E2E.S2.Sim
theorem hopSimQ (K : Kem1) : StmtSimQ K := fun R cd U cap c g named _ A fin =>
  letI : Tb K := ⟨g⟩
  play_congr _ cap false (fun E => by
    show PEq _ (QP.den liftC (QP.map _ _))
    rw [den_map]; exact (run_den cd U cap c named (A.on g) E).bind _) fin eng
end E2E.S2
