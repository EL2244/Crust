import Faest.QProof.QSanityExt
import Faest.QProof.Run
/-! The quantum PRP game extends the classical one. -/
namespace Faest
open Prog hiding pure bind
open Ctx

theorem qPrpExtends : QPrpExtends := fun C η B => by
  have e : ∀ p : Prog Sig.empty Bool, probROM (p.embed : Prog C.O Bool) = p.prob := fun p => by
    rw [probROM_eq, wp_embed, prob_eq]
  have r : C.qPrpReal (d := 1) (.ofProg (B.lift (S := PrpSig) fun x => ask (S := C.QPrpSig) (.prp x))) = C.prpReal B := by
    unfold Ctx.qPrpReal Ctx.prpReal
    simp only [QProg.lift_ofProg, ext_ofProg_bind, probQROM_ofProg, ← e, Prog.embed, lift_lift]
    refine congrArg probROM (Eq.symm ((lift_bind (S := Sig.empty) _ _ _).trans (congrArg _ (funext fun k => ?_))))
    exact lift_lift (S := PrpSig) (S' := Sig.empty) _ _ B
  have i : C.qPrpIdeal (d := 1) (.ofProg (B.lift (S := PrpSig) fun x => ask (S := C.QPrpSig) (.prp x))) = prpIdeal B := by
    unfold Ctx.qPrpIdeal prpIdeal
    rw [QProg.simulate_ofProg, ← e, ← probQROM_ofProg, simulate_lift]
    refine congrArg probQROM ((ext_ofProg_bind _ fun r : Bool × List (Block × Block) => .pure r.1).trans (congrArg _ (Eq.symm ?_)))
    refine (lift_bind (S := Sig.empty) _ _ _).trans ?_
    refine (congrArg (fun p => Prog.bind p _) (lift_simulate (S := PrpSig) (S' := Sig.empty) lazyPerm _ B [])).trans ?_
    refine congrArg (fun h => (simulate (S := PrpSig) h B []).bind _) (funext fun x => funext fun t => ?_)
    exact (simulate_ask (S := C.QPrpSig) C.qPrpIdealOracle (.prp x) t).symm
  rw [Ctx.advQPRP, Ctx.advPRP, r, i]

end Faest
