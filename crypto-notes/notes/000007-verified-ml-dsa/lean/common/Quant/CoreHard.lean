import Orc.GenBaseA
import Quant.Fresh
import Quant.Hide
import Quant.CoreProg
import Quant.SubstDef
import Basic.Numbers
import Problems.Polys
import Problems.Filter.Block
/-! The meaning of the reductions and of their solvers as values, with lemmas on spare and via. -/
namespace MlDsa.Quant
open Skel Skel.Q Skel.Dist Skel.Prog Num Classical
open Problems (Y Env Rho Mat Sb Sol Key envLaw xaLaw matLaw flatT unifT advMLWE succSTM sysH verifyProg sigW1 bytesOf)
set_option exponentiation.threshold 7000

namespace Hard
theorem full : Full (FinSum.univ Y) := ⟨FinSum.nodup_univ, FinSum.mem_univ⟩
theorem den_dist (B : QRed) [i : DecidableEq B.X] (M t) : (B.den.dist M t).Pr id = val (FinSum.univ Y) [] (B.dist M t) := by
  obtain rfl : i = fun a b => propDecidable (a = b) := Subsingleton.elim _ _
  simp only [QRed.den, Prog.out, Dist.Pr, E_map, E_bind, E_pure, val, id]

theorem spare_run {X α : Type} [j : DecidableEq Bytes] {inH : X → Option Bytes} {hp : Bytes → X} (h1 : ∀ x, inH (hp x) = some x)
    (h2 : ∀ p x, inH p = some x → p = hp x) (g : α → Rat) (U : Prog X Y α) (τ τ₂ : Table X Y) (τ₁ : Table Bytes Y)
    (a : ∀ x, look τ (hp x) = look τ₁ x) (b : ∀ p, inH p = none → look τ p = look τ₂ p) :
    ((U.via (spare inH) τ₂).run (lazy (FinSum.univ Y)) τ₁).E (fun r => g r.1.1) = (U.run (lazy (FinSum.univ Y)) τ).E fun r => g r.1 := by
  induction U generalizing τ τ₁ τ₂ with
  | ret _ => simp only [via, run, E_pure]
  | coin d k ih => simp only [via, run, E_bind]; exact E_congr _ fun c => ih c τ τ₂ τ₁ a b
  | ask p k ih =>
    simp only [via, spare, run, E_bind]
    cases e : inH p with
    | some x =>
      obtain rfl := h2 p x e
      simp only [Prog.bind, run, E_bind]
      cases l : look τ₁ x with
      | some y => rw [E_lazy_some l, E_lazy_some ((a x).trans l)]; exact ih y τ τ₂ τ₁ a b
      | none =>
        rw [E_lazy_none l, E_lazy_none ((a x).trans l)]
        refine E_congr _ fun y => ih y _ _ _ (fun z => ?_) fun p hp' => ?_
        · by_cases c : x = z
          · subst c; simp only [look, if_true]
          · have c' : ¬ hp x = hp z := fun e => c (Option.some.inj ((h1 x).symm.trans (e ▸ h1 z)))
            simp only [look, if_neg c, if_neg c', a]
        · have c : ¬ hp x = p := fun e => by rw [← e, h1] at hp'; cases hp'
          simp only [look, if_neg c, b p hp']
    | none =>
      simp only [Prog.bind, run, E_bind]
      cases l : look τ₂ p with
      | some y => rw [E_lazy_some l, E_lazy_some ((b p e).trans l)]; exact ih y τ τ₂ τ₁ a b
      | none =>
        rw [E_lazy_none l, E_lazy_none ((b p e).trans l)]
        refine E_congr _ fun y => ih y _ _ _ (fun z => ?_) fun p' hp' => ?_
        · have c : ¬ p = hp z := fun e' => by rw [e', h1] at e; cases e
          simp only [look, if_neg c, a]
        · simp only [look, b p' hp']
theorem spare_mapQ {X α : Type} {inH : X → Option Bytes} {hp : Bytes → X} (h1 : ∀ x, inH (hp x) = some x) (U : Prog Bytes Y α)
    (τ : Table X Y) : (U.mapQ hp).via (spare inH) τ = U.map (·, τ) := by
  induction U with
  | ret _ => rfl
  | ask x k ih =>
    simp only [mapQ, via, spare, h1]
    exact congrArg (Prog.ask x) (funext ih)
  | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
theorem via_bind {C B Q A α β τ : Type} (st : τ → C → Prog Q A (B × τ)) (T : Prog C B α) (k : α → Prog C B β) (t : τ) :
    (T.bind k).via st t = (T.via st t).bind fun r => (k r.1).via st r.2 := by
  induction T generalizing t with
  | ret a => rfl
  | ask q k ih => simp only [Prog.bind, via, Orc.bind_bind, ih]
  | coin d k ih => simp only [Prog.bind, via, ih]
theorem den_solve (B : QRed) [i : DecidableEq B.X] {hp : Bytes → B.X} (h1 : ∀ x, B.inH (hp x) = some x)
    (h2 : ∀ p x, B.inH p = some x → p = hp x) (fin : Sol → Prog Bytes Y Bool) (sb M t) :
    (((B.den.solve sb M t).bind fin).out sysH).Pr id =
      val (FinSum.univ Y) [] ((B.solve sb M t).bind fun x => .ofProg ((fin x).mapQ hp)) := by
  obtain rfl : i = fun a b => propDecidable (a = b) := Subsingleton.elim _ _
  unfold val Dist.Pr
  rw [QP.den_bind_ofProg, ← spare_run h1 h2 ind _ [] [] [] (fun _ => rfl) (fun _ _ => rfl), via_bind]
  simp only [spare_mapQ h1, QRed.den, Prog.out, sysH, E_map, E_bind, E_pure, E_run_bind, E_run_map, id]

end Hard
end MlDsa.Quant
