import Faest.QProof.IcmForgeBase
import Faest.QProof.SufRes
/-! The adversary for A4, in the types of the game. -/
namespace Faest.QI.Forge
open Prog hiding pure bind
open Ctx
variable {C : Ctx} {d : Nat} {α : Type}

def sprBack (E : C.Ciph) : (q : SprQ (C.withE E)) → Prog C.SprSig ((C.withE E).SprSig.R q)
  | .ro q => ask (S := C.SprSig) (.ro q)
  | .new mu δ => ask (S := C.SprSig) (.new mu δ)

theorem back_ask (E : C.Ciph) (B : QProg (C.withE E).SprSig C.P.M d α) :
    (B.lift (sprBack E)).lift (C.sprAsk E) = B := by
  induction B with
  | pure a => rfl
  | unif j k ih => exact congrArg (QProg.unif j) (funext ih)
  | query q k ih => cases q <;> exact congrArg (QProg.query _) (funext ih)
  | gate U hU k ih => exact congrArg (QProg.gate U hU) ih
  | measure b k ih => exact congrArg (QProg.measure b) (funext ih)
  | qquery x put hk k ih => exact congrArg (QProg.qquery x _ _) ih

theorem spr_new {F : C.QFam d (Bits × Bits)} {q qs} (hF : ∀ sel pk, C.QBnd (F sel pk) q qs) :
    (C.qSprAdv F).AtMost C.isSprNew (fun _ => false) qs := by
  have := sr_gen (F := F) (p' := C.isSprNew) (P := fun _ => false) (n20 := 0) (b0 := 1) (b := 0) (n4 := 0) (n := 0)
    (fun _ => rfl) (fun _ => pFalse _ _) (fun _ => pFalse _ _) (fun _ _ => by split <;> omega)
    (fun _ _ _ _ _ _ _ => pFalse _ _) (p₁ := fun _ => false) (fun _ => rfl)
    (fun _ _ => QProg.atMost_false _ _) fun sel pk => (hF sel pk).2
  simpa using this

theorem spr_adv {F : (E : C.Ciph) → (C.withE E).QFam d (Bits × Bits)} {q qs}
    (hF : ∀ E sel pk, (C.withE E).QBnd (F E sel pk) q qs) :
    ∃ B : C.Ciph → QProg C.SprSig C.P.M d (SprCall C × (Nat × Nat) × C.Key),
      (∀ E, (B E).AtMost C.isSprNew (fun _ => false) qs) ∧
      C.qsprIdeal B = icm fun E => (C.withE E).advQSPR ((C.withE E).qSprAdv (F E)) := by
  refine ⟨fun E => (((C.withE E).qSprAdv (F E)).lift (sprBack E)).bind fun r =>
    .pure (⟨r.1.1, r.1.2, r.1.3, r.1.4⟩, r.2), fun E => QProg.AtMost.map (QProg.AtMost.lift (fun x => ?_) (spr_new (hF E))) _, ?_⟩
  · cases x <;> exact atMost_ask (S := C.SprSig) _
  · refine congrArg icm (funext fun E => congrArg _ ?_)
    rw [QProg.lift_bind, QProg.bind_assoc, back_ask]
    exact QProg.bind_pure _

end Faest.QI.Forge
