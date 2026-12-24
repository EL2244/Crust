import Frm.TestInv
import Frm.InvTwo
/-! Tests of a scheme with presignatures behind a class with an inversion: the condition and the simulator. -/
namespace Frm.Test
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Inv

private theorem test_ind {α : Type} (f : α → Bool) : Test fun a => ind (f a) := fun _ => ⟨ind_nonneg _, ind_le_one _⟩
private theorem supp_self {α : Type} (x : α) : (Dist.pure x).Supp x := ⟨1, List.mem_singleton.2 rfl, by decide +kernel⟩

/-- The scheme behind cls stores the key plus 1. A presignature has the public part 6 and the state 14, and fin outputs state plus H. -/
def twoCls : Pre.Two Nat (Pub Nat Nat Nat) Nat Nat Nat Nat Nat :=
  { gen := .pure 6, pub := fun x => .key (x + 99), pre := fun x => .pure (x, x + 8), fin := fun _ _ z m => .ask (m + 1) fun h => .ret (z + h) }
def behind (c : Nat) : Behind cls twoCls :=
  ⟨(· + 1), (· - 1), fun _ z => .pure (z.2 + 1), fun y s m o => .ask (m + 1) fun h => .ret [o - h + y + 11, o + y + s + m + 26 + c]⟩

/-- Over the resource with presignatures the simulator answers as the single-party game does. -/
theorem behind_run : Says (((behind 0).simu 2).on (Pre.preRes twoCls pol [7]))
    [adv .pub (.pk 105), hon (.key 3) (.key none), adv (.give 3) .unit, hon (.key 3) (.key (some (.key 105))), adv (.presign 1) (.sp 6),
     adv (.presign 1) (.sp 6), adv (.presign 2) (.sp 0), stops (.run 1 8), hon (.approve (3, 8, none)) .unit, hon (.approve (4, 8, none)) .unit,
     adv .appr (.appr [(4, 8, none), (3, 8, none)]), adv (.run 1 8) (.vals [130, 166]), stops (.run 1 8), adv (.run 0 8) (.vals [130, 166]),
     adv (.presign 0) (.sp 6), adv (.hash 1) (.y 7)] := by
  steps [Simu.on, Behind.simu, Inv.part, Pre.liftH, Pre.getPub, Pre.getAppr, Pre.preRes, behind, twoCls, cls, pol, lazy, look, E_one, Pol.Signed, Pol.Gate,
    Approved]

/-- Each clause of the condition on a scheme behind a class refuses a scheme that the others admit. The opened values are compared for
generated keys and possible presignatures only, up to the error. -/
theorem behind_sides :
    let L (F : Pre.Two Nat (Pub Nat Nat Nat) Nat Nat Nat Nat Nat) (c : Nat) : Behind cls F := ⟨(· + 1), (· - 1), (behind c).ext, (behind c).fake⟩
    let off (f : Nat → Nat → Bool) := { twoCls with fin := fun x p z m => if f x z then twoCls.fin x p z m else Prog.fail }
    ((L (off fun x z => x == 6 && z == 14) 0).Hides [7] 0 ∧ (behind 1).Hides [7] 1) ∧ ¬ (behind 1).Hides [7] (1 / 2) ∧
      ¬ ({ behind 0 with key := id } : Behind cls twoCls).Hides [7] 1 ∧ ¬ (L { twoCls with gen := .pure 5 } 0).Hides [7] 1 ∧
      ¬ (L { twoCls with pub := fun x => .key (min x 6 + 99) } 0).Hides [7] 1 ∧
      ¬ (L { twoCls with leaf := fun j x => x + j } 0).Hides [7] 1 ∧ ¬ (L { twoCls with pre := fun _ => .pure (6, 14) } 0).Hides [7] 1 := by
  have one_le : ∀ a : Rat, 0 ≤ a → 1 ≤ a + 1 := fun a h => by grind
  refine ⟨⟨⟨fun _ => rfl, fun G => ?_, fun k => congrArg Pub.key (by simp [cls]), fun j k G => ?_, fun j k z m τ hk hz G _ => ?_⟩,
    ⟨fun _ => rfl, fun G => ?_, fun k => congrArg Pub.key (by simp [cls, behind]), fun j k G => ?_, fun j k z m τ _ _ G hG => ?_⟩⟩,
    fun h => ?_, fun h => absurd (h.back 0) (by decide), fun h => absurd (h.gen fun x => ind (x == 5)) (by decide +kernel),
    fun h => (nomatch h.pub 6), fun h => absurd (h.slot 1 5 fun x => ind (x.1 == 6)) (by decide +kernel),
    fun h => absurd (h.slot 0 6 fun x => ind (x.1 == 6)) (by decide +kernel)⟩
  case refine_3 =>
    cases supp_pure hk; cases supp_pure hz
    cases e : @look _ _ (fun _ _ => Classical.propDecidable _) τ (m + 1) <;> unfolds [cls, twoCls, behind, Cls.go, lazy, look, e, E_one] <;>
      exact le_of_eq' (by congr 4; omega)
  case refine_6 => exact Rat.le_trans (E_le_const _ (by decide) fun r _ => (hG r).2) (one_le _ (E_nonneg _ fun r => (hG r).1))
  case refine_7 =>
    have := h.fin 0 5 _ 8 [] (supp_self _) (supp_self _) _ (test_ind (·.1 == [130, 166])); revert this
    unfolds [cls, twoCls, behind, Cls.go, lazy, look, E_one]; decide +kernel
  all_goals unfolds [cls, twoCls, behind]

end Frm.Test
