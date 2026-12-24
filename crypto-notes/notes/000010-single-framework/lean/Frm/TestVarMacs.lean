import Frm.TestBox
import Frm.ArrFull
import Frm.ArrInst
/-! Tests of the numbers that a configuration gives to the layer for openings under MACs, and of its error. -/
namespace Frm.Test.Macs
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Arr

abbrev one : Arr := ⟨⟨false, false, false, false, false, false⟩, .echo, .macs 1 2, 1, 1, 0, 1, 0, 1, false⟩
/-- The one party is corrupt. -/
def world : World one := ⟨[0], [], Nat.le_refl 1, Nat.le_refl 0⟩
/-- Keys with lam coordinates have the value lam. -/
def env : Env one Int Int Int :=
  ⟨fun _ => 1, fun _ => 1, fun _ => rfl, fun _ _ h => absurd (Subsingleton.elim _ _) h, fun lam => .pure fun _ _ _ => lam, fun _ => 0, .zero, .zero,
    nofun, nofun⟩
noncomputable abbrev src : Src (Fin 1) Unit Int (Std.SA (Fin 1)) (Unit ⊕ Bool) := Std.stdSrc (.pure 5) (fun _ => ()) .pure (fun _ => ()) 0
noncomputable abbrev layer : Layer one Unit Unit Unit Int Int (Std.SA (Fin 1)) (Unit ⊕ Bool) :=
  macsF one world env src (Dl.stdBorn _ _ _ _ _) [0] 1 2
abbrev Call := Mac.EA (Fin 1) (Fin 1) (Lab Unit Unit) Int Int ((Nat × Fin 1) ⊕ Std.SA (Fin 1))
abbrev Answer := Mac.EC (Fin 1) (Fin 1) (Lab Unit Unit) Int Int (Mac.Peek (Fin 1) (Fin 1) Int Int ⊕ Unit ⊕ Bool)
def list : Call := .inl (0, ⟨((), (), 1), [], [], fun _ => 0⟩, fun _ _ => 0, fun _ _ _ => 0)
def calls {H B : Type} : List ((H ⊕ Call) × Option (B ⊕ Answer)) :=
  [adv (.inr (.inl (.inl (0, 0)))) (.inr (.inl (.inl (some (fun _ _ => 1, none))))), adv list (.inl false), adv list (.inl false), stops list]

/-- With one coordinate and two deliveries, the corrupt party sees keys for one coordinate, and the third delivery stops the layer
and its simulator. -/
theorem cap_and_keys : Says layer.R calls ∧ Says (layer.σ.on ((box (Arr.par one world Int (Big one))).on src)) calls := by
  constructor <;> steps [layer, macsF, calls, list, Simu.on, Simu.comp, Simu.left, Simu.right, Mac.engine, Mac.parties, Mac.dealer, Mac.dealerAt,
    Mac.oA, Mac.dealSim, Mac.dealSimAt, Mac.oS, Lss.drawStep, src, Prog.fail, Mac.sim, Mac.step, Lss.tags, box, Std.stdSrc, Arr.par, cor, world, env]

def idle : Prg (Fin 1) Unit Unit Unit Int Int Unit Unit := ⟨true, fun _ => [], fun _ _ => none, fun _ _ _ _ => .ret none, 0⟩
noncomputable abbrev system := Dl.macsDealt (a := one) world env src (Dl.stdBorn _ _ _ _ _) idle [()] [0] 1 2
def below {H B N D : Type} : List ((H ⊕ N ⊕ Call ⊕ Unit) × Option (B ⊕ D ⊕ Answer ⊕ Unit)) :=
  [adv (.inr (.inl (.inr (.inl (.inl (0, 0)))))) (.inr (.inl (.inr (.inl (.inl (some (fun _ _ => 1, none))))))),
   adv (.inr (.inl list)) (.inr (.inl (.inl false))), adv (.inr (.inl list)) (.inr (.inl (.inl false))), stops (.inr (.inl list))]

/-- The same holds below the parties of a program, and for the simulator on the ideal execution. -/
theorem cap_below : Says system.R below ∧ Says (system.σ.on (ideal idle (Arr.pol one world) 0 [()] src)) below := by
  constructor <;> steps [system, Dl.macsDealt, formOn, scheme, run, ideal, exec, oracle, simRun, below, list, Simu.on, Simu.comp, Simu.left,
    Simu.right, Mac.engine, Mac.parties, Mac.dealer, Mac.dealerAt, Mac.oA, Mac.dealSim, Mac.dealSimAt, Mac.oS, Lss.drawStep, src, Prog.fail,
    Mac.sim, Mac.step, Lss.tags, Std.stdSrc, Arr.par, cor, world, env]

/-- Each read succeeds from the start, so that no dealer of the second clause exists. -/
def early : Src (Fin 1) Unit Int Unit Unit := ⟨Unit, .pure (), fun _ _ => .pure (some ((), 5), ()), fun _ _ => .pure ((), ())⟩
abbrev tagged : Arr := { one with eng := .tags }

/-- An error of 1 is always met and a negative one never. -/
theorem errors :
    let G (ε : Rat) := Arr.Gives tagged nofun ⟨[0], [], Nat.le_refl 1, Nat.le_refl 0⟩ { env with mac := nofun, flat := nofun } idle [()] early ε
      (Simu.id _ _) (ideal idle ⟨fun _ => true, fun _ => True⟩ 0 [()] early)
    G 1 ∧ ¬ G (-1) := by
  have t {α : Type} : Test fun _ : α => 0 := fun _ => ⟨Rat.le_refl, zero_le_one'⟩
  have c {α : Type} {P Q : Dist α} {δ : Rat} (h : 0 ≤ δ) : Close (δ + 1) P Q := fun g k => by
    have := P.E_test_le_one k; have := Q.E_nonneg fun x => (k x).1; grind
  refine ⟨⟨fun _ _ _ _ δ h _ _ => c ?_, fun _ _ _ _ _ _ _ => c Rat.le_refl⟩, fun h => ?_⟩
  · simpa [E_zero, err] using h Unit (.ret ()) _ t
  · exact absurd (h.1 _ _ _ _ 0 (Realizes.refl _) Unit (.ret ()) _ t) (by simp only [E_zero, err]; decide +kernel)

end Frm.Test.Macs
