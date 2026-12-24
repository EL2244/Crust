import Frm.TestLive
import Frm.InvSigns
/-! Tests of the statements that sessions of a class with an inversion give valid signatures on slots drawn at the outset. -/
namespace Frm.Test.Outset
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Arith Frm.Inv Frm.Live Frm.Ad

/-- The key is 3 with public key 4, and a session opens the first place of the slot. -/
def opensOne : Cls (Zp 7) (Zp 7) Unit Unit (V (Zp 7)) (W (Zp 7) (Zp 7)) Unit Unit :=
  ⟨.pure 3, (· + 1), (·, 0, 0, 0), fun _ => .pure ((), 2, 0, 0, 0), (), z4, (0, 0, 0), id,
    fun _ _ _ _ vs => match vs with | [] => some (form (1, 0, 0, 0) z4 z4 0) | _ => none, 1, fun _ _ _ _ vs h => by match vs, h with | _ :: _, _ => rfl⟩
/-- It accepts under the public key y if n values were delivered. -/
def countVf (y : Zp 7) (n : Nat) (Pt : Type) : Pub Pt (Zp 7) Unit → Unit → Nat → Prog Unit Unit Bool
  | .key y', _, o => .ret (y' == y && o == n)
  | _, _, _ => .ret false

private theorem lin0 : Lin (Zp 7) [] fun _ : Nat → V (Zp 7) => ((0, 0, 0) : W (Zp 7) (Zp 7)) :=
  ⟨fun _ _ r => ((Mod.zero_add (K := Zp 7) (0 : W (Zp 7) (Zp 7))).symm.trans (congrArg _ (Lss.smul_zero r).symm)), fun _ _ _ => rfl⟩
private theorem lin1 : Lin (Zp 7) [0, 1] fun v : Nat → V (Zp 7) => form (1, 0, 0, 0) (0, 0, 0, 0) (0, 0, 0, 0) (0 : Zp 7) (v 0) (v 1) := form_lin _ _ _ _ 0

/-- The statement fails for a verifier that expects another public key or no delivered value. -/
theorem signsSrc_fails : ¬ opensOne.SignsSrc (countVf 4 0) (fun _ => List.length) (1 / 2) ∧
    ¬ opensOne.SignsSrc (countVf 5 1) (fun _ => List.length) (1 / 2) := by
  constructor <;> intro h <;>
    have := h Unit _ _ ⟨fun _ => false, fun _ => True⟩ (fun _ => True) [()] trivial trivial (by decide) ⟨(), by decide, rfl⟩ [()] nofun 1 0
      (by decide) () 0 _ _ (Realizes.refl _) <;> revert this <;>
    unfolds [Ev.pr, Simu.absorb, Simu.left, Simu.right, Simu.id, honestRun, setupSrc, session, rounds, each, deliver, layer, act, viaHash, List.find?,
      Res.sys, Proto.on, Res.par, scheme, run, party, infos, opn, advance, vbox, Ad.All, box, readAll, oracle, read1, lazy, look, E_one, Cache.keep,
      Cache.val, Prg.name, Approved, HP.prog, BSt.Asked, Ev.linBox, Cls.prg, Cls.src, Cls.slots, Inv.ans, prodF, List.range, List.range.loop, setAt,
      opensOne, checkSrc, countVf, lin0, lin1]
  all_goals decide +kernel

/-- The statement for both sources fails if it fails on this one, here with a standard source that shows the key that the verifier expects. -/
theorem signs_needs_src : ¬ opensOne.Signs (·.1 + 1) (countVf 5 1) List.length (1 / 2) := fun h => signsSrc_fails.2 h.2

end Frm.Test.Outset
