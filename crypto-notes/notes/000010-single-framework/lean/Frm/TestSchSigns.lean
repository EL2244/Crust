import Frm.TestLive
import Frm.InvSigns
/-! Tests of the statements that sessions of a class with an inversion give valid signatures on the standard source. -/
namespace Frm.Test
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

/-- On the standard source the statement fails for a verifier that expects another public key or no delivered value. -/
theorem signsStd_fails : ¬ opensOne.SignsStd (·.1) (countVf 4 0) List.length (1 / 2) ∧
    ¬ opensOne.SignsStd (·.1 + 1) (countVf 4 1) List.length (1 / 2) := by
  constructor <;> intro h <;>
    have := h Unit _ _ ⟨fun _ => false, fun _ => True⟩ (fun _ => True) [()] trivial trivial (by decide) ⟨(), by decide, rfl⟩ [()] nofun 1 0
      (by decide) () 0 _ _ (Realizes.refl _) <;> revert this <;>
    unfolds [Ev.pr, Simu.absorb, Simu.left, Simu.right, Simu.id, honestRun, setup, session, rounds, each, deliver, layer, act, viaHash, List.find?,
      Res.sys, Proto.on, Res.par, scheme, run, party, infos, opn, advance, vbox, Ad.All, box, readAll, oracle, read1, lazy, look, E_one, Cache.keep,
      Cache.val, Prg.name, Approved, HP.prog, BSt.Asked, Ev.linBox, Cls.std, Cls.prg, Cls.stdSrc, Std.stdSrc, mkSlot, opensOne, check, countVf, lin0, lin1]
  all_goals decide +kernel

/-- The statement for both sources fails if it fails on the standard source, and it holds for every verifier with probability 0. -/
theorem signs_sides : ¬ opensOne.Signs (·.1 + 1) (countVf 4 1) List.length (1 / 2) ∧ opensOne.Signs (·.1) (countVf 4 0) List.length 0 := by
  have z : ∀ {H B A C : Type} {R R' : Res H B A C} {δ p : Rat}, Le δ R R' → 0 ≤ p → 0 ≤ p + δ := fun {_ _ _ _ R R' δ p} h hp => by
    have := h _ (.ret ()) (fun _ => 0) fun _ => ⟨Rat.le_refl, (by decide : (0 : Rat) ≤ 1)⟩
    simp only [E_zero] at this; grind
  exact ⟨fun h => signsStd_fails.2 h.1,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c => z c (E_nonneg _ fun _ => ind_nonneg _),
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c => z c (E_nonneg _ fun _ => ind_nonneg _)⟩

/-- The set-up names the whole set W and serves the parties V only. The check refuses a run without a key or without an echo. -/
theorem setup_check :
    ((setupSrc [3] [3, 9] 1).run (fun (s : List (SA Nat)) q => .pure ((.bit true : SC Nat Nat), s ++ [q])) []).atoms.map (·.1.2) =
      [[.pub, .give 3, .new 1 [3, 9], .hand 1 3]] ∧
    ((setup [3] [3, 9] (some 1)).run (fun (s : List (Std.SA Nat)) q => .pure ((), s ++ [q])) []).atoms.map (·.1.2) =
      [[.pub, .give 3, .new 1 [3, 9], .hand 1 3]] ∧
    check (O := Nat) (countVf 4 0 Nat) List.length () (.inr true) [[]] = .ret false ∧
    check (O := Nat) (countVf 4 0 Nat) List.length () (.inl (.key 4)) [] = .ret false ∧
    check (countVf 4 1 Nat) List.length () (.inl (.key 4)) [[some 0], [some 1, none], [none, some 2]] = .ret true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end Frm.Test
