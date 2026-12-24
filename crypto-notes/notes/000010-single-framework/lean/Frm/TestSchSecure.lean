import Frm.TestStd
import Frm.InvStd
import Frm.InvVer
/-! Tests of the statements that a class with an inversion is secure on all layers and simulatable on the standard source. -/
namespace Frm.Test
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Inv

private theorem test_ind {α : Type} (f : α → Bool) : Test fun a => ind (f a) := fun _ => ⟨ind_nonneg _, ind_le_one _⟩
/-- The key comes from gen and is public, and a session opens 7. -/
def opensSeven (gen : Dist Nat) : Cls Nat Nat Unit Nat Nat Nat Unit Unit :=
  ⟨gen, id, id, fun _ => .pure ((), 0), (), 0, 0, fun _ => (), fun _ _ _ _ vs => match vs with | [] => some fun _ _ => 7 | _ => none, 1,
    fun _ _ _ _ vs h => by match vs, h with | _ :: _, _ => rfl⟩
def faking (gen : Dist Nat) (fake : Nat → Dist (List Nat)) : Plain (opensSeven gen) Unit := ⟨fun _ _ _ => .pure (), fun y _ _ _ => fake y⟩

/-- The statement fails if the simulated value is wrong for one of two keys, or if the source shows another public key than the algorithm. -/
theorem onStd_fails : ¬ OnStd (faking (unif [5, 6]) fun y => .pure [y + 2]) id (1 / 2) ∧ ¬ OnStd (faking (.pure 5) fun _ => .pure [7]) (· + 1) 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (h Unit ⟨fun _ => false, fun _ => True⟩ 1 [()] nofun).1.slot 6 0 0 [] 0 [] ⟨1 / 2, by decide +kernel⟩ rfl _ (test_ind (·.1 == [7]))
    revert this
    unfolds [Std.trace, Std.hbind, Std.two, HP.prog, Cls.std, Cls.prg, mkSlot, Alg.stored, Plain.alg, Plain.sim, faking, opensSeven, lazy, look, E_one]
    decide +kernel
  · have := (h Unit ⟨fun _ => false, fun _ => True⟩ 0 [()] nofun).2 _ (call (.inr (.inr (.inl .pub)))) _
      (test_ind fun a => a matches .inr (.inr (.inl (.inl (.key 6)))))
    revert this
    unfolds [Res.sys, Proto.on, Res.par, Simu.on, ideal, oracle, Cls.stdSrc, Std.stdSrc, Std.simStd, Std.simS, Std.getPub, Alg.res, Plain.alg, faking,
      opensSeven]

/-- The bound holds for a verifier that accepts nothing, at each error from 0 on. -/
theorem secure_holds (ε : Rat) (hε : 0 ≤ ε) : (faking (.pure 5) fun _ => .zero).Secure (fun _ _ _ _ => .ret false) ε := by
  intro Pt A C P n uY Q _ _ _ δ R σ h T
  have hδ := h _ (.ret ()) (fun _ => 0) fun _ => ⟨Rat.le_refl, (by decide : (0 : Rat) ≤ 1)⟩
  have hn := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hε
  have sum : ∀ a b : Rat, a = 0 → 0 ≤ b → a ≤ b + (δ + n * ε) := fun a b _ _ => by simp only [E_zero] at hδ; grind
  refine sum _ _ ?_ (E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _)
  simp only [forge, game, Pr, E_out, E_run_bind, Prog.run, E_bind]
  refine (E_congr _ fun _ => (E_congr _ fun _ => (E_congr _ fun r => ?_).trans (E_zero _)).trans (E_zero _)).trans (E_zero _)
  split
  · split <;> unfolds [viaHash]
  · unfolds []

/-- It fails for a verifier that accepts all if the opened values cannot be made from the output, as the reduction then stops in the
first session. -/
theorem secure_fails : ¬ (faking (.pure 5) fun _ => .zero).Secure (fun _ _ _ _ => .ret true) (1 / 2) := by
  intro h
  have := h Unit _ _ ⟨fun _ => false, (· = [()])⟩ 1 [()] ⟨fun _ => false, fun _ => True, Rd, 0⟩ rfl (fun _ _ h => h) rfl 0 _ _ (Realizes.refl _)
    ((script [.inr (.inr (.inl (.inr (.give ())))), .inr (.inr (.inl (.inr (.new 0 [()])))), .inr (.inr (.inl (.inr (.hand 0 ())))),
      .inl (.approve ((), 8, none)), .inr (.inl ((), .begin 0 8)), .inr (.inr (.inl (.inl (.allow () ⟨(0, 8, 0), [()], [], fun _ => 0⟩)))),
      .inr (.inl ((), .next 0 8))]).map fun _ => ((), 9, ()))
  revert this
  unfolds [forge, game, note, viaHash, cma, Ev.toCma, Ev.toImpl, Simu.absorb, Simu.comp, Simu.left, Simu.right, Simu.id, simRun, impl, value, logged, hold,
    holdAll, SBox.Asked, simA, Mir.Ready, Plain.simB, Plain.alg, Res.sys, Proto.on, Res.par, scheme, run, party, infos, opn, advance, box, readAll,
    oracle, read1, lazy, look, E_one, Cache.keep, Cache.val, Prg.name, HP.prog, BSt.Asked, Cls.prg, Cls.src, Cls.slots, ans, prodF, List.range,
    List.range.loop, setAt, faking, opensSeven, Rd, Pol.Signed, Pol.Gate, Approved]
  decide +kernel

end Frm.Test
