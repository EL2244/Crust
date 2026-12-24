import Frm.TestSchSigns
import Frm.TestSchPlain
import Frm.InvPick
/-! Tests of clauses in the statements on the inversion class: curves and configurations on the standard source. -/
namespace Frm.Test.SchClauses
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Arith Frm.Inv Frm.Arr

/-- The points (1, 1), (0, 1) and (1, 6) lie on y² = x³ − x + 1 over Z/7. Two points differ in a coordinate. -/
theorem curve_points : (∃ E : Curve F7 (Fin 4) 7, E.a = 6 ∧ E.b = 1 ∧ [1, 2, 3].map E.x = [1, 0, 1] ∧ [1, 2, 3].map E.y = [1, 1, 6]) ∧
    ¬ ∃ E : Curve F7 (Fin 3) 7, E.x 1 = E.x 2 ∧ E.y 1 = E.y 2 :=
  ⟨⟨⟨6, 1, fun R => if R = 2 then 0 else 1, fun R => if R = 3 then 6 else 1, by decide, by decide, (·.val), fun c => c.isLt, fun _ _ => Fin.ext⟩,
    rfl, rfl, rfl, rfl⟩, fun ⟨E, x, y⟩ => absurd (E.inj 1 2 (by decide) (by decide) x y) (by decide)⟩

/-- One honest party, with an echo and tags. -/
abbrev alone : Arr := ⟨⟨true, true, false, false, false, false⟩, .echo, .tags, 1, 1, 0, 0, 0, 1, false⟩
def world : World alone := ⟨[], [], Nat.le_refl 0, Nat.le_refl 0⟩
def env : Env alone F7 (V F7) (W F7 F7) :=
  ⟨fun _ => 1, fun _ => 1, fun _ => by decide, fun _ _ h => absurd (Subsingleton.elim _ _) h, fun _ => .zero, fun _ => 0, .zero, .zero, nofun, nofun⟩
/-- The simulated value is right for the key 5, and the simulator stops for any other key. -/
def right (gen : Dist F7) : Inv.Plain { opensOne with gen := gen } Unit :=
  ⟨fun _ _ _ => .pure (), fun y _ _ _ => if y = 6 then .pure [(2, 0, 0)] else .zero⟩
private theorem one {α : Type} : Test fun _ : α => (1 : Rat) := fun _ => ⟨zero_le_one', Rat.le_refl⟩

/-- With no slot there is no error, so the statement fails if the source shows another public key than the algorithm. -/
theorem gives_random : ¬ GivesStd (a := alone) nofun world 0 env (right (.pure 5)) (·.1 + 1) [()] 1 := by
  intro h
  have := h.1.1 _ _ _ _ 0 (Realizes.refl _) _ (call (.inr (.inr (.inl (.inr (.inl (.inr .pub)))))))
    (fun a => ind (match a with | .inr (.inr (.inl (.inr (.inl (.inr (.inl (.key y))))))) => y == 0 | _ => false)) fun _ => ⟨ind_nonneg _, ind_le_one _⟩
  revert this
  unfolds [build, opener, err, scheme, run, Lss.engine, Lss.parties, Lss.deal, Lss.tags, Lss.sim, Lss.step, simRun, Simu.comp, Simu.left, Simu.right, Simu.id,
    Res.sys, Proto.on, Res.par, Simu.on, oracle, Cls.stdSrc, Std.stdSrc, Std.simStd, Std.simS, Std.getPub, Alg.res, Plain.alg, right, opensOne]

private abbrev z : W F7 F7 := (0, 0, 0)
private theorem facts : cor alone world = (fun _ => false) ∧ Lin F7 [] (fun _ : Nat → V F7 => z) ∧
    Lin F7 [0, 1] (fun v : Nat → V F7 => form (1, 0, 0, 0) (0, 0, 0, 0) (0, 0, 0, 0) (0 : F7) (v 0) (v 1)) ∧
    (∀ i k : Fin 1, k ∈ Lss.Par.rows (Pt := Fin 1) (R := Fin 1) (sh alone world env) i) ∧
    (∀ i l S y, Lss.Par.ent (Pt := Fin 1) (R := Fin 1) (L := Lab Nat Unit) (X := V F7) (sh alone world env) i ⟨l, S, [], fun _ => z⟩ y = fun _ => z) ∧
    (∀ r : F7, z + Mod.smul r z = z) ∧ ∀ c W, ∃ v, Lss.Par.Code (Pt := Fin 1) (R := Fin 1) (sh alone world env) c W (fun _ _ => z) v :=
  have s (r : F7) : z + Mod.smul r z = z := (Mod.zero_add (K := F7) _).trans (Lss.smul_zero r)
  have m (i k) : k ∈ (sh alone world env).rows i := List.mem_singleton.2 (Subsingleton.elim (α := Fin 1) _ _)
  ⟨funext fun _ => by simp [cor, world], ⟨fun _ _ r => (s r).symm, fun _ _ _ => rfl⟩, form_lin _ _ _ _ 0,
    m, fun i _ _ _ => funext fun k => ite_eq_left (m i k), s, fun _ _ => ⟨z, fun _ => z, fun _ _ _ _ => show z = Mod.smul (1 : F7) z + z by decide⟩⟩

local macro "runs" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|  unfolds [build, opener, err, scheme, run, party, infos, opn, advance, Lss.engine, Lss.parties, Lss.deal, Lss.tags, Lss.sim, Lss.step, Lss.onCall,
    Lss.getLog, Lss.checkEach, Lss.lookup, Lss.who, Lss.Par.entry, simRun, impl, value, logged, hold, holdAll, SBox.Asked,
    Simu.comp, Simu.left, Simu.right, Simu.id, Res.sys, Proto.on, Res.par, Simu.on, oracle, read1, readAll, lazy, look, E_one, Cache.keep, Cache.val,
    Prg.name, HP.prog, Cls.std, Cls.prg, mkSlot, Std.stdSrc, Std.simStd, Std.simS, Std.simE, Std.getPub, Alg.res, Alg.at, Alg.stored, Plain.alg, Plain.sim,
    right, opensOne, target, Arr.pol, Arr.par, z, facts, Big, Pol.Signed, Pol.Gate, Approved, $ds,*])

set_option maxHeartbeats 800000 in
/-- The statement fails key by key, at the error 1 / 2 for one slot, if the simulator stops at one of two keys. -/
theorem gives_key : ¬ GivesStd (a := alone) nofun world 1 env (right (unif [5, 6])) (·.1) [()] (1 / 2) := by
  intro h
  have i : Fin 1 := 0
  have := (h.2 (6, 0, 0, 0) ⟨1 / 2, by decide +kernel⟩).1 _ _ _ _ 0 (Realizes.refl _) _
    (script [.inr (.inr (.inl (.inr (.inl (.inr (.give i)))))), .inr (.inr (.inl (.inr (.inl (.inr (.new 0 [i])))))),
      .inr (.inr (.inl (.inr (.inl (.inr (.hand 0 i)))))), .inl (.approve (i, (), none)), .inr (.inl (i, .begin 0 ())),
      .inr (.inr (.inl (.inl (i, ⟨(0, (), 0), [i], [], fun _ => (0, 0, 0)⟩, fun _ _ => (0, 0, 0))))), .inr (.inl (i, .next 0 ()))]) _ one
  revert this
  runs []
  rw [Lss.onList, ite_eq_left ⟨List.mem_singleton_self _, facts.2.2.2.2.2.2 _ _⟩]
  runs []
  rw [ite_eq_left ⟨⟨by simp [Lss.Par.entry, z, facts], facts.2.2.2.2.2.2 _ _⟩, by simp⟩]
  runs [Std.pubsOf, Std.liftH]
  erw [ite_eq_left]
  rotate_left
  · exact ⟨rfl, ⟨[i], by simp⟩, ⟨[i], by simp, by simp⟩, i, by simp [facts], by simp⟩
  runs [Std.liftH, Prog.fail, E_zero]
  erw [ite_eq_left]
  rotate_left
  · exact ⟨[i], by simp, by simp⟩
  runs [E_zero]
  decide +kernel

end Frm.Test.SchClauses
