import Signer.HardBud
import Quant.CoreHard
/-! The games of the simulator are the games of the hard problems. -/
namespace MlDsa.Signer
open Skel Skel.Q Skel.Dist Classical Spec
open Problems (Y Env Rho Mat Sb Sol tOf advMLWE succSTM envLaw xaLaw matLaw keyLaw flatT unifT)
variable {G : Reg XQ Y}

namespace Hop.Hard
theorem setUp_E (d : Dist Sb) (M : Mat) (F : Env × Orc.Pad × Rho → Rat) : (setUp d M).E F =
    d.E fun sb => xaLaw.E fun xa => (unifT Rho).E fun ρ => Orc.padLaw.E fun pad => F (Env.plant ⟨xa, sb⟩ ρ M, pad, ρ) := by
  simp only [setUp, E_bind, E_map]
theorem plant_xa (E : Env) (ρ : Rho) (M : Mat) : (E.plant ρ M).xa ρ = M := if_pos rfl
/-- The matrix at ρ is the instance. -/
theorem plant (F : Env → Orc.Pad → Rho → Rat) : (envLaw.E fun E => Orc.padLaw.E fun pad => (unifT Rho).E fun ρ => F E pad ρ) =
    matLaw.E fun M => (setUp (unifT Sb) M).E fun x => F x.1 x.2.1 x.2.2 := by
  calc _ = (unifT Sb).E fun sb => (unifT Rho).E fun ρ => xaLaw.E fun xa => Orc.padLaw.E fun pad => F ⟨xa, sb⟩ pad ρ := by
        simp only [envLaw, E_bind, E_map]
        rw [E_comm]
        refine E_congr _ fun sb => ?_
        rw [E_comm (unifT Rho)]
        exact E_congr _ fun xa => E_comm _ _ _
    _ = (unifT Sb).E fun sb => (unifT Rho).E fun ρ => matLaw.E fun M => xaLaw.E fun xa => Orc.padLaw.E fun pad =>
          F (Env.plant ⟨xa, sb⟩ ρ M) pad ρ := E_congr _ fun sb => E_congr _ fun ρ => Problems.PK.plant ρ _
    _ = _ := by
        simp only [setUp_E]
        rw [E_comm matLaw]
        refine E_congr _ fun sb => ?_
        rw [E_comm]
        exact E_congr _ fun M => E_comm _ _ _
theorem keys_eq (F : Env → Orc.Pad → Rho → Mat → (Nat → Int) → Rat) : overKeys (fun E pad ρ s => F E pad ρ (E.xa ρ) s) =
    matLaw.E fun M => keyLaw.E fun s => (setUp (unifT Sb) M).E fun x => F x.1 x.2.1 x.2.2 M s := by
  unfold overKeys
  rw [plant fun E pad ρ => keyLaw.E fun s => F E pad ρ (E.xa ρ) s]
  refine E_congr _ fun M => ?_
  rw [E_comm keyLaw, setUp_E, setUp_E]
  simp only [plant_xa]
theorem den_short (B : QRed) [i : DecidableEq B.X] (M) (p : (Nat → Int) → Bool) :
    (B.den.short M).Pr p = val uY [] ((B.short M).map p) := by
  obtain rfl : i = fun a b => propDecidable (a = b) := Subsingleton.elim _ _
  unfold val Dist.Pr
  rw [show (B.short M).map p = (B.short M).bind fun x => .ofProg (.ret (p x)) from rfl, QP.den_bind_ofProg, Prog.E_run_bind]
  simp only [QRed.den, Prog.out, E_map, E_bind, E_pure, Prog.run]
theorem coinX {β : Type} (d : Dist β) (k : β → QP G XQ Y Bool) : val uY [] (.coin d k) = d.E fun b => val uY [] (k b) := val_coin ..
variable (A : AdvQ G)
attribute [local irreducible] lowered
theorem dist_pr (M : Mat) (t) : ((hardQ A).den.dist M t).Pr id =
    (setUp (unifT Sb) M).E fun x => val uY [] (freeGame x.1 M t (lowered x.1 x.2.1 ⟨x.2.2, t⟩ A)) := by
  refine (@Quant.Hard.den_dist (hardQ A).toQRed (inferInstance : DecidableEq XQ) M t).trans ((coinX (G := reg G) _ _).trans ?_)
  rw [setUp_E, setUp_E]
  refine E_congr _ fun sb => E_congr _ fun xa => E_congr _ fun ρ => E_congr _ fun pad => ?_
  simp only [simulateQ, plant_xa, freeGame, simRun]
theorem solve_le : (matLaw.E fun M => flatT.E fun t => ((hardQ A).den.dist M t).Pr id) ≤ succSTM (hardQ A).den.solve := by
  unfold succSTM
  rw [E_comm (unifT Sb)]
  refine E_mono _ fun M => ?_
  rw [E_comm (unifT Sb)]
  refine E_mono _ fun t => ?_
  rw [dist_pr, setUp_E]
  refine E_mono _ fun sb => Rat.le_trans ?_ (le_of_eq' (@Quant.Hard.den_solve (hardQ A).toQRed (inferInstance : DecidableEq XQ) hpt
    (fun _ => rfl) (fun p x e => ?_) (Problems.PK.checkSol sb M t) sb M t).symm)
  · refine Rat.le_trans ?_ (le_of_eq' (coinX (G := reg G) _ _).symm)
    rw [setUp_E, E_pure]
    refine E_mono _ fun xa => E_mono _ fun ρ => E_mono _ fun pad => ?_
    simp only [simulateQ, plant_xa]
    have := Quant.val_le (a := 1) (κ := 0) Quant.Hard.full (by decide)
      (T := freeGame (Env.plant ⟨xa, sb⟩ ρ M) M t (lowered (Env.plant ⟨xa, sb⟩ ρ M) pad ⟨ρ, t⟩ A))
      (T' := ((simRun (Env.plant ⟨xa, sb⟩ ρ M) M t (lowered (Env.plant ⟨xa, sb⟩ ρ M) pad ⟨ρ, t⟩ A)).map (·.1)).bind fun x =>
        .ofProg ((Problems.PK.checkSol sb M t x).mapQ hpt)) fun h => by
      rw [Rat.one_mul, Rat.add_zero, freeGame, ev_bind_ofProg, ev_bind_ofProg, Quant.ev_map]
      refine ev_mono h (fun r => ?_) _ _
      unfold free
      split
      · exact Rat.le_trans (le_of_eq' ind_false) (pv_test h (test_ind id) _).1
      · exact Rat.le_refl
    rw [Rat.one_mul, Rat.add_zero] at this
    exact this
  · obtain ⟨d, y, i⟩ := p
    cases d <;> cases i <;> cases e
    rfl
end Hop.Hard
open Hop.Hard

theorem free_le (A : AdvQ G) : overKeys (fun E pad ρ s => val uY [] (freeGame E (E.xa ρ) (tOf (E.xa ρ) s)
    (lowered E pad ⟨ρ, tOf (E.xa ρ) s⟩ A))) ≤ advMLWE (hardQ A).den.dist + succSTM (hardQ A).den.solve := by
  have a := keys_eq fun E pad ρ M s => val uY [] (freeGame E M (tOf M s) (lowered E pad ⟨ρ, tOf M s⟩ A))
  have b := solve_le A
  simp only [← dist_pr] at a
  rw [a, advMLWE]
  grind
theorem short_le (A : AdvQ G) : overKeys (fun E pad ρ s => val uY [] (shortGame E (E.xa ρ) (tOf (E.xa ρ) s)
    (lowered E pad ⟨ρ, tOf (E.xa ρ) s⟩ A))) ≤ succMSIS (hardQ A).den.short := by
  rw [keys_eq fun E pad ρ M s => val uY [] (shortGame E M (tOf M s) (lowered E pad ⟨ρ, tOf M s⟩ A))]
  refine E_mono _ fun M => le_of_eq' (Eq.symm ?_)
  refine (@den_short (hardQ A) (inferInstance : DecidableEq XQ) M _).trans ((coinX (G := reg G) _ _).trans
    (E_congr _ fun s => (coinX (G := reg G) _ _).trans ?_))
  rw [setUp_E, setUp_E]
  refine E_congr _ fun sb => E_congr _ fun xa => E_congr _ fun ρ => E_congr _ fun pad => ?_
  simp only [simulateQ, plant_xa, shortGame, simRun]
  exact congrArg (val uY []) ((QP.bind_assoc ..).trans (congrArg (QP.bind _) (funext fun r => congrArg QP.ret (decide_eq_decide.2 Iff.rfl))))
end MlDsa.Signer
