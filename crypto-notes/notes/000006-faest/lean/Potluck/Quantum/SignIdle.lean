import Potluck.Spec.QuantumSignSanity
import Potluck.Quantum.SanityRegister
/-! `watch` changes nothing until a query holds a valid key. -/
namespace Faest.Quantum.Sanity
open Prog hiding pure bind
open Sign
variable {C : Ctx} {d : Nat}

theorem watch_idle {σ : Type} (pk) (h : Prog.Handler C.PreSig C.O σ) (H) {K : (Bits × Bits) × σ → QState d → Rat} (hK : ∀ a, K a (fun _ => 0) = 0)
    {p : QProg C.PreSig C.P.M d (Bits × Bits)} (hp : p.AtMost (fun q : C.PreQ => match q with | .ro x => hasKey C pk x | _ => false) (hasKey C pk) 0) (len s ψ) :
    ((watch C pk p len).simulate h (fun _ _ => none) s).runK H ψ K = (p.simulate h (fun _ _ => none) s).runK H ψ K := by
  induction p generalizing len s ψ with
  | pure a => rfl
  | unif n k ih => simp only [watch, QProg.simulate, QProg.runK_unif, fun i => ih i (hp i)]
  | gate U _ k ih => simp only [watch, QProg.simulate, QProg.runK_gate, ih hp]
  | measure b k ih => simp only [watch, QProg.simulate, QProg.runK_measure, fun i => ih i (hp i)]
  | query q k ih =>
    obtain ⟨a, b⟩ := QProg.atMost_query.1 hp
    have e : keyOfCall C pk q = none := by
      cases q <;> simp only [keyOfCall]
      exact ite_eq_right fun e => absurd (a e) (by decide)
    simp only [watch, e, QProg.simulate, runK_ofProg_bind]
    exact congrArg _ (funext fun r => ih _ ((b _).mono (by simp)) _ _ _)
  | qquery x put _ k ih =>
    obtain ⟨a, b⟩ := QProg.atMost_qquery.1 hp
    have e : ∀ w, hasKey C pk (x w) = false := fun w => Bool.eq_false_iff.2 fun e =>
      absurd (a (List.any_eq_true.2 ⟨w, List.mem_finRange w, e⟩)) (by decide)
    have t : cut (fun _ => false) true ψ = fun _ => 0 := funext fun w => by simp [cut]
    have f : cut (fun _ => false) false ψ = ψ := funext fun w => by simp [cut]
    simp only [watch, e, QProg.simulate, QProg.runK_measure, t, f, runK_null H _ hK, Rat.zero_add, Bool.false_eq_true, ite_false,
      QProg.runK_qquery]
    exact ih (b.mono (by simp)) _ _ _

theorem watchIdle : WatchIdle := fun C strong A hA => by
  obtain ⟨L, _, _, a, b⟩ := exists_list (C.qPreGame strong (watched C A)) (C.qPreGame strong A) 0
  rw [probQROM_eq a, probQROM_eq b]
  refine Es_congr fun H => ?_
  simp only [Ctx.qPreGame, watched, QProg.run, runK_bind]
  refine congrArg _ (funext fun kp => funext fun _ => watch_idle _ _ H (fun a => ?_) (hA _) _ _ _)
  simp only [runK_ofProg, qnorm_zero, Rat.mul_zero, Prog.ev_const]

end Faest.Quantum.Sanity
