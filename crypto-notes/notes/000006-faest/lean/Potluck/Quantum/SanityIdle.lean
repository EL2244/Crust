import Potluck.Quantum.SanityTerms
import Potluck.Quantum.SanityTree
/-! The reductions gain nothing from a forger that gives up. -/
namespace Faest.Quantum.Sanity
open Prog hiding pure bind
open Checks Ctx
variable {S : Sig} {m d : Nat} {α β : Type} {P : α → Prop} {Q : β → Prop}

theorem always_bind {p : QProg S m d α} {f : α → QProg S m d β} (h : p.Always P) (hf : ∀ a, P a → (f a).Always Q) : (p.bind f).Always Q := by
  induction p with
  | pure a => exact hf a h
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => exact fun r => ih r (h r)
  | gate U _ k ih => exact ih h
  | measure b k ih => exact fun i => ih i (h i)
  | qquery x put _ k ih => exact ih h

theorem always_ofProg {p : Prog S α} (h : All P p) : (QProg.ofProg p : QProg S m d α).Always P := by
  induction p with
  | pure a => exact h
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => exact fun r => ih r (h r)

theorem always_true (p : QProg S m d α) : p.Always fun _ => True := by
  induction p with
  | pure a => trivial
  | unif n k ih | query q k ih | measure b k ih => exact ih
  | gate U _ k ih | qquery x put _ k ih => exact ih

def idle (C : Ctx) : C.QPreForger := ⟨1, fun _ => .pure ([], [])⟩

theorem idle_keyTerms (C : Ctx) (hl : C.P.sigLen ≠ 0) (strong) : keyTerms C strong (idle C) 0 = 0 := by
  have v (pk) : C.verifyBits' pk [] [] = .pure false := by
    have : Signature.parse C.P [] = none := Signature.parse_eq_none.2 (Ne.symm hl)
    simp only [Ctx.verifyBits', this]
  have w (pk s) : Quantum.wins C strong pk (([], []), s) = .pure false := by simp only [Quantum.wins, v]; rfl
  have a (pk) : (pkAdv C strong (idle C) 0 pk).Always (· = false) := fun _ => Lift.always_after fun _ => Lift.always_after fun _ =>
    Lift.always_after fun _ => by
      simp only [overwrite, Quantum.play, Quantum.online, idle, QProg.simulate, QProg.pure_bind, w, QProg.ofProg_pure]; rfl
  have prg : C.advQPrg (1 / 2 ^ 10) (pkAdv C strong (idle C) 0) = 0 := by
    rw [Ctx.advQPrg, always_zero (Lift.always_after fun _ => a _),
      always_zero (Lift.always_after fun _ => Lift.always_after fun _ => a _)]
    decide +kernel
  have inj : C.advQInj (injAdv C strong (idle C) 0) = 0 := by
    refine always_zero (always_bind (P := fun r => r.2.2 = []) (always_lift ?_ _) fun r e => always_ofProg ?_)
    · refine Lift.always_after fun _ => Lift.always_after fun _ => Lift.always_after fun _ => always_lift (S := C.O) ?_ _
      simp only [Quantum.online, idle, QProg.simulate, QProg.pure_bind, w, bind_eq, pure_eq, pure_bind']
      exact always_ofProg (all_bind.2 (all_of_forall (fun _ => rfl) _))
    · exact all_bind.2 (all_of_forall (fun _ => all_pure.2 (by simp [e])) _)
  have spr : C.advQSPR (sprAdv C (idle C) 0) = 0 := by
    refine always_zero (always_bind (P := fun r => r.2 = []) ?_ fun r e => always_ofProg ?_)
    · simp only [sprAdv, keyless, vec, QProg.simulate_bind, QProg.simulate_ofProg, simulate_bits, QProg.ofProg_bind, QProg.bind_assoc,
        QProg.ofProg_pure, QProg.pure_bind, NoKey.lift_sim]
      exact Lift.always_after fun _ => Lift.always_after fun _ => always_bind (P := fun _ => True) (always_true _) fun _ _ => Lift.always_after fun _ => rfl
    · exact all_bind.2 (all_of_forall (fun _ => all_pure.2 (by simp [e])) _)
  simp only [keyTerms, prg, inj, spr, ite_self, Rat.add_zero]

theorem idleCostsNothing : IdleCostsNothing := fun strong s T b hT hW =>
  ⟨hides_zero s T b strong hT hW (A := idle _) (q := 0) (fun _ => ⟨fun _ => trivial, trivial, trivial⟩) 0, fun q ε e => by
    rw [bounds_eq _ (idle _) _ ε e, idle_keyTerms (faest s T b) (by show s.params.sigLen ≠ 0; cases s <;> decide) strong,
      Rat.zero_add]⟩

end Faest.Quantum.Sanity
