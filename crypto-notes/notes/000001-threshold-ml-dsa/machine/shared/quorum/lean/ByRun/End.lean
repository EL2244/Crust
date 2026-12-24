import ByRun.Adaptive
import AdaptiveBinary.EndT
/-! The end theorems under adaptive corruption, counted by run. -/
namespace Threshold.Moulin.Few
open Skel E2E E2E.AG Spec Lang Processor On Orc

noncomputable def reduce (code : Entry → Lang.Proc) (m : Nat) (W : Num → Com) (A : AdvA (Cmd XQ) Forgery) (z : Size) : RedA :=
  redG (simP K) simB m W z (advF code fits W A)
noncomputable def reduceT (code : Entry → Lang.Proc) (m : Nat) (W : Num → Com) (C : Clock) (A : AdvA (Timed XQ) Forgery) (z : Size) : RedA :=
  redG (simP K) simB m W z (AC.clockedA C.model (advTA code fits C W A))
theorem secure_of {code Rep} (h : Refines code fits Rep ∧ Blind Rep) : SecureG code (reduce code) := boundsG_of h.1 h.2 (hopsA K) (hopsU K).count
theorem secureT_of {code Rep} (h : Refines code fits Rep ∧ Blind Rep) : SecureTG code (reduceT code) :=
  boundsTG_of h.1 h.2 (hopsA K) (hopsU K).count (AC.storeT (hopsU K) (AC.hopCalm K))
noncomputable def reduction := reduce JCode.entry
noncomputable def reductionT := reduceT JCode.entry
noncomputable def reductionOn (m : Nat) := liftA (answer (shows JCode.entry)) id (reduce (fun e => On.opened (JCode.entry e)) m)
noncomputable def reductionOnT (m : Nat) (W : Num → Com) (C : Clock) :=
  liftA (answerT (shows JCode.entry)) id (reduceT (fun e => On.opened (JCode.entry e)) m · C) W
/-- **Unforgeability under adaptive corruption, with g / m for g: program text and binaries, without and with the clock.** -/
theorem secure : SecureG JCode.entry reduction := Adaptive.blind.elim fun _ => secure_of
theorem secureT : SecureTG JCode.entry reductionT := Adaptive.blind.elim fun _ => secureT_of
theorem secureOn : SecureOnG (moulin JCode.entry) JCode.entry reductionOn := Adaptive.blindOn.elim fun _ h m W A z ν γ s a b =>
  bounds_le (wins_leR (fun O => (steps0 (fun i => (carried i).1) tidy O).rel) some (fun _ => ⟨fun _ _ _ _ _ _ _ e => e ▸ Rat.le_refl, fun o s f => by
    simp only [won, f, if_true, under_ret, ind_true]; exact Rat.le_refl⟩) A b (fun d => (a.1 d).1) rfl) (secure_of h m W _ z ν γ s (within_wrap id a))
theorem secureOnT : SecureOnTG (moulin JCode.entry) JCode.entry reductionOnT := Adaptive.blindOn.elim fun _ h m W C A z ν γ s c a b =>
  bounds_le (wins_leR (fun O => (stepsT (fun i => (carried i).1) tidy O C).rel) Timed.cmd (fun _ => ⟨fun _ _ _ _ _ _ _ e => e ▸ Rat.le_refl, fun o s f => by
    simp only [wonT, f, if_true, under_ret, ind_true]; exact Rat.le_refl⟩) A b (fun d => (a.1 d).1) rfl) (secureT_of h m W C _ z ν γ s c (within_wrap id a))
end Threshold.Moulin.Few
