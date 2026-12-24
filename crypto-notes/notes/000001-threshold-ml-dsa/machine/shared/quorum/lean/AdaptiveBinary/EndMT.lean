import AdaptiveBinary.ManyTStmt
import AdaptiveBinary.End
import Adaptive.EndMT
/-! The strong form with a clock, on machine code. -/
namespace Threshold.Moulin.On
open Skel hiding upd
open Skel.Dist Classical Lang Orc Processor

variable {ι : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {tr : ι → Entry → Processor.Place → List Nat → Tr}
  (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hT : Tidy code)
include hB hT
theorem stepsMT (O : Oracle) (K : Clock) :
    Steps O (offT B code) (answerT tr) (fun W s c => stepMT (machine B code c.2) K W s c.1) (stepMT (prog code) K) where
  nil := (stepsT hB hT O K).nil
  le W s c g g' hW hc hw h1 h2 h3 := by
    simp only [stepMT, under_map]
    exact (stepsT hB hT O K).le W (s.1, s.2.1) c _ _ hW hc hw (fun _ => h1 _) (fun a a' w _ z e => h2 a a' w _ z e) fun a w _ e f => h3 a w _ e f
theorem strongTA_on {red} (h : StrongTA (fun e => opened (code e)) red) :
    StrongOnTA B code fun W K => liftA (answerT tr) id (red · K) W := fun W K A z ν γ c a b =>
  have le := fun ok => wins_leR (fin := wonMT (codeMachine code) K Fips.verify ok) (fin' := wonMT (prog code) K Fips.verify ok) (φ := id) (t := ({}, []))
    (fun O => (stepsMT hB hT O K).rel) Timed.cmd (fun _ => ⟨fun _ _ _ _ _ _ _ e => e ▸ Rat.le_refl, fun o s f => by
      simp only [wonMT, f, if_true, under_ret, ind_true]; exact Rat.le_refl⟩) A b (fun d => (a.1 d).1) rfl
  have k := h W K _ z ν γ c (within_wrap id a)
  ⟨bounds_le (le _) k.1, bounds_le (le _) k.2.1, below_le (le _) k.2.2⟩
end Threshold.Moulin.On
namespace Threshold.Moulin.Adaptive
open Lang Processor On
noncomputable def reductionOnMT (W : Num → Com) (K : Clock) :=
  liftA (answerT (shows JCode.entry)) id (reduceMT (fun e => On.opened (JCode.entry e)) fits · K) W
theorem strongOnT : StrongOnTA (moulin JCode.entry) JCode.entry reductionOnMT :=
  blindOn.elim fun _ h => strongTA_on (fun i => (carried i).1) tidy (strongT_of h.1 h.2 (E2E.AC.storeT (E2E.AG.hopsU _) (E2E.AC.hopCalm _)))
end Threshold.Moulin.Adaptive
