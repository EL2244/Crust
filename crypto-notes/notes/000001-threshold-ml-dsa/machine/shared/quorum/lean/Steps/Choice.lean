import Steps.SameLaw
import Steps.OutStmt
import MoulinBinary.OutPairs
/-! The choice of the program for a call does not change the chance of a win. -/
namespace Threshold.Moulin.Free
open Skel Processor

variable {ι : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {X : Callee ι Entry} (p : Plays B code X) (s : Strict B code X)
include p s
/-- **The static game on a strict program that plays the binaries, under each test.** -/
theorem choice {F : Type} (W w) (won : F → World Lang.Store → Orc Bool) (A : Prog (CmdOn ι) Ans F) :
    Processor.wins (fun w c => step (machineBy code X c.2) W w c.1) w won A = Processor.wins (fun w c => step (machine B code c.2) W w c.1) w won A :=
  SameLaw.wins (fun _ _ => step_sameLaw (machine B code _) (fun _ _ _ => (chosen_sameLaw p s ..).map _) ..) (fun _ _ => .refl _) ..
/-- **The same under adaptive corruption.** -/
theorem choiceA {F : Type} (w) (won : F → State Lang.Store Unit → Orc Bool) (A : AdvA (CmdOn ι) F) :
    chance (adaptive (fun c : CmdOn ι => some c.1) fun W s c => step0 (machineBy code X c.2) W s c.1) w won A = chance (stepOnA B code) w won A :=
  SameLaw.wins (fun _ c => match c with
    | .base _ => .ite (((step_sameLaw (machine B code _) (fun _ _ _ => (chosen_sameLaw p s ..).map _) ..).map _).map _) (.refl _)
    | .corrupt _ => .refl _) (fun _ _ => .refl _) ..
end Threshold.Moulin.Free

namespace Threshold.Moulin.Out
open Skel Processor

variable {τ : Type} {x x' : Runner} (h : ∀ p l, SameLaw (x p l) (x' p l))
include h
theorem run_sameLaw (s : Stage τ) (p a b c d) : SameLaw (s.run p a b c d x) (s.run p a b c d x') := (h ..).map _
theorem move_sameLaw {serve serve' : τ → Nat → Bytes → Orc (Bytes × τ × Bool)} (k : ∀ y j a, SameLaw (serve y j a) (serve' y j a)) (R w hon s m) :
    SameLaw (move R serve w hon s m x) (move R serve' w hon s m x') := by
  cases m <;> simp only [move]
  case xof => exact .refl _
  case drop => exact .refl _
  case hand => exact .map (.ite ((run_sameLaw h ..).map _) (.refl _)) _
  case skip => exact .map (.ite ((run_sameLaw h ..).map _) (.refl _)) _
  case next => exact .map ((run_sameLaw h ..).bind fun _ => .foldlM (fun _ _ => (run_sameLaw h ..).map _) ..) _
  refine .map ?_ _
  split
  · exact .ite ((k ..).bind fun _ => (run_sameLaw h ..).map _) (.refl _)
  · exact .refl _
theorem stage_sameLaw {m m' : Nat → Machine XQ Lang.Store} (k : ∀ j e s y, SameLaw ((m j).exec e s y) ((m' j).exec e s y)) (c : Docket) (R W w P) :
    SameLaw (c.stage m R W w P x) (c.stage m' R W w P x') :=
  (run_sameLaw h ..).bind fun _ => .via (fun _ _ => move_sameLaw h (fun y j a => by
    unfold Docket.serve
    split
    · exact .refl _
    · exact (k ..).map _) ..) ..

omit h
variable {ι ι' ε : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {D : ι' → Binary ε} {phaseEntry : ε → Lang.Proc}
  {U : Callee ι Entry} {V : Callee ι' ε}
/-- **The bound on pairs, with strict programs U and V that play the binaries, is the bound on the chosen ones.** -/
theorem Free.choicePairs (p : Plays B code U) (s : Strict B code U) (p' : Plays D phaseEntry V) (s' : Strict D phaseEntry V) (R ask red) :
    Free.Bounded B code D phaseEntry U V red Docket.strings (fun m x W c w P => (c.stage m R W w P x).bind (mispaired ask W c w · x)) =
      PairsOn B code D phaseEntry R ask red := by
  have v (y) (q l) : SameLaw (Free.runs phaseEntry V y q l) (runner D phaseEntry y q l) := by
    unfold Free.runs runner
    split
    · exact (chosen_sameLaw p' s' ..).map _
    · exact .refl _
  unfold PairsOn BoundedOn Free.Bounded
  repeat refine forall_congr fun _ => ?_
  dsimp only
  refine congrArg (· ≤ _ ∧ _) (SameLaw.wins (fun _ _ => step_sameLaw (machine B code _) (fun _ _ _ => (chosen_sameLaw p s ..).map _) ..) (fun _ _ => ?_) ..)
  exact .map ((stage_sameLaw (v _) (fun _ _ _ _ => (chosen_sameLaw p s ..).map _) ..).bind fun _ => (run_sameLaw (v _) ..).map _) _
end Threshold.Moulin.Out
