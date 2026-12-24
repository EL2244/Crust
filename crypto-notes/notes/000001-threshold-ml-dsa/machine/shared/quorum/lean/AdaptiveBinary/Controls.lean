import Adaptive.ControlsD
import AdaptiveBinary.Stmt
import AdaptiveBinary.Guess
/-! Controls: without adaptive corruption, the games on binaries are the static ones. -/
namespace Threshold.Moulin.Control
open Skel Processor Guess Classical
open E2E (Y)
variable {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc) (W : Num → Com)

theorem unit_via {Q R S C A α : Type} (st : S → C → Prog Q R (A × S)) (T : Prog C A α) : ∀ s,
    T.via (fun (s : S × Unit) c => (st s.1 c).map fun r => (r.1, r.2, ())) (s, ()) = (T.via st s).map fun r => (r.1, r.2, ()) := by
  induction T with
  | ret x => exact fun _ => rfl
  | coin d k ih => exact fun s => congrArg (Prog.coin d) (funext fun b => ih b s)
  | ask q k ih => intro s; simp only [Prog.via, Orc.map_bind', Orc.bind_map', ih]
theorem static_on (v) (A : Prog (CmdOn ι) Ans Forgery) :
    chance (stepOnA B code) (W, start _, ()) (fun o s => won (codeMachine code) s.1 s.2.1 v o) (raised A) =
      wins (fun w c => step (machine B code c.2) W w c.1) (start _) (fun o w => won (codeMachine code) W w v o) A := by
  refine (raised_case (Even.on fun x => even0 (machine B code x)) _ (fin' := fun r => won (codeMachine code) W r.2.1 v r.1)
    (fun _ _ _ => rfl) A _ _ owned_start).trans ?_
  unfold step0 wins
  rw [unit_via fun w (c : CmdOn ι) => step (machine B code c.2) W w c.1, Orc.map_bind']
theorem static_onT (K : Clock) (v) (A : Prog (TimedOn ι) Ans Forgery) :
    chance (stepOnTA B code K) (W, start _, {}) (fun o s => wonT (codeMachine code) s.1 K v o s.2) (raised A) =
      wins (fun s c => stepT (machine B code c.2) W K s c.1) (start _, {}) (wonT (codeMachine code) W K v) A :=
  raised_case (Even.on fun x => evenT (machine B code x) K) _ (fun _ _ _ => rfl) A _ _ owned_start
theorem static_onL {F : Type} (fin : End XQ Lang.Store (List (Past Lang.Store)) F) (A : Prog (CmdOn ι) Ans F) :
    chance (stepOnLA B code) (W, start _, []) (fun o s => fin s.1 o s.2) (raised A) =
      wins (fun s c => stepL (machine B code c.2) W s c.1) (start _, []) (fin W) A :=
  raised_case (Even.on fun x => evenL (machine B code x)) _ (fun _ _ _ => rfl) A _ _ owned_start
theorem deq : (inferInstance : DecidableEq XQ) = fun a b => propDecidable (a = b) := funext fun _ => funext fun _ => Subsingleton.elim ..
/-- playOn and playOnT are the static games with the test at join. -/
theorem play_on (A : Prog (CmdOn ι) Ans Forgery) : playOn B code W some (raised A) =
    wins (vouch (some ·.1) (fun W s c => step0 (machine B code c.2) W s c.1) W) (start _, ()) (won0 code W) A := by
  refine (static_play (Even.on fun x => even0 (machine B code x)) () (fun _ _ u => if_pos u) A).trans ?_
  rw [← deq]; rfl
theorem play_onT (K : Clock) (A : Prog (TimedOn ι) Ans Forgery) : playOnT B code K W some (raised A) =
    wins (vouch (·.1.cmd) (fun W s c => stepT (machine B code c.2) W K s c.1) W) (start _, {}) (wonT (codeMachine code) W K Fips.verify) A := by
  refine (static_play (Even.on fun x => evenT (machine B code x) K) {} (fun _ _ u => if_pos u) A).trans ?_
  rw [← deq]; rfl
end Threshold.Moulin.Control
