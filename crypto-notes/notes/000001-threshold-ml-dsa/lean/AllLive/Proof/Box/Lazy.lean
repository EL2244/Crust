import AllLive.Proof.Box.InnerWhole
/-! # The loop with the table at 48 bytes read by calls -/
noncomputable section
namespace AllLive.Proof.Steps
open Classical Common Common.Hop Function
open Finset hiding image
open Inner (Call look)
variable {β : Type} {r : Row} (C : Finset r.Party) (qs : ℕ) (S : Finset r.Party)

/-- The simulator with a start drawn from `σ` and the hash read by calls. -/
def lazyLoop (σ : PMF (Start r)) : BoxGame r :=
  .on (fun _ : Bytes => unif Out) (do let k ← sample σ; pure (k.shown C, k.inner C S)) (Inner.answer C qs call) (Inner.ending call)
theorem serve_looping (p : Prog (Call r) Call.Reply (Bytes × Sig)) (d : Table × (r.Party → Pair)) (s : Inner.State r) :
    (p.serve (looping C qs) (d, s) >>= fun y => Inner.ending (base (some y.2.1.1)) y.1 y.2.2) = innerRun C qs (base (some d.1)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih =>
    have e : ((Prog.ask x k).serve (looping C qs) (d, s) >>= fun y => Inner.ending (base (some y.2.1.1)) y.1 y.2.2) =
        looping C qs x (d, s) >>= fun y =>
          ((k y.1).serve (looping C qs) y.2 >>= fun y => Inner.ending (base (some y.2.1.1)) y.1 y.2.2) := Law.bind_assoc ..
    have e' : innerRun C qs (base (some d.1)) (.ask x k) s =
        Inner.answer C qs (base (some d.1)) x s >>= fun y => innerRun C qs (base (some d.1)) (k y.1) y.2 := Law.bind_assoc ..
    rw [e, e', looping, bind_map_left]
    exact congrArg _ (funext fun y => ih y.1 y.2)
theorem lazyLoop_eq (σ : PMF (Start r)) (B : Inner.Caller r) : (lazyLoop C qs S σ).chance B =
    ((σ.bind fun k => lazy (fun _ => unif Out) (innerRun C qs call (B (k.shown C)) (k.inner C S)) fun _ => none) true).toReal := by
  rw [lazyLoop, chance_on]; rfl
theorem looped_eq (σ : PMF (Start r)) (B : Inner.Caller r) : (looped C qs S σ).chance B = (lazyLoop C qs S σ).chance B := by
  rw [lazyLoop_eq, looped, onBoth, chance_on]
  refine congrArg (fun p : PMF Bool => (p true).toReal) ?_
  change (σ.bind fun k => (unif Table).bind fun g => lazy (fun _ => unif Out)
    ((B (k.shown C)).serve (looping C qs) ((g, k.x), k.inner C S) >>= fun y => Inner.ending (base (some y.2.1.1)) y.1 y.2.2)
      fun _ => none) = _
  refine congrArg _ (funext fun k => ?_)
  rw [whole (innerRun C qs call (B (k.shown C)) (k.inner C S))]
  refine congrArg _ (funext fun g => ?_)
  rw [serve_looping, via_run]
end AllLive.Proof.Steps
