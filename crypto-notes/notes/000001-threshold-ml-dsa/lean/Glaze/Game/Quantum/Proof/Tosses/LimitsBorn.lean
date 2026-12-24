import Glaze.Game.Quantum.Statement.TossLimits
import Glaze.Game.Quantum.Proof.Tosses.Moved
import Glaze.Game.Quantum.Proof.Joined.Tools
/-! # The bound on tosses for a quantum caller, by Born's rule -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing
open Common hiding box
open Common.Hop Classical Function _root_.Quantum
open MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Tosses
variable {P : Plan} {Z : Type} {V : Z → Type} {σ : Source P V} {b : Bool} {A : Attacker Unit (Call P) (Call.Ans P) Bool} {q d h k : ℕ}
  (pw : Law.Pointwise isG (fun _ => true) k (host σ b)) (u : A.Caps isG 1 q d h)
theorem lazy_verdict {τ : Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V (Bool × τ)) (S : Tab V) :
    lazy ν (p >>= fun r => pure (r.1 && @decide True (propDecidable _))) S true = lazy ν (p >>= fun r => pure (r.1 = true)) S True := by
  induction p generalizing S with
  | ret r =>
    show PMF.pure (r.1 && @decide True (propDecidable _)) true = PMF.pure (r.1 = true) True
    rcases r with ⟨_ | _, z⟩ <;> simp
  | draw l f ih => exact (PMF.bind_apply ..).trans ((tsum_congr fun a => congrArg _ (ih a S)).trans (PMF.bind_apply ..).symm)
  | ask z f ih =>
    show lazy ν (.ask z fun v => f v >>= _) S true = lazy ν (.ask z fun v => f v >>= _) S True
    cases e : S z with
    | some v => rw [lazy_ask_some _ e, lazy_ask_some _ e]; exact ih v S
    | none =>
      rw [lazy_ask_none _ e, lazy_ask_none _ e, PMF.bind_apply, PMF.bind_apply]
      exact tsum_congr fun a => congrArg _ (ih a _)
include pw u
theorem hosted_meets : (hosted σ b A).Meets (fun _ => false) (Law.Plain (fun _ => true) · k) q d 0 :=
  ⟨u.1, fun _ => caps_after_none fun y => caps_serve _ (u.2 y.1) (fun _ s v => one_mul k ▸ plain_served pw v s) _⟩
theorem hosted_born (ν : (z : Z) → PMF (V z)) (T : Mixture (.random ν) fun _ => true) :
    (Hop.box ν (.init P) (host σ b) fun _ => True).chance A.shadow = byBorn T (hosted σ b A) () := by
  have born := Lifting.born _ _ _ _ _ _ T _ _ _ _ _ _ () (fun p : Prop => if p then 1 else 0) (hosted_meets pw u)
  have same : Same ((A.shadow ()).serve (host σ b) (.init P) >>= fun r => pure (r.1 = true)) ((hosted σ b A).shadow ()) :=
    same_of_alike (shadow_serve (fun a _ => pure (a = true)) (u.2 ()) (fun _ v => stays_plain pw v) _ _)
  rw [Moment.chance_box, byBorn]
  refine congrArg ENNReal.toReal (.trans ?_ born)
  rw [tsum_eq_single True fun p hp => by rw [if_neg fun t => hp (eq_true t), mul_zero], if_pos trivial, mul_one, Lifting.law_random,
    ← ExpandA.Swap.lazy_same _ same, Moment.rest]
  generalize (A.shadow ()).serve (host σ b) (.init P) = p
  exact lazy_verdict ν p _
omit pw u
theorem forQuantum_of (H : Nearby) : ForQuantum := by
  intro P _ _ A q d h n u c v all Bound
  have near : Bound ((realGame P).chance A.shadow) ((idealGame P).chance A.shadow) := H P _ _ n (fun k n m μ hμ => by
    simp only [v, Gains.quantum]
    refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity, by positivity⟩) ((meets _ _ _ _ _).2 A q d h u) c
  refine ⟨hosted_meets (steady P true).1 u, hosted_meets (steady P false).2.1 u, near, Lifting.tabled_random _ _, Lifting.tabled_random _ _, fun T T' => ?_⟩
  rw [← hosted_born (steady P true).1 u, ← hosted_born (steady P false).2.1 u]
  exact near
end Glaze.Game.Quantum.Tossing
