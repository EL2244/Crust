import Refine.MoulinMajorityFull.Proof.ClaimStopsGame
import Refine.MoulinMajorityFull.Proof.CodeAs
import Refine.MoulinMajorityFull.Proof.CoordinatorClaim
import Refine.MoulinMajorityFull.Proof.PlanBits
import Refine.MoulinMajorityFull.Proof.StreamHash
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof Common
open Refine.MoulinMajorityFull.Coordinator
variable {G : Setup} {β σ : Type}

abbrev Entry := (z : Point) × z.Ans
def loggedV : Play G β → List Entry → Play G (β × List Entry)
  | .ret a, log => .ret (a, log)
  | .draw d k, log => .draw d fun b => loggedV (k b) log
  | .ask (.inl (.ora z)) k, log => .ask (.inl (.ora z)) fun y => loggedV (k y) (⟨.inl z, y⟩ :: log)
  | .ask (.inl (.fn f)) k, log => .ask (.inl (.fn f)) fun y => loggedV (k y) (⟨.inr f, y⟩ :: log)
  | .ask x k, log => .ask x fun r => loggedV (k r) log

theorem loggedV_points : ∀ (p : Play G β) (log : List Entry),
    (fun r => (r.1, r.2.map Sigma.fst)) <$> loggedV p log = logged p (log.map Sigma.fst) := by
  intro p
  induction p with
  | ret a => intro log; rfl
  | draw d k ih => intro log; exact congrArg _ (funext fun b => ih b log)
  | ask x k ih =>
    intro log
    rcases x with x | x
    · rcases x with z | f | _ | _ | _ | _ | _ | _ | _ | _
      · exact congrArg _ (funext fun y => ih y _)
      · exact congrArg _ (funext fun y => ih y _)
      all_goals exact congrArg _ (funext fun y => ih y _)
    · exact congrArg _ (funext fun y => ih y _)

def callPt (X : Tables) : (z : Point) → z.Ans
  | .inl z => X.ora z
  | .inr f => X.call f
theorem loggedV_vals (X : Tables) (ans : (x : ByteMove G ⊕ Option (ByteBlame.CoordRuns G × ByteBlame.View G)) → σ →
    PMF (Two ByteMove.Reply (Asks G) x × σ)) (hX : AtTables X ans) :
    ∀ (p : Play G β) (log : List Entry) (s : σ), (∀ e ∈ log, e.2 = callPt X e.1) →
      ∀ r ∈ (distOn ans (loggedV p log) s).support, ∀ e ∈ r.1.2, e.2 = callPt X e.1 := by
  intro p
  induction p with
  | ret a =>
    intro log s h r hr
    rw [show loggedV (.ret a) log = .ret (a, log) from rfl, distOn, PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr; exact h
  | draw d k ih =>
    intro log s h r hr
    rw [show loggedV (.draw d k) log = .draw d fun b => loggedV (k b) log from rfl, distOn, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, -, hr⟩ := hr
    exact ih b log s h r hr
  | ask x k ih =>
    intro log s h r hr
    rcases x with x | x
    · rcases x with z | f | _ | _ | _ | _ | _ | _ | _ | _
      · rw [show loggedV (.ask (.inl (.ora z)) k) log = .ask (.inl (.ora z)) fun y => loggedV (k y) (⟨.inl z, y⟩ :: log) from rfl,
          distOn, hX.1, PMF.pure_bind] at hr
        exact ih _ _ s (fun e m => (List.mem_cons.1 m).elim (fun e' => e' ▸ rfl) (h e)) r hr
      · rw [show loggedV (.ask (.inl (.fn f)) k) log = .ask (.inl (.fn f)) fun y => loggedV (k y) (⟨.inr f, y⟩ :: log) from rfl,
          distOn, hX.2, PMF.pure_bind] at hr
        exact ih _ _ s (fun e m => (List.mem_cons.1 m).elim (fun e' => e' ▸ rfl) (h e)) r hr
      all_goals
        rw [distOn.eq_def] at hr
        simp only [loggedV, PMF.mem_support_bind_iff] at hr
        obtain ⟨y, -, hr⟩ := hr
        exact ih _ _ _ h r hr
    · rw [distOn.eq_def] at hr
      simp only [loggedV, PMF.mem_support_bind_iff] at hr
      obtain ⟨y, -, hr⟩ := hr
      exact ih _ _ _ h r hr

def BadV (l : List Entry) : Prop := ∃ e ∈ l, e.2 ∈ rareH e.1 ∨ e.2 ∈ rareGP e.1
def markV : (z : Point) → z.Ans → (Fin 3 × Bytes) ⊕ Point
  | .inr (.hash _), v => .inl (0, List.ofFn v)
  | .inl (.h _), v => .inl (1, take 64 v)
  | .inr (.g l y), v => if l = label "seed" then .inl (2, Stream.read v 0 192) else .inr (.inr (.g l y))
  | z, _ => .inr z
def ClashV (l : List Entry) : Prop := ∃ e ∈ l, ∃ e' ∈ l, e.1 ≠ e'.1 ∧ markV e.1 e.2 = markV e'.1 e'.2
end Refine.MoulinMajorityFull.Level
