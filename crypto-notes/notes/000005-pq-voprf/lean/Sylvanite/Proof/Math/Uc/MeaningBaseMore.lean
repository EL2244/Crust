import Sylvanite.Proof.Math.Uc.MeaningBase
import Sylvanite.Proof.Defs.Uc.Notes
/-!
The handler for a wrapped environment in the ideal world, and a step of the simulator that reads only the corrupt keys
and the tickets and changes only the tickets.
-/
namespace Sylvanite.Final.Uc
open Model
open Sylvanite.Comp hiding pure
variable {Q O : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}
  {W : World Q R O} (X : Simulator M W Leak) {free : Q → Prop} {α : Type}

/-- The handler for a wrapped environment. -/
def wrapStep {G σ : Type} {RG : G → Type} (v : Bool) (lim : ℕ∞)
    (k : ∀ q, σ → Env M free Leak (RG q × σ)) : ∀ q : (M.E ⊕ Q) ⊕ G, σ × X.σ × Fn →
    W.M.Prog (SumR (SumR M.RE R) RG q × (σ × X.σ × Fn))
  | .inl q, s => (fun o => (o.1, s.1, o.2)) <$> sim X (.inl q) s.2
  | .inr q, s => (fun o => (o.1.1, o.1.2, o.2)) <$> (k q s.1).sim (idealStep S X v lim) s.2

theorem sim_wrap {G σ : Type} {RG : G → Type} (v lim) (k : ∀ q, σ → Env M free Leak (RG q × σ))
    (A : M.Adv G RG α) (s : σ) (t : X.σ × Fn) :
    (wrap k A s).sim (idealStep S X v lim) t =
      (fun o => ((o.1, o.2.1), o.2.2)) <$> A.sim (wrapStep S X v lim k) (s, t) := by
  rw [wrap_eq, sim_sim]; congr 2; funext q s
  cases q with
  | inl q => simp [wrapH, wrapStep, alone_ask, idealStep, map_def]
  | inr q => rfl

abbrev Tickets := ℕ → Bytes → ℕ

/-- A step of the simulator, on the corrupt keys and the tickets alone. -/
def simT (q : (M.E ⊕ Q) ⊕ SimQ) (t : X.σ) (cor : List ℕ) (tk : Tickets) :
    W.M.Prog (SumR (SumR M.RE R) (SimQ.Ans Leak) q × X.σ × Tickets) :=
  (fun o => (o.1.1, o.1.2, o.2.tickets)) <$> (X.step q t).sim access { corrupt := cor, tickets := tk }

/-- The simulator reads only the corrupt keys and the tickets, and changes only the tickets. -/
theorem sim_eq (q) (t : X.σ) (f : Fn) : sim X q (t, f) =
    (fun o => (o.1, o.2.1, { f with tickets := o.2.2 })) <$> simT X q t f.corrupt f.tickets := by
  rw [sim, sim_access_frame, simT]
  simp only [map_def, bind_assoc', pure_bind']

end Sylvanite.Final.Uc
