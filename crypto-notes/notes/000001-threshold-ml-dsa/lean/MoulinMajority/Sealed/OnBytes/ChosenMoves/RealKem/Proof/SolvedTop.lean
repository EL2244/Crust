import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Solved
/-! # The solver in the game of the KEM -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Solve
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof MoulinMajority.Threshold
open scoped ENNReal
variable {G : Setup} {α β τ : Type} {K : MoulinMajority.Kem} {named : Bool} {W : Wire G} {win : Goal (layered W) α} {fin : α → Seats W → X Bool}

theorem countable_priv : ∀ z, Countable (Two (Priv G) Nothing z) := fun z => by
  rcases z with (z | z) | z
  · exact countable_oracle z
  · cases z <;> infer_instance
  · exact z.elim
abbrev privLaw (G : Setup) : (z : (Oracle G ⊕ Own G) ⊕ Empty) → PMF (Two (Priv G) Nothing z) := laws (laws (Oracle.law G) Own.law) fun e => e.elim
variable (f : Prog Empty Nothing ((Party G → Bytes) × τ)) (h : (x : KemCall G) → τ → Prog Empty Nothing (x.Reply × τ))
/-- A program over the KEM and private values, run on the host h. -/
def spun (p : (Party G → Bytes) → Solving G Bool) := second (V₀ := Priv G) f >>= fun y => Prod.fst <$> (p y.1).serve (Hop.under (Priv G) h) y.2
theorem spun_same {p p' : (Party G → Bytes) → Solving G Bool} (u : ∀ g pk t, fixed g (Prod.fst <$> (p pk).serve (Hop.under (Priv G) h) t) true =
    fixed g (Prod.fst <$> (p' pk).serve (Hop.under (Priv G) h) t) true) :
    lazy (privLaw G) (spun f h p) (fun _ => none) true = lazy (privLaw G) (spun f h p') (fun _ => none) true :=
  have := countable_priv (G := G)
  lazy_same _ fun g => by rw [spun, spun, fixed_bind, fixed_bind, bind_true, bind_true]; exact congrArg _ (funext fun y => u g y.1 y.2)
theorem solver_on (A) : (Game.on (fun e => e.elim) f h fun b _ => pure b).chance ((solver K named W win).run A) = (lazy (privLaw G) (spun f h fun pk =>
    Hop.play ((solver K named W win).first pk) (solver K named W win).host (solver K named W win).last A) (fun _ => none) true).toReal :=
  over_on (solver K named W win) (fun e : Empty => e.elim) f h A
theorem serving_on (C) : (Game.on (fun e => e.elim) f h fun b _ => pure b).chance ((serving K G named).run C) = (lazy (privLaw G) (spun f h fun pk =>
    Hop.play ((serving K G named).first pk) (serving K G named).host (serving K G named).last C) (fun _ => none) true).toReal :=
  over_on (serving K G named) (fun e : Empty => e.elim) f h C
set_option maxHeartbeats 800000 in
theorem solved_on (J : Judges win fin) (A) (dv : τ → Party G → Bytes → Bytes × Bool) (hd : ∀ t j c, h (.dec j c) t = pure (dv t j c, t)) :
    (Game.on (fun e => e.elim) f h fun b _ => pure b).chance ((solver K named W win).run A) =
    (Game.on (fun e => e.elim) f h fun b _ => pure b).chance ((serving K G named).run (thinned (served K fin A))) := by
  rw [solver_on, serving_on]
  refine congrArg ENNReal.toReal (spun_same f h fun g pk t => ?_)
  have := whole_eq (named := named) ⟨g, h, dv, hd⟩ J A pk t
  dsimp only [At.U] at this
  exact this
theorem solved : Solved := fun _ _ _ _ _ _ A _ _ _ _ J => solved_on _ _ J A _ fun _ _ _ => rfl
end MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Solve
