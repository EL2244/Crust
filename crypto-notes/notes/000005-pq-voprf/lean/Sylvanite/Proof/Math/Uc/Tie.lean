import Sylvanite.Spec.Uc.Claims
import Sylvanite.Proof.Math.Protocol.ConcreteSmall
import Sylvanite.Spec.Uc.Functionality
import Sylvanite.Proof.Math.Final.TransferFamily
import Sylvanite.Proof.Math.Final.TransferLeak
/-! The real world under refinement and under a change of leakage. -/
open ENNReal MeasureTheory
namespace Sylvanite.Final.Uc
open Model
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {M : Model Q R} {H : ∀ q, R q} {Leak Leak' α : Type}
  {free : Q → Prop} {S S' : Scheme Q R Leak}

theorem parties_lift (ρ : S.Refines S' H) (lim) (q : Call free) (s s')
    (h : ρ.Srvs s.1 s'.1 ∧ ρ.Clis s.2 s'.2) :
    Lift (fun o o' => o.1 = o'.1 ∧ ρ.Srvs o.2.1 o'.2.1 ∧ ρ.Clis o.2.2 o'.2.2) 0
      ((parties S lim q s).eval H) ((parties S' lim q s').eval H) := by
  cases q <;> simp only [parties, eval_map]
  case hash => exact Lift.map_iff (Lift.refl _ fun _ _ => ⟨rfl, h⟩)
  case cli q => exact Lift.map_iff ((ρ.clients lim q _ _ h.2).mono (fun _ _ x => ⟨x.1, h.1, x.2⟩) le_rfl)
  all_goals exact Lift.map_iff ((ρ.servers _ _ _ h.1).mono (fun _ _ x => ⟨x.1, x.2, h.2⟩) le_rfl)

/-- A scheme and its refinement give one real world when the hash function is `H`. -/
theorem real_refines (ρ : S.Refines S' H) (hM : M.Fixed H) (lim) (Z : Env M free Leak α) :
    real S lim Z = real S' lim Z := by
  rw [real, real, run_map', run_map']
  exact Lift.eq_of (run_lift_of fun t => (hM.serve_lift _ (parties_lift ρ lim) Z
    (s := ({}, {})) (s' := ({}, {})) ⟨ρ.srvs_init, ρ.clis_init⟩ t).mono (fun _ _ x => x.1) le_rfl)
    fun _ _ x => x

/-- The same in a model that averages over functions under which the refinement holds. -/
theorem real_pointwise {ok} (p : M.Pointwise ok) (ρ : ∀ H, ok H → Nonempty (S.Refines S' H)) (lim)
    (Z : Env M free Leak α) : real S lim Z = real S' lim Z :=
  p.run_eq fun H h _ e t => by
    have := real_refines (M := M.at H e t) (ρ H h).some (.at e t) lim Z
    have r := fun T : Scheme Q R Leak =>
      serve_re (M := M) (PMF.pure t) (M.at H e t).step (parties T lim) Z ({}, {})
    rw [← r, ← r]; exact this

theorem mapLeak_parties (f : Leak → Leak') (lim) (q : Call free) (s) :
    parties (S.mapLeak f) lim q s = Prod.map (q.relabel f) id <$> parties S lim q s := by
  cases q <;>
    simp only [parties, Scheme.mapLeak_servers, Scheme.mapLeak_clients, map_def, bind_assoc'] <;> rfl

theorem real_mapLeak (f : Leak → Leak') (lim) (Z : Env M free Leak' α) :
    real (S.mapLeak f) lim Z = real S lim (seeing (Call.relabel f) Z) := by
  rw [real, real, serve_seeing]; congr 3; funext q s; exact mapLeak_parties f lim q s

end Sylvanite.Final.Uc
