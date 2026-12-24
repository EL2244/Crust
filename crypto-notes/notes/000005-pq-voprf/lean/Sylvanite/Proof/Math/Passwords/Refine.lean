import Sylvanite.Proof.Math.Passwords.Bridge
import Sylvanite.Proof.Math.Final.TransferFamily
/-! The password games do not change when the scheme is replaced by one that it refines. -/
namespace Sylvanite.Pw
open Final Final.Model
variable {Leak G α : Type} {RG : G → Type} {S S' : Scheme Bytes H Leak} {O : Bytes → Block}
  {M : Model Bytes H} (hard : Stretch → Bytes → Bytes → Bytes)

theorem uc_real_refines (ρ : S.Refines S' O) (hM : M.Fixed O) {free} (lim) (Z : Uc.Env M free Leak α) :
    Uc.real S lim Z = Uc.real S' lim Z := by
  have step : ∀ q (s : S.Servers × S.Clients) (s' : S'.Servers × S'.Clients),
      (ρ.Srvs s.1 s'.1 ∧ ρ.Clis s.2 s'.2) →
      Lift (fun o o' => o.1 = o'.1 ∧ ρ.Srvs o.2.1 o'.2.1 ∧ ρ.Clis o.2.2 o'.2.2) 0
        ((Uc.parties (free := free) S lim q s).eval O) ((Uc.parties S' lim q s').eval O) := by
    intro q s s' h
    cases q <;> simp only [Uc.parties, Comp.eval_map]
    case hash => exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, h⟩
    case cli => exact Lift.map_iff ((ρ.clients _ _ _ _ h.2).mono (fun _ _ x => ⟨x.1, h.1, x.2⟩) le_rfl)
    all_goals exact Lift.map_iff ((ρ.servers _ _ _ h.1).mono (fun _ _ x => ⟨x.1, x.2, h.2⟩) le_rfl)
  rw [Uc.real, Uc.real, run_map', run_map']
  exact Lift.eq_of (run_lift_of fun t => (hM.serve_lift _ step Z ⟨ρ.srvs_init, ρ.clis_init⟩ t).mono
    (fun _ _ x => x.1) le_rfl) fun _ _ x => x

theorem Game.play_refines {g : Game G RG α} (hg : g.Linear) (ρ : S.Refines S' O) (hM : M.Fixed O)
    (A : Adv M Leak G RG α) : g.play S hard A = g.play S' hard A := by
  rw [play_eq_real hard S hg, play_eq_real hard S' hg, uc_real_refines ρ hM]

/-- Code that refines `S'` under every hash function plays, on average, the game on `S'`. -/
theorem Game.mean_play {g : Game G RG α} (hg : g.Linear) (N : M.Slices)
    {S : (Bytes → Block) → Scheme Bytes H Leak} (ρ : ∀ O, Nonempty ((S O).Refines S' O))
    (A : Adv M Leak G RG α) (b : Bool) :
    mean (R := H) (fun O => g.play (M := N.slice O) (S O) hard A b) = g.play S' hard A b := by
  rw [Game.play, ← N.mean_apply]
  refine mean_congr fun O => ?_
  rw [Game.play_refines hard hg (ρ O).some (N.fixed O), Game.play]
  congr 2; congr 1; funext ⟨s, l⟩; dsimp only; congr 2; funext q s; rcases q with _ | _ | _ <;> rfl

end Sylvanite.Pw
