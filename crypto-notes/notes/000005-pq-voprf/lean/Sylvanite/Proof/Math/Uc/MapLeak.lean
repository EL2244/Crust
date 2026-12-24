import Sylvanite.Spec.Uc.Claims
import Sylvanite.Proof.Math.Uc.Tie
/-! The ideal world when the leakage is shown through a function. -/
namespace Sylvanite.Final.Uc
open Model
open Sylvanite.Comp hiding pure
variable {Q O Leak Leak' α : Type} {R : Q → Type} {free : Q → Prop} {M : Model Q R} {W : World Q R O}
  (S : Scheme Q R Leak) (f : Leak → Leak') (X : Simulator M W Leak)

theorem sim_mapLeak (q : SimQ) (s) :
    sim (X.mapLeak f) (.inr q) s = Prod.map (q.relabel f) id <$> sim X (.inr q) s := by
  simp only [sim, map_def, bind_assoc', pure_bind', sim_bind, sim_pure]; rfl

theorem functionality_mapLeak (v lim) (q : Call free) (s) :
    functionality (S.mapLeak f) (X.mapLeak f) v lim q s =
      Prod.map (q.relabel f) id <$> functionality S X v lim q s := by
  obtain ⟨t, g⟩ := s
  rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [functionality, sim_mapLeak, map_def, bind_assoc', pure_bind', pure_def]
  case hash | key | load => rfl
  case corrupt | upkeep => split_ifs <;> rfl
  case eval | value | check =>
    split_ifs; · rfl
    simp only [bind_assoc']
    refine congrArg _ (funext fun ⟨⟨l, ok⟩, s⟩ => ?_)
    cases ok <;> simp [SimQ.relabel, Call.relabel]
  case start =>
    split; · rfl
    simp only [bind_assoc']; rfl
  case finish =>
    split; · rfl
    split_ifs; · rfl
    all_goals
      simp only [bind_assoc']
      refine congrArg _ (funext fun ⟨⟨l, d⟩, s⟩ => ?_)
      simp only [Prod.map, SimQ.relabel, id]
      first | rfl | (split <;> simp only [bind_assoc', pure_bind'] <;> rfl)

theorem ideal_mapLeak (v lim) (Z : Env M free Leak' α) :
    ideal (S.mapLeak f) (X.mapLeak f) v lim Z = ideal S X v lim (seeing (Call.relabel f) Z) := by
  rw [ideal, ideal, seeing, sim_subst]; congr 3; funext q s
  cases q with
  | inl q => exact (bind_pure' _).symm
  | inr q =>
    refine (functionality_mapLeak ..).trans ?_
    simp only [call, map_def, ask_bind, sim_query, sim_pure]; rfl

end Sylvanite.Final.Uc
