import Graupel.ReadsOn.Statement
import Graupel.Proof.Top.OutMu
import Graupel.Proof.Challengers
import Fips204.ReadsOn.Proof.More
noncomputable section
namespace Graupel.ReadsOn
open Common Common.Hop Common.Threshold _root_.ReadsOn
open Graupel.Out.Mu (calls_serveBy isH calls_step isHO calls_deal calls_verify)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)

theorem marks : hash.isH = isHO := funext fun z => by cases z <;> rfl
theorem calls_answer (x : Move (scheme F T N)) (g) : Law.Calls isHO ((model F T N).answer x g) (if x.isOracle then 1 else 1792) := by
  rcases x with z | ⟨i, run, y⟩ | i | ⟨_, y⟩
  · exact Law.calls_map.2 (calls_one _)
  · show Law.Calls isHO _ 1792
    simp only [Model.answer]
    split_ifs with h
    · refine calls_add (n := 0) (m := 1792) (calls_sample _) fun _ => calls_add (n := 1792) (m := 0) ?_ fun _ => calls_pure _
      refine calls_serveBy (c := Sum.elim isHO fun _ => false) (fun x u => ?_) ?_ _
      · rcases x with z | e
        exacts [Law.calls_map.2 (calls_call _ le_rfl), e.elim]
      · refine (one_mul 1792) ▸ calls_via (c := isHO) ?_ fun _ => calls_call _ (one_mul _).ge
        cases input (g.state i).secrets y
        · trivial
        · refine Law.calls_map.2 ((one_mul 1792) ▸ calls_via (calls_step _ _ _) fun x => ?_)
          rcases x with z | _ | _
          · exact calls_call _ (le_of_eq (by cases z <;> rfl))
          all_goals trivial
    · trivial
  · trivial
  · exact y.elim
theorem calls_goal (moment a g) : Law.Calls isHO (goal F T N moment a g) 4 :=
  calls_add (m := 0) (calls_add (m := 0) (calls_add (m := 0) (calls_verify ..) fun _ => trivial) fun _ => trivial) fun _ => trivial
theorem step : Step := fun moment E F T N C A qH M h => by
  refine within_random hash ?_ le_rfl
  rw [marks]
  unfold run Model.game Model.play
  rw [LawfulMonad.bind_assoc]
  refine calls_le (n := 0) (Law.calls_map.2 (calls_deal F T N)) (fun d => calls_serve' (calls_answer F T N) (h _).1 (h _).2 _ (t := 4) fun y => ?_) (by omega)
  exact calls_goal ..
theorem lead_of (h : FromLweAndLattices) : Lead := fun moment E F T N C ε A qH M a b c d e f =>
  (step moment E F T N C A qH M f).mono (add_le_add (h moment E F T N C ε A qH M a b c d e f) le_rfl)
open Classical in
theorem chance_model {τ O α} {RO : O → Type} {S : Scheme τ O RO} (M : Model S) (ν C) (win : Goal S α) (A : Threshold.Adversary S α)
    {shown : (τ.Id → S.State) → τ.Id → Option S.State} (e : ∀ s i, shown s i = if i ∈ C then some (s i) else none) :
    (Game.on ν ((fun d => ((d.1, shown d.2.1), (⟨⟨d.1, C.toList.map .corrupt⟩, d.2.1, d.2.2⟩ : Config S))) <$> S.setup)
      M.answer fun a g => (fun b : Prop => decide b) <$> win a g).chance A = M.adv (.random ν) C win A := by
  obtain rfl := funext₂ e
  rw [chance_on, Model.adv, Env.Pr, Env.law_random, ← Solver.lazy_decide]
  simp only [Hop.play, Model.game, Model.play, bind_map_left, _root_.map_bind, LawfulMonad.bind_assoc]
theorem game_eq (moment C) (A : Adversary F T N) : (game F T N moment C).chance A = forge F T N moment C A :=
  chance_model (model F T N) Oracle.dist C (goal F T N moment) A (shown := fun s i => if i ∈ C then some (s i) else none) fun _ _ => by congr
theorem quantum_of (u : QuantumFromLweAndLattices) : Quantum := fun moment E F T N C ε B q d h M a b c e f hq hM => by
  refine ⟨game_eq .., WithinGames.mono (within_on hash (w := 1792) (fun x hx => ?_) ?_ (fun x g hx => ?_) (fun y g => ?_)
    ((meets _ _ _ _ Move.isOracle).2 B q d h hq) hM) (add_le_add ((game_eq ..).trans_le (u moment E F T N C ε B q d h M a b c e f hq hM))
      (max_eq_right (sq_nonneg _)).le)⟩
  · cases x with
    | oracle z => exact ⟨z, id, fun _ => rfl⟩
    | _ => cases hx
  all_goals rw [marks]
  · exact Law.calls_map.2 (Law.calls_map.2 (Law.calls_mono (calls_deal F T N) (Nat.zero_le _)))
  · simpa [hx] using calls_answer F T N x g
  · exact Law.calls_map.2 (Law.calls_mono (calls_goal ..) (by omega))
end Graupel.ReadsOn
