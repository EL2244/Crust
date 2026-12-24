import Graupel.Reshare.Refused.Proof.Generated
import Graupel.Reshare.Refused.Statement.Joins
import Graupel.Keygen.Joins.Forms.Main
/-! # The bounds after all rounds of key generation -/
noncomputable section
namespace Graupel.Reshare.Refused.Joins
open Classical Finset Function Common Common.Threshold Graupel.Keygen.Joins Graupel.Reshare.Joins
open Graupel.Keygen.Links.Trim (leaves_seq leaves_all)
open Common (Layer Game)
open AfterKeygen (relog reevent)
open Strong (Win pointGoal Generated.course)
open Strong.Control.Generated (same_real)
variable {E : Evaluator} {L : Line} {kem : Kem} {α : Type}

theorem refused_step (F : Prims E L kem.CT) (no o : Output ⊕ Reply kem.CT) (n i r)
    (x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT) : Event.Refused (S := scheme F) no (.step i r x o n) ↔
      (∃ h c a, x = .inl (.reshare h c a)) ∧ o = no ∧ n = [] := by
  rcases x with (_ | _ | _ | _ | _) | x
  case inl.reshare => exact ⟨fun a => ⟨⟨_, _, _, rfl⟩, a⟩, fun a => a.2⟩
  all_goals exact ⟨False.elim, fun ⟨⟨_, _, _, e⟩, _⟩ => nomatch e⟩
theorem refused_reevent (F F' : Prims E L kem.CT) (no : Output ⊕ Reply kem.CT) (e : Event (scheme F')) :
    Event.Refused (S := scheme F) no (reevent F e) ↔ Event.Refused (S := scheme F') no e := by
  rcases e with ⟨i, r, x, o, n⟩ | i
  · exact (refused_step F no o n i r x).trans (refused_step F' no o n i r x).symm
  · exact ⟨False.elim, False.elim⟩
theorem filter_map' {β γ : Type} (f : β → γ) {p : γ → Prop} {q : β → Prop} (h : ∀ a, p (f a) ↔ q a) (l : List β) :
    (l.map f).filter (fun e => ¬ p e) = (l.filter fun e => ¬ q e).map f := by
  rw [List.filter_map]
  simp only [Function.comp_def, h]
theorem heeded_relog (F F' : Prims E L kem.CT) (w : Log (scheme F')) :
    (relog F w).heeded (Sum.inr Reply.refused) = relog F (w.heeded (Sum.inr Reply.refused)) := by
  have := filter_map' (reevent F) (refused_reevent F F' (Sum.inr Reply.refused)) w.events
  unfold Log.heeded relog
  dsimp only
  exact congrArg (Log.mk (S := scheme F) _) this
theorem blank_heeded {win : Win E L kem α} (b : Blank win) : Blank (heeded win) := fun F l a =>
  ⟨fun F' s w => (congrArg (fun v => win F l a (reseeded s v)) (heeded_relog F F' w)).trans ((b F l a).1 F' s _),
    fun _ => (b F l a).2 _⟩
attribute [local irreducible] collision Layer.run advantage Game.chance rungs prfs Quantum.Code.run in
theorem unforgeable : Unforgeable := fun c E L kem F C blind fit x hx y hy z hz ε pos correct fits => by
  obtain ⟨same, one, many⟩ := hashes E L kem F C
  have sum {a a' b : ℝ} (h : a ≤ a') (q : ℕ → Prog (PrfAsk L kem.CT) PrfAsk.Ans Bool) :
      a + b + ∑ level ∈ {1, 2, 4, 5, 6}, advantage (prfs (rehashed F)) (q level) ≤
        a' + b + ∑ level ∈ {1, 2, 4, 5, 6}, advantage (prfs F) (q level) := by rw [same]; linarith
  refine ⟨secure_of Keygen.Joins.Main.carries (steps blind fit (blank_heeded blank_plain)) fun _ B qH M w => ?_,
    fun n => secure_of Keygen.Joins.Main.carries (steps blind fit (blank_heeded blank_points)) fun _ B qH M w => ?_⟩
  · have top : AfterKeygen.Solver.UnforgeableWith x y := hy.elim (fun h => ((ideal_keygen_from_standard x hx).1 y h).1)
      fun ⟨_, _, _, a, b, e⟩ => e ▸ (ideal_keygen_from_standard x hx).2 _ _ _ a b
    refine (Generated.success_eq _ _).le.trans ((same_real _ _).le.trans (le_trans ?_ ((top E L kem _ C ε _ qH M fits pos correct
      fun y => ⟨Generated.run_law' (w y).1, Generated.run_law' (w y).2⟩).trans (bound_outer ?_))))
    · cases c
      exacts [answered_after_ideal_keygen .., le_rfl]
    have cca := ideal_keygen_from_cca E L kem (rehashed F) C ((Generated.sieve _ C).run (Reshare.Joins.staged B))
    obtain rfl | ⟨ρ, rfl⟩ := hz
    · exact sum (one _) _
    · exact (cca.2 ρ _ cca.1).1.trans (sum (one _) _)
  · have top : Strong.Generated.UnforgeableWith x y := hy.elim (fun h => ((by_points_from_standard_after_ideal_keygen x hx).1 y h).1)
      fun ⟨_, _, _, a, b, e⟩ => e ▸ (by_points_from_standard_after_ideal_keygen x hx).2 _ _ _ a b
    refine (Generated.success_eq _ _).le.trans (le_trans ?_ ((top E L kem _ C ε ((Generated.sieve _ C).run (Reshare.Joins.staged B)) qH M n fits pos correct
      fun y => ⟨Generated.run_law' (w y).1, Generated.run_law' (w y).2,
        Generated.run_leaves' (leaves_seq (leaves_all _) fun _ _ => List.length_take_le ..)⟩).trans (add_le_add_right ?_ _)))
    · cases c
      exacts [by_points_readings_after_ideal_keygen.2 .., le_rfl]
    have cca := Strong.Generated.fromCca E L kem (rehashed F) C n ((Generated.sieve _ C).run (Reshare.Joins.staged B))
    obtain rfl | ⟨ρ, rfl⟩ := hz
    · exact bound_outer (sum (many ..) _)
    · exact (cca.2.1 ρ _ cca.1 ..).1.trans (bound_outer (sum (many ..) _))
end Graupel.Reshare.Refused.Joins
