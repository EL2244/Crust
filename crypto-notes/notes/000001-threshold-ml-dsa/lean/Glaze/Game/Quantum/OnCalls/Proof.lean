import Glaze.Game.Quantum.OnCalls.Statement
import Glaze.Game.OnCalls.Main
import Glaze.Game.Quantum.Proof.Wire.Played
/-! # Calls in superposition, at single calls of the hash: the proofs -/
noncomputable section
namespace Glaze.Game.Quantum.OnCalls
open Common hiding Vec
open Common.Hop Function Classical _root_.Quantum _root_.Quantum.Lifting OnEngine Joining Tossing
open Moulin.Engine (Setup Face After Piece)
open MoulinUnaided.EngineWire (Suite)
open MoulinUnaided.EngineWire.Bytes (Format toCalls Tested.tests speaks_iff swapped)
open JointTest.Quantum.Proof (plain_run profile_plain)

section
variable {G : Setup} {α X B : Type} {F : Face G} (Φ : Suite G) (K : After F α) (V : Format G X B) (h : B → Piece)
attribute [local irreducible] PMF.uniformOfFintype keeps Prog.serve in
theorem calling_run (D) : (plain (calling Φ K V h)).run D () = toCalls K V h (D ()) := by
  refine (congrFun (plain_run (calling Φ K V h) D) ()).trans ?_
  simp only [_root_.Quantum.Code.run, calling, toCalls, pure_bind]
theorem profile_calling : (plain (calling Φ K V h)).Profile Sum.isLeft (fun _ => true) id := profile_plain <| by
  rintro (x | x) s hx
  exacts [.inr ⟨x, id, rfl, rfl⟩, nomatch hx]
end
theorem summed_le {p s s' z c e : ℝ} (a : Summed p s z c e) (b : s ≤ s') : Summed p s' z c e := by unfold Summed at a ⊢; linarith

theorem term : Term := fun _ _ _ _ _ Φ _ _ _ _ _ X B V h bytes a => (Game.OnCalls.Main.wire _ Φ X B V h bytes _ _ _ _ _).1 a
theorem solver : Solver := fun _ _ _ _ _ Φ _ _ _ ν _ _ _ V h =>
  ⟨fun A => ⟨by rw [composes, calling_run, run_opened], by rw [composes, calling_run]; exact ((unrolled_same Φ _ _ A).serve _ _).left _⟩,
    fun _ _ _ _ => ⟨fun u => runs ν u (Pass.profile_comp profile_opened (profile_calling Φ _ V h)) le_rfl,
      fun u => solver_runs ν u (Pass.profile_comp solver_unrolled (profile_calling Φ _ V h)) le_rfl le_rfl⟩⟩
theorem met_of (covered : AllCovered) : Met := fun Γ P M C R Φ A _ _ V c l a => by
  have t := (Tested.tests _ _ Φ _ _ V.writing).1 A
  obtain ⟨𝒜, e, u⟩ := covered Γ P M C R Φ _ c l fun x => ⟨((t x).2.2 _ _).2 (a x).1, ((t x).2.2 _ _).2 (a x).2⟩
  exact ⟨𝒜, e, u, fun x => e ▸ speaks_iff.1 (t x).1⟩
theorem closedSummed_of (closed : Tossing.ClosedSummed) : ClosedSummed := by
  intro reciprocal root starts ρ row L Qa Qs a b Γ n P oneKey C R Qr Φ r U j Z O _ ν 𝒜 q d c l m X B V h bytes form sub u mail c1 c2 c3 c4 c5 c6 c7 c8 A K
  have t := term _ _ _ C R Φ r Z O ν 𝒜 X B V h bytes form
  exact summed_le (closed reciprocal root starts ρ row L Qa Qs a b oneKey C R Qr Φ r U j Z O ν 𝒜 q d c l m sub u mail c1 c2 c3 c4 c5 c6 c7 c8)
    ((le_add_of_nonneg_right (sub_nonneg.2 t)).trans_eq (by rw [swapped]; ring))
theorem at228_of (closed : At228.Quantum.Tossing.ClosedSummed) : At228.Quantum.Tossing.OnCalls.ClosedSummed := by
  intro reciprocal root starts ρ row L Qa Qs a b Γ n P oneKey C R Qr Φ r U j Z O _ ν 𝒜 q d c l m X B V h bytes form sub u mail c1 c2 c3 c4 c5 c6 c7 c8 A K
  have t := term _ _ _ C R Φ r Z O ν 𝒜 X B V h bytes form
  exact summed_le (closed reciprocal root starts ρ row L Qa Qs a b oneKey C R Qr Φ r U j Z O ν 𝒜 q d c l m sub u mail c1 c2 c3 c4 c5 c6 c7 c8)
    ((le_add_of_nonneg_right (sub_nonneg.2 t)).trans_eq (by rw [swapped]; ring))
end Glaze.Game.Quantum.OnCalls
