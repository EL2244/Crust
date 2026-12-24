import Glaze.Game.Quantum.At228.Quantum.Statement.Whole
import Glaze.Game.Quantum.At228.Fixed.Main
import Quantum.Proof.BaseTop
import Glaze.Game.Quantum.Proof.Whole.Sampled
/-! # Samplers against calls in superposition -/
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (Quantal)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Whole
export Glaze.Game.Quantum.Whole (aside_rename calls_served)
end Glaze.Game.At228.Quantum.Whole
noncomputable section
namespace Glaze.Game.At228.Quantum.Whole
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum

variable {Γ : Setting} {Z : Type} {V : Z → Type} {D : Draws Γ.ρ Γ.R}
theorem plays_recast (𝒜 : Quantal (Draws.scheme D) V) (ν) : (recast 𝒜).plays ν = (Draws.recast D) (𝒜.plays ν) := funext fun ⟨pub, st⟩ => by
  refine (congrArg (aside ν) (shadow_serve_eq _ (every_true _ stays_unit) _ ()).symm).trans (aside_rename ν (fun x T => ?_) (fun _ => rfl) _)
  cases x <;> rfl
theorem counts_recast {𝒜 : Quantal (Draws.scheme D) V} {q d h M : ℕ} (c : 𝒜.Counts q d h M) : (recast 𝒜).Counts q d h M := by
  refine ⟨⟨c.1.1, fun x => caps_of_skel (caps_serve _ (c.1.2 _) (fun f s u => (plain_served (k := 1) ?_ u s).mono le_rfl) _) ?_⟩, fun x => ?_⟩
  · rintro ((y | _ | _ | _) | z) s hx
    · exact ⟨.ask (.inl (.oracle y)) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
    any_goals cases hx
    exact ⟨.ask (.inr z) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  · refine (congrArg (Law.Calls _ · h) (skel_served ..)).mpr (calls_served ?_ (c.1.2 _).skel ())
    rintro ((_ | _ | _ | _) | _) _ <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
  · refine (congrArg (Law.Calls _ · M) (skel_served ..)).mpr (calls_served ?_ (c.2 _) ())
    rintro ((_ | _ | _ | _) | _) _ <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
theorem sampled : Sampled := fun Γ P e C n Qr _ _ ν 𝒜 _ _ _ _ row sound e0 e1 meets c =>
  ⟨plays_recast 𝒜 ν ▸ Fixed.Main.redrawn Γ _ C n Qr _ _ _ _ sound (by positivity) (by norm_num) (Fixed.price_nonneg e)
    (Fixed.Main.priced _ row _ P e e0 e1 meets), counts_recast c⟩

end Glaze.Game.At228.Quantum.Whole
