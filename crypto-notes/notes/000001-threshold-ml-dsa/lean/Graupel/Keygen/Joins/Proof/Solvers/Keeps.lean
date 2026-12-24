import Graupel.Keygen.Joins.Statement.Counts
import Graupel.Turns.Keys.Proof.Relay
/-! # The counts of the adversaries that the bounds of the forms name -/
noncomputable section
namespace Graupel.Keygen.Joins
open Classical Common Common.Threshold Turns Turns.Keys
variable (hC : Links.Joins.Own.Counts)
section
variable {E : Evaluator} {Aux Mark O X Y α : Type} {RO : O → Type} {S : Scheme (terms Aux Mark) O RO} {T N : ℕ} {C : Finset Party}
  {c : Joins.Count}
include hC
theorem Form.keeps {P : Joins.Form E S X Y α} (h : P.Staged T N C c) : P.Keeps T N C c (Keys.Bounded .ideal) :=
  fun R J loads Q L n qH q₂ M m q₁ K₀ κ σ _ _ _ party G A Φ s inj b g =>
    (h _ _).2 _ _ (hC T N C R J loads α _ Q L n qH q₂ M m q₁ K₀ κ σ party G A Φ s inj b g)
theorem Form.keeps_held {P : Joins.Form E S X Y α} {W : OnRequest.Rule S} {K : Dealt S X} (h : (P.held W).Staged T N C c) :
    (P.held W).Keeps T N C c fun A => Keys.Bounded .ideal ((Keys.relay K .ideal W).run A) :=
  fun R J loads Q L n qH q₂ M m q₁ K₀ κ σ _ _ _ party G A Φ s inj b g => BoundedHeld.relay fun x =>
    have u := Form.keeps hC h R J loads Q L n qH q₂ M m q₁ K₀ κ σ party G A Φ s inj b g x
    ⟨u.1, (Proof.Whole.costs_of_calls (d := 1) (w := fun x => (!isOracle .ideal x).toNat) u.2 fun _ => (one_mul _).ge).calls (fun x => by
      rcases x with ((_ | _ | _ | _) | _) | _ <;> first | exact le_rfl | exact Bool.toNat_le _) |> (Law.calls_mono · (one_mul _).le)⟩
end
include hC
theorem Signing.keeps_of (h : Signing.Staged) : Signing.Keeps := fun c E F T N C b f => have u := h c E F T N C b f
  ⟨Form.keeps hC u.1, Form.keeps_held hC u.2.1, fun form n => ⟨Form.keeps hC (u.2.2 form n).1, Form.keeps_held hC (u.2.2 form n).2⟩⟩
theorem Crews.keeps_of (h : Crews.Staged) : Crews.Keeps := fun c E F Z C b f => have u := h c E F Z C b f
  ⟨Form.keeps hC u.1, Form.keeps_held hC u.2.1, fun form n => ⟨Form.keeps hC (u.2.2 form n).1, Form.keeps_held hC (u.2.2 form n).2⟩⟩
theorem Tokens.keeps_of (h : Tokens.Staged) : Tokens.Keeps := fun c E F Z C b e f => have u := h c E F Z C b e f
  ⟨Form.keeps hC u.1, fun form n => Form.keeps hC (u.2 form n)⟩
theorem flatKeeps_of (h : Flat.Tamper.Joins.Staged) : FlatKeeps :=
  fun E F T N C e R J loads Q L n qH q₂ M m q₁ K₀ κ σ _ _ _ party G A Φ s inj b g =>
    (h E F T N C _ _ e).2 _ _ (hC T N C R J loads _ _ Q L n qH q₂ M m q₁ K₀ κ σ party G A Φ s inj b g)
theorem movingKeeps_of (h : Reshare.Joins.Staged) : MovingKeeps := fun c E L kem F C e f => have u := h c E L kem F C e f
  ⟨fun R J loads Q L' n qH q₂ M m q₁ K₀ κ σ _ _ _ party G A Φ s inj b g =>
    (u.1 _ _).2 _ _ (hC _ _ _ R J loads _ _ Q L' n qH q₂ M m q₁ K₀ κ σ party G A Φ s inj b g),
  fun k R J loads Q L' n qH q₂ M m q₁ K₀ κ σ _ _ _ party G A Φ s inj b g =>
    (u.2 k _ _).2 _ _ (hC _ _ _ R J loads _ _ Q L' n qH q₂ M m q₁ K₀ κ σ party G A Φ s inj b g)⟩
end Graupel.Keygen.Joins
