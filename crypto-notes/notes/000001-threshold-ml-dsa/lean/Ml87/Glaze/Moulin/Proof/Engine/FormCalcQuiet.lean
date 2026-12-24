import Ml87.Glaze.Moulin.Proof.Engine.BaseFlow
import Ml87.Glaze.Moulin.Proof.Engine.FormProg
-- A copy of `Moulin.Proof.Engine.FormCalcQuiet`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
variable {G : Setup} {α β ι : Type}
attribute [local irreducible] family elt Quiet
theorem quiet_lift {q : PartyProg G α} (hq : Quiet q) : Quiet (OptionT.lift q : Steps G α).run := hq.bind fun _ => .pure _
theorem quiet_pure (a : α) : Quiet (pure a : Steps G α).run := .pure _
theorem quiet_guard (P : Prop) {_ : Decidable P} : Quiet (guard P : Steps G Unit).run := by
  unfold guard; split <;> exact .pure _
theorem quiet_bind {p : Steps G α} {f : α → Steps G β} (hp : Quiet p.run) (hf : ∀ a, Quiet (f a).run) :
    Quiet (p >>= f).run := hp.bind fun | none => .pure _ | some a => hf a
theorem quiet_toss : Quiet (toss (G := G)).run := quiet_lift (.unif _)
theorem quiet_grid (s : ℝ) : Quiet (grid (G := G) s) := (Quiet.draw _).map _
theorem hidden_lift [Fintype ι] (d : ι → ℕ) (a : ℕ) (l : Dist) (μ : List ℝ) :
    ∃ q : PartyProg G (Hidden d), Quiet q ∧ hidden d a l μ = OptionT.lift q :=
  ⟨_, (Quiet.family fun _ => .draw _).bind fun _ => (Quiet.family fun _ => .family fun _ => quiet_grid _).bind fun _ =>
    (Quiet.family fun _ => .below _).bind fun _ => (Quiet.family fun _ => .draw _).bind fun _ => .pure _, rfl⟩
theorem hint_lift {κ : Type} [Fintype ι] [Fintype κ] {d : ι → ℕ} (h : Hidden d) (j : ℕ) (l : Dist) (d' : κ → ℕ)
    (f : (ι → O) → κ → O) : ∃ q : PartyProg G (κ → O), Quiet q ∧ h.hint j l d' f = OptionT.lift q :=
  ⟨_, (Quiet.family fun _ => quiet_grid _).bind fun _ => (Quiet.family fun _ => .draw _).map _, rfl⟩
attribute [local irreducible] hidden Hidden.hint
theorem quiet_hidden [Fintype ι] (d : ι → ℕ) (a : ℕ) (l : Dist) (μ : List ℝ) : Quiet (hidden (G := G) d a l μ).run := by
  obtain ⟨q, hq, h⟩ := hidden_lift (G := G) d a l μ; rw [h]; exact quiet_lift hq
theorem quiet_covers : Quiet (covers (G := G)).run := quiet_hidden _ _ _ _
theorem quiet_times [Fintype ι] {d : ι → ℕ} (h : Hidden d) (j : ℕ) (γ : O) : Quiet (h.times (G := G) j γ).run := by
  obtain ⟨q, hq, h⟩ := hint_lift (G := G) h j (.wide 3 0) d (γ • ·); unfold Hidden.times; rw [h]; exact quiet_lift hq
theorem quiet_cube (Λ : ℕ) : Quiet (interval (G := G) Λ) := .cube Λ
theorem quiet_flat : Quiet (flat : PartyProg G (Field G → O)) := .flat
theorem quiet_secrets (j : Party G) (l : Dist) : Quiet (secrets j l) := .secrets j l
theorem quiet_drawn (j : Party G) : Quiet (drawn j) := .drawn j
theorem quiet_drawYm : Quiet (drawYm (G := G)) := .family fun _ => .family fun _ => .draw _
theorem quiet_drawCu : Quiet (drawCu (G := G)) := .family fun _ => .family fun _ => .cube _
theorem quiet_drawGa : Quiet (drawGa (G := G)) := .family fun _ => .family fun _ => .draw _
theorem quiet_drawGm : Quiet (drawGm (G := G)) := .family fun _ => .elt _ (.below _)
theorem quiet_drawCube : Quiet (drawCube (G := G)) := .family fun _ => .elt _ (.cube _)
theorem quiet_drawList (k d : ℕ) (l : Dist) : Quiet (drawList (G := G) k d l) := .family fun _ => .elt _ (.draw _)
theorem quiet_drawCover (l : Dist) : Quiet (drawCover (G := G) l) := .family fun _ => .elt _ (.draw _)
theorem quiet_drawLoose : Quiet (drawLoose (G := G)) :=
  (Quiet.unif _).bind fun _ => (Quiet.family fun _ => .draw _).bind fun _ => .pure _
theorem quiet_draws : Quiet (draws (G := G)).run :=
  quiet_bind (quiet_lift (quiet_drawList _ _ _)) fun _ => quiet_bind (quiet_lift (quiet_drawList _ _ _)) fun _ =>
  quiet_bind (quiet_lift (quiet_drawList _ _ _)) fun _ => quiet_bind (quiet_lift quiet_drawLoose) fun _ =>
  quiet_bind quiet_covers fun _ => quiet_bind (quiet_lift .flat) fun _ => quiet_pure _
end Moulin.Engine.Hiding
