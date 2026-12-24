import Block.Active.Keyed.Proof.Screen
import Block.Active.Main
import Block.Active.Plain.Main
/-! # The counts and the figure -/
set_option maxRecDepth 8000
set_option linter.all false
noncomputable section
namespace MoulinBlock.Active.Keyed
open MoulinUnaided.Active.Keyed (Fine any map_congr)
open MoulinUnaided (Octets Bits)
open Common Common.Threshold Common.Channels Moulin Classical Function Block Block.Joined
open MoulinBlock.EngineWire (Limits Read)
open MoulinBlock.EngineWire.Keyed (good Noted)
open MoulinUnaided.Crossed (Side)
open IdealSigner (Oracle)
variable [Params] {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {α β K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
  {party : Fin σ.U → Fin Z.n} {w : Known T σ} {g : Cfg Q T L n}

theorem screen_marks (y : Moved Q T L n κ σ X) (w) : (screen party y w).Calls (off onWire (onWire y)) 0 :=
  (screen_calls _ y w).mono (by rw [off_same rfl]; rfl)
omit [Params] in
theorem counts : Counts := fun Q Z C R T L n α K₀ X κ σ party A k s h m w p d => by
  have c {o m} (h : ∀ x, (A x).Calls o m) (x) : (screened party A x).Calls o m :=
    ((Prog.Calls.serve (k := 1) (screen_calls o) (h x) _).mono (one_mul m).le).map
  have r := Main.refusals Q Z C R T L n K₀ X α κ σ A
  have c' {o m} (h : ∀ x, (A x).Calls o m) (e) (x) : (ruled A x).Calls o m := (r x).2.2 o m e (h x)
  exact ⟨fun b => ⟨c b.oracles, c b.steps, c b.hashes, c b.messages, c b.whole, c b.parts, fun j => c (b.opens j), c b.blocks,
      fun x => (Orderly.serve screen_marks (b.order x) _).map, b.cap⟩,
    fun b => ⟨c' b.oracles fun _ _ _ _ => rfl, c' b.steps fun _ _ _ _ => rfl, c' b.hashes fun _ _ _ _ => rfl, c' b.messages fun e _ _ _ => by cases e <;> rfl,
      c' b.whole fun e _ _ _ => by cases e <;> rfl, c' b.parts fun e _ _ _ => by cases e <;> rfl, fun j => c' (b.opens j) fun _ _ _ _ => rfl,
      fun x => (r x).2.1, fun x => (r x).1, b.cap⟩⟩
theorem numbers {c e} (f : Active.InNumbers c e) : InNumbers c e :=
  fun Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s h m w q d ε ε' r μ b h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₀ Y y win hw => by
  have cs := counts Q Z C R T L n (Forgery τ) K₀ X κ σ party
  refine le_trans ?_ (f Q Z C R T L n K₀ X κ σ party F₀ Ψ _ k s h m w q d ((cs _ k s h m w q d).1 ((cs A k s h m w q d).2 b))
    ε ε' r μ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₀ Y y)
  rcases List.mem_pair.1 hw with rfl | rfl
  · exact (kept Q Z C R T L n _ K₀ X κ σ party F₀ Ψ _ _ (goal_calls _)).le
  · exact (kept Q Z C R T L n _ K₀ X κ σ party F₀ Ψ _ _ early_calls).le.trans (Plain.Main.covered Q Z C R T L n K₀ X κ σ party F₀ Ψ _)
omit [Params] in
theorem figure : Figure := ⟨@numbers .small _ _ Main.figure.1, @numbers .large _ _ Main.figure.2⟩
end MoulinBlock.Active.Keyed
