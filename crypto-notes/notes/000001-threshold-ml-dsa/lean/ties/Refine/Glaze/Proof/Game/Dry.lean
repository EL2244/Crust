import Refine.Glaze.Proof.Game.Block
/-! # Moves with no draw, and the half of kappa -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting
variable {G : Game} [Kit G] {O : Outside} {Γ : Setting} {κ : Key} {ρ : Ranges} {T : Table G} {i : Party G.ρ}

/-- The source that gives no value. -/
abbrev dry : Source := ⟨fun _ _ => False⟩
theorem Moves.dry {f run x} {s s' : St G} {y}
    (m : May (src := dry) (Ans O Γ T i) (Kit.D.step₂ i run x (s.1, s.2) s.3) ((y, s'.1, s'.2), s'.3)) : Moves O Γ T i f run x s y s' :=
  @May.dry ⟨fun p b => ∃ g ∈ f, Read O G g p b⟩ _ _ _ _ _ _ m
/-- The half of kappa in a kept entry is the dealer's. -/
theorem Keyed.half {s : St G} (K : Keyed O Γ κ i s) {S} (hS : across S (·.val) = κ.set) {h x c e}
    (b : before ((entryOf (G := G) h x).1, c) = κ.before x e) : h = G.Δ.shape (G.Δ.rest s.1.2.2.key S i) := by
  have a : List.ofFn h = κ.kappa.toList.take 128 := by simpa only [before, entryOf, Key.before] using congrArg Before.kappa b
  exact List.ofFn_injective (a.trans (K.lawful S hS).1.symm)

end Refine.Glaze.Play
