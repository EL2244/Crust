import Refine.SeedEngineFirm.Proof.Slots
/-! # Draws with no rejection -/
namespace Refine.SeedEngineFirm.Laws
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngineFirm.Slots
open Refine.Mldsa (Gives)

/-- An element takes b bytes of each tape, so the weights and the coin of a level have a value, and the call draw of the code returns. -/
def Fixed {R T : Type} [CommRing R] (C : Field R T) (draw : mldsa.keccak.Stream → Result (T × mldsa.keccak.Stream)) (b : ℕ) : Prop := ∀ τ i,
  (∀ n, ∃ l, C.draw τ n i = some (l, i + b * n) ∧ l.length = n) ∧
  (∀ P t x stars σ l, (first C P t x stars τ i).isSome ∧ (fold C P t σ x l τ i).isSome) ∧
  ∀ st, Gives st τ i → draw st ⦃ a st' => (∀ z ∈ C.draw τ 1 i, C.el a = z.1.getD 0 0) ∧ Gives st' τ (i + b) ⦄
/-- This holds in K and in the check rings over 2^n. -/
def Draws : Prop := Words64 → Fixed fieldK k.K.draw 32 ∧ ∀ m n, Fixed (fieldL m n) (lam.Lam.draw · 22#usize) 704

theorem fixed {R T : Type} [CommRing R] {C : Field R T} {draw b} (d : Slots.Draws C draw)
    (h : ∀ τ i n, ∃ l, C.draw τ n i = some (l, i + b * n) ∧ l.length = n) : Fixed C draw b := fun τ i => by
  refine ⟨h τ i, fun P t x stars σ l => ⟨?_, ?_⟩, fun st g => ?_⟩
  · obtain ⟨_, e, -⟩ := h τ i (before C P t (order t).length); simp [first, weights, e]
  · obtain ⟨_, e, -⟩ := h τ i 1; simp [fold, e]
  · obtain ⟨z, e, -⟩ := h τ i 1
    exact spec_mono (d st τ i z _ g e) fun ⟨_, _⟩ k => ⟨fun _ m => Option.some.inj (e.symm.trans m) ▸ k.1.2, by simpa using k.2⟩
theorem draws : Draws := fun W =>
  ⟨fixed drawsK fun _ _ _ => ⟨_, rfl, by simp⟩, fun m n => fixed (drawsL W m n) fun _ _ _ => ⟨_, rfl, by simp [drawn]⟩⟩

end Refine.SeedEngineFirm.Laws
