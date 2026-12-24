import Refine.LargeEngine.Proof.Planes.Plain
import Refine.LargeEngine.Proof.Points
import Refine.LargeEngine.Proof.Calls.Numbers
/-! # Calls on values that are not yet tested, and copies -/
noncomputable section
namespace Refine.LargeEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.text (Text)
open seed_engine (Abort)

theorem values_small [Fact Words64] (t : Terms) (σ : Ring) (h : t.slots.val < 2 ^ 61) :
    Terms.values t σ ⦃ r => r.val = t.slots.val * lanes σ ⦄ := by
  have := Calls.wide
  have : t.slots.val * lanes σ ≤ 2 ^ 61 * 4 := Nat.mul_le_mul h.le (by cases σ <;> simp [lanes])
  unfold Terms.values
  step as ⟨i, hi⟩
  rw [← hi] at this ⊢
  step*
theorem digits_one : points.digits 1#usize ⦃ r => ∀ ρ, IsElem ρ r 1 ⦄ :=
  spec_mono (Points.digits_spec (ρ := .Bit) nofun 1#usize (by simp)) fun r h ρ c hc => by
    have e : digits (zed .Bit) (1#usize).val = 1 := by simp [digits, Finset.sum_filter]
    have := (h c hc).congr (y := if c = 0 then 1 else 0) (by rw [e, coord_one_mod]; split <;> simp)
    exact (this.of_bit (by split <;> simp) ρ).congr (by rw [coord_one_mod]; split <;> simp)
theorem copies_holds : Copies := ⟨fun B ρ L => ⟨Planes.plane_words B, values_small, spec_mono digits_one fun _ h => h ρ,
  fun e _ _ _ _ hx hy h h' h'' => spec_mono (Points.map_spec hx hy h h' h'') fun _ k => k.2 e, Calls.Planes.clone_eq _ _ _ L.clone⟩,
  Calls.Matrix.clone_eq, Calls.Data.clone_eq, fun H _ _ d g h => spec_mono (Calls.seen_spec H d g h) fun _ k => k.1⟩
theorem termsMet_holds : TermsMet := by
  rintro t (⟨n, f, s, b, w⟩ | ⟨n, f, s, b, w⟩)
  all_goals
    refine ⟨fun i hi => by rw [w i (by omega), w (i + 1) (by omega)]; omega, by omega, by rw [b]; omega, by rw [deg]; omega, ?_⟩
    rw [b, w _ (by omega)]; omega
theorem termsExist_holds : TermsExist := fun w n f s =>
  let ⟨t, _, h⟩ := spec_imp_exists ((onTerms_holds w).1 n f s).1; ⟨t, h⟩

end Refine.LargeEngine.Proof
