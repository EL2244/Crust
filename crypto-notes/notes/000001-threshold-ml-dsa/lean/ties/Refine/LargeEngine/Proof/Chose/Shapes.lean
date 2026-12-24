import Refine.LargeEngine.Proof.Chose.Choose
import Refine.LargeEngine.Proof.Handed.Hand
/-! Planes, lanes and lengths of chosen vectors and slices. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Slices
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine Refine.SeedEngine.Proof Calls
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Roots (sget vget)

theorem choose_shape {t ρ me shape runs values s y} (ht : Valid t) (hf : s.Fit t) (h : choose t ρ me shape runs values s = some y) :
    y.1.planes = coords ρ ∧ y.1.count = values.count ∧ y.2.1.length ≤ 2 ^ 18 * (runs.getD me ([], 0)).2 ∧ y.2.2.Fit t ∧ y.2.2.trio = s.trio := by
  simp only [choose, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨o, h₁, i, h₂, rfl⟩ := h
  have fit : Taps.Fit { s with out := o.map (·.2), inn := i.map (·.2) } t :=
    ⟨by simpa [hf.1] using (Supply.drawEach_at h₁).1, by simpa [hf.2] using (Supply.drawEach_at h₂).1⟩
  obtain ⟨s₁, s₂⟩ := drafts_shape (drawnAt i) (fun l => (runs.getD l ([], 0)).1) (List.range t.n.val) (.zero (coords ρ) values.count)
  split
  · exact ⟨s₁, s₂, Nat.zero_le _, fit, rfl⟩
  · refine ⟨(spread_shape ..).1.trans s₁, (spread_shape ..).2.trans s₂, list_length _ _ _ (Nat.mul_le_mul ?_ (coords_le ρ)), fit, rfl⟩
    have := Supply.sizes ht
    simp only [Frame.others]; omega
theorem chosen_shape {t ρ j runs x l y} (h : chosen t ρ j runs x l = .ok y) : y.1.planes = x.planes ∧ y.1.count = x.count := by
  simp only [chosen] at h
  generalize takeGrid .. = z at h
  cases z <;> cases h
  exact spread_shape ..
theorem hand_shape (t : Terms) (ρ : Ring) (κ : Kind) (count shift : ℕ) (x v : Option Grid) (ht : Valid t) :
    (hand t ρ κ count shift x v).2.planes = (unknowns t ρ κ []).length ∧ (hand t ρ κ count shift x v).2.count = count ∧
      ∀ j, ((hand t ρ κ count shift x v).1 j).length ≤ 2 ^ 10 * count := by
  rw [hand_eq]
  refine ⟨(shifts_shape ..).1, (shifts_shape ..).2, fun j => (pieces_text ht x v j _).trans ?_⟩
  have := pieces_sum t ρ κ count shift
  omega

end Refine.LargeEngine.Proof.Slices
