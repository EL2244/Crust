import Refine.RimeWider.Proof.Group.Steer
import Refine.RimeWider.Statement.Sums
import Refine.AllLive.Witness.Calls
/-! # Widths of rows, bounds of draws and challenges of picks -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open _root_.RimeWider (PieceSet Sets RampWidths sumPrecision largestCount nStar missing)

namespace Sums
/-- A set of T - 1 parties misses at most C(N - (T - 1), s) of the sets of s parties. -/
theorem count_le (N T s : ℕ) : largestCount N T (fun G : Sets N s => G.1) ≤ (N - (T - 1)).choose s := by
  refine Finset.sup_le fun C _ => ?_
  have e : (N - (T - 1)).choose s = (Finset.powersetCard s C.1ᶜ).card := by
    rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, C.2]
  rw [e, nStar]
  refine Finset.card_le_card_of_injOn (·.1) (fun G hG => ?_) fun _ _ _ _ h => Subtype.ext h
  have := (Finset.mem_filter.1 (Finset.mem_coe.1 hG)).2
  exact Finset.mem_coe.2 (Finset.mem_powersetCard.2 ⟨Finset.subset_compl_iff_disjoint_left.2 this, G.2⟩)
theorem ramp_of {n g s : ℕ} {v u : ℝ} (hv : 0 < v) (hu : 0 < u) (hs : s ≤ g) (hg : g ≤ n)
    (h : 1 / (n.choose g * v) + (g.choose s : ℝ) ^ 2 / (n.choose s * u) ≤ 1) :
    RampWidths n g v (fun _ => √u) {s} ∧ sumPrecision n g v (fun _ => √u) {s} ≤ 1 :=
  ⟨⟨hv, fun _ _ => (Real.sqrt_pos.2 hu).ne', fun _ hk => Finset.mem_singleton.1 hk ▸ hs, hg⟩, by
    rw [sumPrecision, Finset.sum_singleton, Real.sq_sqrt hu.le]; exact h⟩
theorem widths_of : Widths := by
  intro ρ h hf
  simp only [nine, List.mem_cons, List.not_mem_nil, or_false] at h
  refine ⟨fun h1 x hx => ?_, fun h2 x hx => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd h1 (by decide) | exact absurd hf (by decide) | skip
    all_goals rcases hx with rfl | rfl
    all_goals
      refine ramp_of ?_ ?_ (by decide) (by decide) ?_ <;> simp only [Row.units, ramp, Row.g] <;> norm_num [Nat.choose]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases h2
    have c : (largestCount 10 3 (fun G : Sets 10 5 => G.1) : ℝ) ≤ 56 := by exact_mod_cast count_le 10 3 5
    rcases hx with rfl | rfl
    all_goals
      refine le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right c ?_)) ?_ <;> simp only [Row.units, grouped] <;> norm_num
theorem sample_small {v : (ℕ × ℕ) × (ℕ × ℕ)} {s : gauss.Shape} (h : IsShape s v.1 v.2 5 6) (x : Stream) :
    ∀ y ∈ sample v x, Small (reach v) y := by
  intro y hy
  obtain ⟨⟨w, good⟩, -, z, -, hz, e⟩ := spec_imp_exists (draw_spec h (AllLive.Tie.Witness.blocksOf x 320#usize).deref x
    (by simpa [alloc.vec.Vec.deref] using AllLive.Tie.Witness.blocksOf_bytes x 320#usize))
  rw [e] at hy
  split at hy
  · cases hy; exact hz
  · cases hy
theorem bounded_of : Bounded := by
  intro ρ h hf x c
  have t := (tame (nine_rows h)).title
  obtain ⟨o, -, ho⟩ := spec_imp_exists (named_spec (.from (unbytes ρ.title) (by rw [unbytes_length, t.1]; scalar_tac)))
  rw [Slice.from_val, bytes_unbytes, List.take_of_length_le t.1.le, t.2 h] at ho
  cases ho with | some r =>
  obtain ⟨s, -, hs⟩ := spec_imp_exists (piece_shape_spec r)
  obtain ⟨s', -, hs'⟩ := spec_imp_exists (noise_shape_spec r)
  have b : reach ρ.piece ≤ 2 ^ 9 ∧ reach ρ.noise ≤ 2 ^ 13 := by
    simp only [nine, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd hf (by decide) | decide +kernel
  exact ⟨fun y hy => (sample_small hs x y hy c).trans b.1, fun y hy => (sample_small hs' x y hy c).trans b.2⟩
theorem picks_of : Picks := fun _ _ _ _ _ h => ⟨(steer_some h).1, (steer_some h).2.1⟩
end Sums
end Refine.RimeWider
