import Refine.RimeWider.Proof.Share.Values
import Refine.RimeWider.Statement.Sums
/-! # The means fit 64 bits -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)

namespace Sums
open Share
theorem sum_le {α : Type} (l : List α) (f : α → ℤ) {B : ℤ} (h : ∀ a ∈ l, |f a| ≤ B) : |(l.map f).sum| ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons]
    have := abs_add_le (f a) (l.map f).sum
    have := h a List.mem_cons_self
    have := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    push_cast; linarith
theorem few {ρ : Row} (h : ρ ∈ rows) (hf : ρ.form = 2) : ρ.most ≤ 10626 := by
  obtain ⟨ρ, h9, z₀, rfl⟩ := rows_cases h
  simp only [nine, List.mem_cons, List.not_mem_nil, or_false] at h9
  rcases h9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases z₀ <;> first | exact absurd hf (by decide) | decide +kernel
theorem pair_ext {x y : Pair} (h : ∀ c < 2816, coef x c = coef y c) : x = y := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · have := h j.val (by have := j.isLt; omega)
    simpa [coef, j.isLt] using this
  · have hj := j.isLt
    have := h (1280 + j.val) (by omega)
    simpa [coef, hj] using this
theorem exact_of : Exact := by
  intro φ ρ hρ hf i m p ζ hw hp hζ
  refine pair_ext fun c hc => ?_
  rw [mean, coef_each _ _ hc]
  refine AllLive.Tie.bmod64 (abs_lt.1 ?_ |>.imp le_of_lt id)
  have held : ((ρ.held φ i).length : ℤ) ≤ 10626 := by exact_mod_cast (held_length hρ i).trans (few hρ hf)
  have own : ((ρ.own φ i).length : ℤ) ≤ 29516 := by exact_mod_cast (own_length hρ i).trans (tame hρ).counts.2.1
  rw [coef_list]
  refine (sum_le _ _ (B := 2 ^ 25 * (2 ^ 13 + 10626 * 2 ^ 9)) fun n hn => ?_).trans_lt (by nlinarith)
  obtain ⟨hl, hi⟩ := mem_holding.1 hn
  rw [coef_times, abs_mul]
  refine mul_le_mul (hw n) ?_ (abs_nonneg _) (by norm_num)
  rw [estimate, if_pos hl, coef_plus, coef_list, holding_held _ (hi (Finset.mem_singleton_self i))]
  have b := sum_le ((holding (ρ.holders φ) {i}).filter ((ρ.groups φ)[n]! ⊆ (ρ.holders φ)[·]!)) (fun a => coef (p a) c) fun a _ => hp a c
  have l : (((holding (ρ.holders φ) {i}).filter ((ρ.groups φ)[n]! ⊆ (ρ.holders φ)[·]!)).length : ℤ) ≤ 10626 :=
    le_trans (by exact_mod_cast List.length_filter_le _ _) held
  have := hζ n c
  refine (abs_add_le _ _).trans ?_
  nlinarith
end Sums
end Refine.RimeWider
