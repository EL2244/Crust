import Refine.GlazeLasting.Proof.Argue.Tossed.Whole.Poly
/-! # The true nodes lead to the root -/
noncomputable section
namespace Refine.GlazeLasting.Argue.Tossed.Whole
open Classical Finset Rust
open Common (Bytes)
open Fips204 (integerToBits bytesToBits bitsToBytes bitsToInteger)
open Glaze (F Hash Flow)
open Glaze.Argument (eval lagrange part bits element octet many sample ups)
open Polynomial (C X)
open scoped Polynomial
open GlazeJoined GlazeJoined.Whole

variable (node : Bytes → Bytes → Bytes) (N : ℕ → ℕ → Bytes) (hN : ∀ h i, N (h + 1) i = node (N h (2 * i)) (N h (2 * i + 1)))
include hN in
theorem root_true (l : List ℕ) (h : l.Pairwise (· < ·)) (b : ∀ p ∈ l, p < 2 ^ 13) (h0 : l ≠ []) :
    (List.range 13).foldlM (fun s _ => Glaze.Argument.climb node s.1 s.2) (l.map fun i => (i, N 0 i), (wanted 13 l).map fun x => N x.1 x.2) = some ([(0, N 13 0)], []) := by
  have top : ups^[13] l = [0] := by
    rw [(level_eq l h 13).2, List.map_congr_left fun p m => Nat.div_eq_of_lt (b p m), List.map_const']
    obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (fun e => h0 (List.length_eq_zero_iff.1 e))
    rw [e, List.replicate_dedup (Nat.succ_ne_zero n)]
  have := levels_true node N hN l 13 []
  rw [top, List.append_nil] at this
  rw [wanted_eq l h, List.map_flatMap]
  simp only [List.map_map, Function.comp_def]
  exact this
theorem grown_length (H) (S : Sizes) (leaf : ℕ → Bytes) (hl : ∀ i, (leaf i).length = S.hash) (h i) : (grown H S leaf h i).length = S.hash := by
  cases h with
  | zero => exact hl i
  | succ h => exact short_length ..
/-- Above the cap of the true leaves, the tree on the cap is the tree on the leaves. -/
theorem grown_cap (H) (S : Sizes) (leaf : ℕ → Bytes) (h i : ℕ) (hi : i < 2 ^ (8 - h)) (hh : h ≤ 8) :
    grown H S ((cut S.hash 256 ((List.range 256).flatMap (grown H S leaf 5)))[·]!) h i = grown H S leaf (h + 5) i := by
  induction h generalizing i with
  | zero => exact GlazeJoined.Whole.cut_flat _ _ _ (fun _ => short_length ..) i hi
  | succ h ih =>
    have : 2 ^ (8 - h) = 2 * 2 ^ (8 - (h + 1)) := by rw [← pow_succ']; congr 1; omega
    rw [grown, ih _ (by omega) (by omega), ih _ (by omega) (by omega), add_right_comm]; rfl

end Refine.GlazeLasting.Argue.Tossed.Whole
