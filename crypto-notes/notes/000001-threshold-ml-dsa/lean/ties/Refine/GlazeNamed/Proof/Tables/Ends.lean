import Refine.GlazeNamed.Proof.Tables.Series
import Refine.Glaze.Proof.Normal
import Refine.Gauss.Proof.Shape
/-! # Tries that are kept, and the integer draw -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Rust glaze Real
open Common (Bytes)
open Fips204 (R)
open Mldsa (read)
open Rime.Lemmas.Sampler
namespace Tb

theorem keep_ge {t : ℤ} (h : |t| ≤ 2 ^ 112) : 2 ^ 62 ≤ Normal.chebyshev (ints tables.KEEP.val) t / 2 ^ 48 := by
  have a := abs_le.1 (keep_near t h)
  have x : |(t : ℝ)| ≤ 2 ^ 112 := by exact_mod_cast h
  have x : -1 ≤ (t : ℝ) / 2 ^ 112 := by rw [le_div_iff₀ (by positivity)]; linarith [(abs_le.1 x).1]
  have e := (exp_neg_one_gt_d9.le.trans (exp_le_exp.2 (show (-1 : ℝ) ≤ t / 2 ^ 112 / 2 - 7 / 16 by linarith)))
  have : (1 : ℝ) / 4 ≤ series (ints tables.KEEP.val) t := by linarith
  rw [series, le_div_iff₀ (by positivity)] at this
  have : (2 ^ 110 : ℤ) ≤ Normal.chebyshev (ints tables.KEEP.val) t := by
    have : ((2 ^ 110 : ℤ) : ℝ) ≤ Normal.chebyshev (ints tables.KEEP.val) t := by push_cast; linarith
    exact_mod_cast this
  omega

theorem firstKept_map {α β : Type} {w : ℕ} {k : Bytes → Option α} {k' : Bytes → Option β} {g : α → β} (h : ∀ b, k' b = (k b).map g)
    (f : Flow) (i : ℕ) : (firstKept w k f i).map (fun y => (g y.1, y.2)) = firstKept w k' f i := by
  obtain rfl : k' = fun b => (k b).map g := funext h
  unfold firstKept
  by_cases e : ∃ t, (k (read f (i + w * t) w)).isSome
  · have e' : ∃ t, ((k (read f (i + w * t) w)).map g).isSome := by simpa using e
    rw [dif_pos e, dif_pos e']
    simp
  · rw [dif_neg e, dif_neg (by simpa using e)]; rfl
theorem bit_blocks (b : Bytes) : Rime.Strings.bit (blocksOf b) = Nonce.bit 5 b := by
  funext i p
  unfold Rime.Strings.bit Nonce.bit
  split
  · rw [decide_eq_true (by omega), Bool.true_and]
    simp only [blocksOf, fix, List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem!_eq_getElem?_getD]
    rw [show 136 * (5 * i + p / 8 / 136) + p / 8 % 136 = 136 * 5 * i + p / 8 by omega]; rfl
  · rw [decide_eq_false (by omega), Bool.false_and]
end Tb
open Tb

theorem ends : Ends := by
  refine fun f i => ⟨fun h => ⟨_, firstKept_first (if_neg (by omega))⟩, fun c h1 h2 => ?_⟩
  have place : (List.range 449).countP (Normal.mass · ≤ Normal.wide (read f i 24)) < 449 := by
    have a := List.countP_le_length (p := (Normal.mass · ≤ Normal.wide (read f i 24))) (l := List.range 449)
    have b : ¬ _ := fun e => by
      have := (List.countP_eq_length (p := (Normal.mass · ≤ Normal.wide (read f i 24))) (l := List.range 449)).1 e 448 (by simp)
      simp at this; omega
    simp only [List.length_range] at a b
    omega
  have last : (read f i 24).drop 16 = read f (i + 16) 8 := by
    rw [show 24 = 16 + 8 from rfl, Nm.read_add, List.drop_left' (Nm.read_length ..)]
  refine ⟨_, firstKept_first (if_pos ⟨place, ?_⟩)⟩
  rw [last]
  refine lt_of_lt_of_le (by exact_mod_cast h2) (keep_ge ?_)
  have r := Nm.rest_le c
  have s := abs_le.1 (Nm.square_le r)
  have t := abs_le.1 (Nm.twice_le (y := ((List.range 449).countP (Normal.mass · ≤ Normal.wide (read f i 24)) : ℕ) - 224)
    (by rw [abs_le]; omega) r)
  rw [abs_le]; omega

open Gauss in
theorem asRime : AsRime := by
  intro t f i
  refine firstKept_map (g := fun y : List R => ((fun k => (y[k.val / 256]!)[k.val % 256]!, fun k => (y[5 + k.val / 256]!)[k.val % 256]!) : Common.Pair))
    (fun b => ?_) f i
  unfold Rime.gaussianSample
  rw [Tb.bit_blocks, show (5 + 6) / 2 = 5 from rfl]
  generalize Nonce.bit 5 b = X
  have e : (sampleVec X (blk t.v₁.1 t.v₁.2) (blk t.v₂.1 t.v₂.2)).2 = fails 5 6 X (blk t.v₁.1 t.v₁.2) (blk t.v₂.1 t.v₂.2) := by
    simp only [sampleVec, ties, value_lane, fails]
  have v (p : ℕ) (hp : p < 2816) : (sampleVec X (blk t.v₁.1 t.v₁.2) (blk t.v₂.1 t.v₂.2)).1.getD p 0 =
      (value (X (p % 256 % 64)) (blk t.v₁.1 t.v₁.2) (blk t.v₂.1 t.v₂.2) (4 * (p / 256) + p % 256 / 64)).1 := by
    unfold sampleVec; rw [map_range_getD _ _ hp]
  generalize sampleVec X (blk t.v₁.1 t.v₁.2) (blk t.v₂.1 t.v₂.2) = r at e v ⊢
  dsimp only
  rw [e]
  cases fails 5 6 X (blk t.v₁.1 t.v₁.2) (blk t.v₂.1 t.v₂.2)
  swap
  · rfl
  have get (j c : ℕ) (hj : j < 11) (hc : c < 256) (F : ℕ → Fin 256 → ℤ) :
      (((List.range (5 + 6)).map fun j => (Vector.ofFn (F j) : R))[j]!)[c]! = F j ⟨c, hc⟩ := by
    rw [getElem!_pos _ j (by simpa using hj), getElem!_pos _ c hc]; simp
  refine congrArg some (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;> have := i.isLt <;> dsimp only
  · rw [v _ (by omega), value_lane, get _ _ (by omega) (by omega), if_pos (by omega), if_pos (by omega), first]
    refine congrArg (lane 44 _ _ _) (funext fun r => ?_)
    rw [ladBit, if_pos (by omega)]
  · rw [v _ (by omega), value_lane, get _ _ (by omega) (by omega), if_neg (by omega), if_neg (by omega), second,
      show (1280 + i.val) % 256 = i.val % 256 by omega, show (1280 + i.val) / 256 = 5 + i.val / 256 by omega,
      show 5 + i.val / 256 - 5 = i.val / 256 by omega,
      show 4 * (5 + i.val / 256) + i.val % 256 / 64 = 4 * 5 + (4 * (i.val / 256) + i.val % 256 / 64) by omega]
    refine congrArg (lane 44 _ _ _) (funext fun r => ?_)
    rw [ladBit, if_neg (by omega)]
    refine congrArg (X _) ?_
    dsimp only
    omega

end Refine.Glaze
