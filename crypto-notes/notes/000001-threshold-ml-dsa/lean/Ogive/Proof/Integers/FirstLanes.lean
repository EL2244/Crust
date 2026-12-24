import Ogive.Proof.Plan.Grid
import Rime.Proof.Figures.SampLaw
/-! # The 20 lanes of First among the 44 lanes of Sample -/
noncomputable section
namespace Ogive.Ints.First
open Classical Finset
open Rime.Lemmas.Sampler

/-- The place in a string of 44 lanes of bit x of a string of 20 lanes. -/
def wider (x : ℕ) : ℕ :=
  if x < 900 then 44 * (x / 20) + x % 20 else if x < 1039 then x + 1080 else if x < 1137 then x + 1104 else x + 1152
theorem wider_injective : Function.Injective wider := fun a b h => by unfold wider at h; split_ifs at h <;> omega
theorem wider_lt {x M : ℕ} : wider x < 2289 + 20 * M + 24 * 0 ↔ x < 1137 + 20 * M := by unfold wider; split_ifs <;> omega
/-- A table that never ties and always gives zero. -/
def silent : Blk := ⟨[], List.replicate 256 (-1), []⟩

theorem bitsNat_congr {X X' : ℕ → Bool} {pos pos' : ℕ → ℕ} {k : ℕ} (h : ∀ t < k, X (pos t) = X' (pos' t)) :
    bitsNat X pos k = bitsNat X' pos' k :=
  congrArg List.sum (List.map_congr_left fun t ht => by rw [h t (List.mem_range.1 ht)])
variable (X : ℕ → Bool) (B : Blk) {g : ℕ}
theorem value_silent (hg : 20 ≤ g) : value X B silent g = (0, false) := by
  have i : idxOf X g < 256 := numL_lt 8 _
  have t : silent.thr.getD (idxOf X g) 0 = -1 := by
    rw [silent, List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact i), List.getElem_replicate]
  have m : magOf silent (idxOf X g) (hiOf X g) (loOf X g) = 0 := by rw [magOf, t, if_neg (by omega)]; rfl
  unfold value
  dsimp only
  rw [if_neg (Nat.not_lt.2 hg), m]
  refine Prod.ext (by rw [show silent.m = [] from rfl]; simp [ladSum, Rime.Lemmas.Sampler.half]) (decide_eq_false ?_)
  rw [t, show Int.fdiv (-1) (2 ^ 60) = -1 by decide]; omega
variable (hg : g < 20)
include hg
theorem idx_wider : Lanes.idx 20 (X ∘ wider) g = idxOf X g := bitsNat_congr fun t ht => congrArg X (by
  unfold wider; split_ifs <;> omega)
theorem hi_wider : Lanes.hi 20 (X ∘ wider) g = hiOf X g := bitsNat_congr fun t ht => congrArg X (by
  unfold wider; split_ifs <;> omega)
theorem lo_wider : Lanes.lo 20 (X ∘ wider) g = loOf X g := by
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  have := List.mem_range.1 ht
  have a : wider (45 * 20 + t) = 1980 + t := by unfold wider; split_ifs <;> omega
  have b : wider (45 * 20 + 60 + g + t) = 2040 + g + t := by unfold wider; split_ifs <;> omega
  have c : wider (46 * 20 + 119 + 2 * g + t) = 2143 + 2 * g + t := by unfold wider; split_ifs <;> omega
  simp only [id, Function.comp, a, b, c]
theorem value_wider : Lanes.value 20 B (X ∘ wider) g = (value X B silent g).1 := by
  have r : (fun r => (X ∘ wider) (48 * 20 + 177 + g + 20 * r)) = ladBit X B.m.sum g := funext fun r => by
    rw [ladBit, if_pos hg]; exact congrArg X (by unfold wider; split_ifs <;> omega)
  have s : (X ∘ wider) (8 * 20 + g) = X (352 + g) := congrArg X (by unfold wider; split_ifs <;> omega)
  simp only [Lanes.value, value, if_pos hg, idx_wider X hg, hi_wider X hg, lo_wider X hg, r, s]
theorem tied_wider : decide (Lanes.Tied 20 B (X ∘ wider) g) = (value X B silent g).2 := by
  simp only [value, if_pos hg]
  refine decide_eq_decide.2 ?_
  rw [Lanes.Tied, idx_wider X hg, hi_wider X hg, Int.fdiv_eq_ediv_of_nonneg _ (by positivity)]
omit hg
theorem card_range (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    #{p ∈ range n | P p} = ((List.range n).filter fun p => decide (P p)).length := rfl
theorem ties_wider : #{p ∈ range 20 | Lanes.Tied 20 B (X ∘ wider) p} = ties X B silent := by
  rw [card_range, ties, show 44 = 20 + 24 from rfl, List.range_add, List.filter_append, List.length_append,
    List.filter_congr fun g hg => tied_wider X B (List.mem_range.1 hg),
    (List.filter_eq_nil_iff (l := List.map _ _)).2 fun g hg => ?_, List.length_nil, Nat.add_zero]
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hg
  rw [value_silent X B (by omega)]; simp

/-- First on bits. -/
def firstOn (B : Blk) (X : ℕ → ℕ → Bool) : Option (Common.Vec 5 ℤ) :=
  if ∃ i < 64, 4 ≤ #{p ∈ range 20 | Lanes.Tied 20 B (X i) p} then none else some fun k => Lanes.value 20 B (X (k % 64)) (k / 64)
theorem draw_eq (b) : Lanes.draw B 5 b = firstOn B (Lanes.string b) := by
  unfold Lanes.draw firstOn
  rfl
variable (Y : ℕ → ℕ → Bool)
theorem fails_wider : (∃ i < 64, 4 ≤ #{p ∈ range 20 | Lanes.Tied 20 B (Y i ∘ wider) p}) ↔ (sampleVec Y B silent).2 = true := by
  simp only [sampleVec, ties_wider, List.any_eq_true, List.mem_range, decide_eq_true_eq]
/-- The values of a draw on 20 lanes, and zeros on the other lanes. -/
def padded (z : Common.Vec 5 ℤ) : List ℤ := List.ofFn z ++ List.replicate 1536 0
theorem sampleVec_wider {z} (h : firstOn B (fun i => Y i ∘ wider) = some z) : sampleVec Y B silent = (padded z, false) := by
  unfold firstOn at h
  split_ifs at h with f
  obtain rfl := Option.some_injective _ h
  rw [fails_wider] at f
  refine Prod.ext (List.ext_getElem (by simp only [sampleVec, padded, List.length_map, List.length_range, List.length_append,
    List.length_ofFn, List.length_replicate]) fun k hk _ => ?_) (eq_false_of_ne_true f)
  have hk : k < 2816 := by simpa only [sampleVec, List.length_map, List.length_range] using hk
  simp only [sampleVec, padded, List.getElem_map, List.getElem_range, List.getElem_append, List.length_ofFn, List.getElem_ofFn,
    List.getElem_replicate]
  split_ifs with c
  · rw [value_wider _ B (by omega), show k % 256 % 64 = k % 64 by omega, show 4 * (k / 256) + k % 256 / 64 = k / 64 by omega]
  · rw [value_silent _ _ (by omega)]
theorem none_wider (h : firstOn B (fun i => Y i ∘ wider) = none) : (sampleVec Y B silent).2 = true := by
  rw [← fails_wider]; by_contra f; rw [firstOn, if_neg f] at h; exact Option.some_ne_none _ h
end Ogive.Ints.First
