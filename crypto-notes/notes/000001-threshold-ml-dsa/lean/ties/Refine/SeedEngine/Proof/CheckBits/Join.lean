import Refine.SeedEngine.Proof.CheckBits.Defs
import Refine.SeedEngine.Proof.Check.Base
/-! # The lanes of groups as lists -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Bits
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Refine.SeedEngine.Proof _root_.SeedEngine
open Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
variable {P : Plan} {x : Mem} {g : check.Groups k.K}

theorem sum_groups (f : ℕ → K) (n : ℕ) : ∑ j ∈ range (256 * n), f j = ∑ i ∈ range n, ∑ l ∈ range 256, f (256 * i + l) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ _ n]
theorem flat_getD {T : Type} (v : List T) (f : T → ℕ → K) (e : ℕ) {l : ℕ} (hl : l < 256) :
    (v.flatMap fun t => (List.range 256).map (f t)).getD (256 * e + l) 0 = v[e]?.elim 0 fun t => f t l := by
  induction v generalizing e with
  | nil => simp
  | cons t v ih =>
    rw [List.flatMap_cons]
    cases e with
    | zero => rw [List.getD_append _ _ _ _ (by simpa using hl), Nat.mul_zero, Nat.zero_add, getD_range_map, if_pos hl]; rfl
    | succ e =>
      rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_map, List.length_range,
        show 256 * (e + 1) + l - 256 = 256 * e + l by omega, ih]; rfl
theorem fine_of (h : Ready checkK (fun _ => True) P x g) : Fine P x g where
  size := ⟨h.grouped.size.1, List.length_pos_iff.2 h.some, h.grouped.size.2⟩
  entries e he :=
    have a := h.grouped.entries e he
    have b := h.there e he
    ⟨⟨a.1.1, a.1.2.1, a.1.2.2, b.1⟩, ⟨a.2.1.1, a.2.1.2.1, a.2.1.2.2, b.2⟩, a.2.2⟩
theorem left_at (hg : Fine P x g) (m : ℕ) {i l : ℕ} (hi : i < g.size.val) (hl : l < 256) :
    (leftLanes checkK elK g x.points).getD (m * (256 * g.size.val) + (256 * i + l)) 0 = wAt g m i * gen ^ l * lAt g x m i l := by
  rw [show m * (256 * g.size.val) + (256 * i + l) = 256 * (m * g.size.val + i) + l by ring]
  refine (flat_getD _ _ _ hl).trans ?_
  rw [wAt, lAt, entryAt, if_pos hi]
  rcases e : g.entries.val[m * g.size.val + i]? with _ | t
  · simp
  · simp only [Option.elim_some]
    rw [← elsK_getD _ (hg.entries t (List.mem_of_getElem? e)).2.2, elsK]
    simp only [checkK]
theorem right_at (m : ℕ) {i l : ℕ} (hi : i < g.size.val) (hl : l < 256) :
    (rightLanes checkK g x.points).getD (m * (256 * g.size.val) + (256 * i + l)) 0 = rAt g x m i l := by
  rw [show m * (256 * g.size.val) + (256 * i + l) = 256 * (m * g.size.val + i) + l by ring]
  refine (flat_getD _ _ _ hl).trans ?_
  rw [rAt, entryAt, if_pos hi]; rfl
theorem left_once (hg : Fine P x g) {a : List K} (ha : a.length = 8) (i : ℕ) {l : ℕ} (hl : l < 256) :
    (blend a (256 * g.size.val) (leftLanes checkK elK g x.points)).getD (256 * i + l) 0 = gen ^ l * onceL g x a i l := by
  by_cases hi : i < g.size.val
  · rw [blend_getD _ _ (by omega), ha, onceL, mul_sum]
    exact sum_congr rfl fun m _ => by rw [left_at hg m hi hl]; ring
  · rw [getD_past (by rw [blend_length]; omega), onceL_out g x a (by omega), mul_zero]
theorem right_once {a : List K} (ha : a.length = 8) (i : ℕ) {l : ℕ} (hl : l < 256) :
    (blend a (256 * g.size.val) (rightLanes checkK g x.points)).getD (256 * i + l) 0 = onceR g x a i l := by
  by_cases hi : i < g.size.val
  · rw [blend_getD _ _ (by omega), ha, onceR]
    exact sum_congr rfl fun m _ => by rw [right_at m hi hl]
  · rw [getD_past (by rw [blend_length]; omega), onceR_out g x a (by omega)]
/-- A list of groups of 256 entries is a blend. -/
theorem blend_of {u b : List k.K} {v : List K} {size : ℕ} (hu : u.length = 256 * size) {f : ℕ → ℕ → K}
    (hv : ∀ i, ∀ l < 256, v.getD (256 * i + l) 0 = f i l)
    (h : ∀ i < size, ∀ l < 256, elK u[256 * i + l]! = ∑ n ∈ range b.length, elK b[n]! * f (n * size + i) l) :
    u.map elK = blend (b.map elK) (256 * size) v := by
  refine Gaps.elsK_ext (by simp [hu]) fun j hj => ?_
  rw [← Nat.div_add_mod j 256, h _ (by omega) _ (by omega), blend_getD _ _ (by omega), List.length_map]
  refine sum_congr rfl fun n hn => ?_
  rw [← hv _ _ (by omega), ← elsK_getD _ (by simpa using hn)]
  congr 2; ring

end Refine.SeedEngine.Batch.Proof.Bits
