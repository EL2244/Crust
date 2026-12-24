import Refine.GlazeSamples.Witness.Score
/-! # A formed statement with a witness that passes -/
noncomputable section
namespace Refine.GlazeSamples.Score.Row
open Val Finset
open Glaze (F)
open GlazeJoined (low high)
def diag (v : ℤ) : List ℤ := (List.range (257 * 257)).map fun x => if x % 258 = 0 then v else 0
theorem diag_get (v) (x : ℕ) (h : x < 257 * 257) : (diag v)[x]! = if x % 258 = 0 then v else 0 := by
  rw [getElem!_pos _ _ (by rw [diag, List.length_map, List.length_range]; exact h)]; simp only [diag, List.getElem_map, List.getElem_range]
theorem diag_map (v) : diag v = (List.range (257 * 257)).map fun x => if x % 258 = 0 then v else 0 := by unfold diag; with_reducible rfl
theorem diag_len (v) : (diag v).length = 257 * 257 := by rw [diag_map, List.length_map, List.length_range]
attribute [local irreducible] diag
/-- The numbers of row 142 and the identity as the rotation, rounded at 13 bits. -/
def row : Numbers := ⟨25, 125, 43429, 32614644763, 1093000000, 60⟩
def st (o : F) : Input := ⟨[], [], 0, row, .ofFn fun i => if i.val < 60 then 1 else 0, diag 8192, [], (30, 2), fun _ => 1, o, fun _ => 5⟩
theorem rot (o) : (st o).rotation = diag 8192 := by unfold st; with_reducible rfl
def kappa : List ℤ := 4342 :: .replicate 127 0
theorem tops (c : ℕ → ℕ) (n : ℕ) (hn : n = 257 * 257) : (List.range n).map (fun x => ((diag 8192)[x]! + (c x % 16 : ℕ)) / 16) = diag 512 := by
  rw [diag_map 512, ← hn]; refine List.map_congr_left fun x m => ?_
  rw [diag_get _ _ (hn ▸ List.mem_range.1 m)]; split <;> omega
theorem lows (n : ℕ) (hn : n = 257 * 257) : (List.range n).map (fun x => ((diag 8192)[x]! - 16 * (diag 512)[x]! : ℤ)) = diag 0 := by
  rw [diag_map 0, ← hn]; refine List.map_congr_left fun x m => ?_
  rw [diag_get _ _ (hn ▸ List.mem_range.1 m), diag_get _ _ (hn ▸ List.mem_range.1 m)]; split <;> norm_num
theorem split_eq (H o) : split H (st o) = (diag 512, diag 0) := by
  simp only [split, rot]
  rw [tops _ _ rfl, lows _ rfl]
theorem form_diag (v k a) : form (diag v) k a = ∑ t ∈ range 257, k[t]! * (v * a[t]!) := by
  refine sum_congr rfl fun t ht => ?_
  rw [mem_range] at ht
  rw [sum_eq_single t (fun i hi n => by rw [mem_range] at hi; rw [diag_get _ _ (by omega), if_neg (by omega), zero_mul]) (by simp [ht]), diag_get _ _ (by omega), if_pos (by omega)]
theorem formed (o) : (st o).Formed ∧ (st o).Short := by
  refine ⟨⟨by rw [rot, diag_len], by simp [st], by simp [st], by simp [st, row, Numbers.Taken], fun x m => ?_, ?_⟩, fun t ht => ?_⟩
  · obtain ⟨i, h, rfl⟩ := Vector.getElem_of_mem m
    simp only [st, Vector.getElem_ofFn]; split <;> simp
  · simp only [st, row]; decide +kernel
  · rw [rot, sum_eq_single t (fun i hi n => by rw [mem_range] at hi; rw [diag_get _ _ (by omega), if_neg (by omega), abs_zero]) (by simp [ht]),
      diag_get _ _ (by omega), if_pos (by omega)]; norm_num
theorem product (score : F) : kcT (st score) kappa = .replicate 60 4342 ++ .replicate 196 0 := by
  have one (i : ℕ) (h : i < 256) : (GlazeJoined.adjoined kappa)[i]! = if i = 0 then 4342 else 0 := by
    have z (j : ℕ) (h : 0 < j) : kappa[j]! = 0 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [kappa, List.getElem!_cons_succ, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
    rw [getElem!_pos _ i h, GlazeJoined.adjoined, Vector.getElem_ofFn]; dsimp only
    split_ifs <;> first | omega | (subst_vars; rfl) | rfl | exact z _ (by omega) | rw [z _ (by omega), neg_zero]
  refine List.ext_getElem (by simp [kcT, -List.reduceReplicate]) fun t h _ => ?_
  have ht : t < 256 := by simpa [kcT] using h
  simp only [kcT, Vector.getElem_toList]
  rw [Glaze.intProduct_get _ _ t ht, Finset.sum_eq_single t (fun e he n => by
    rw [Finset.mem_range] at he; unfold Mldsa.shifted; split <;> rw [one _ (by omega), if_neg (by omega)] <;> simp) (by simp [ht]), Mldsa.shifted, if_pos le_rfl, one _ (by omega),
    if_pos (by omega), st, getElem!_pos _ t ht, Vector.getElem_ofFn, List.getElem_append]
  simp only [List.length_replicate, List.getElem_replicate]; split <;> rfl
theorem meets (score : F) (O) (r : ℤ) : Meets (st score) O kappa Passes.leaf r ↔ (0 ≤ r ∧ r < 2 ^ 15) ∧
    ∀ p ∈ ([⟨plain 3, 0, 0⟩, ⟨[1, 4], 0, 16⟩, ⟨plain 7, 0, 0⟩, ⟨plain 4, 0, 0⟩, ⟨plain 8, 0, 0⟩, ⟨plain 8, 0, 0⟩, ⟨plain 10 ++ [450475], -1200000, 0⟩, ⟨plain 8, -2 ^ 15, 0⟩,
      ⟨plain 8, -2 ^ 15, 0⟩, ⟨plain 10, -2 ^ 19, 0⟩, ⟨plain 15 ++ [370752725], -1093000000, 2⟩] : List Range).zip (vals (st score) O kappa Passes.leaf r), p.1.Holds p.2 := by
  rw [Meets, Base, show (st score).row.slack = 1093000000 from rfl, ranges, withBit_eq (top := 31) (n := 1) _ (by norm_num) (by norm_num),
    withBit_eq (n := 15) _ (by decide) (by decide)]
  have w : Within (Passes.leaf.a ++ kappa) := by unfold Within; decide +kernel
  have l : ∀ i, Passes.leaf.mu i + (st score).lambda i * Passes.leaf.e = (st score).link i := fun _ => show (3 : F) + 1 * 2 = 5 by norm_num
  simp only [w, l, and_true, implies_true, show Passes.leaf.j.1 < 32 ∧ Passes.leaf.j.2 < 32 by decide, true_and]; rfl
/-- **On the numbers of row 142, a formed statement with short rows has a witness on its own split**, for each hash, and that witness fails on a score one past the slack. The values are chosen. -/
theorem met (H) : let r : ℤ := 17816; let o : F := (2 + 32614644763 - r * (25 * 137904 + 125 * r) : ℤ)
    (st o).Formed ∧ (st o).Short ∧ (witness (st o) (split H (st o)) kappa Passes.leaf r).isSome ∧
      witness (st (o + (1093000001 : ℤ))) (split H (st (o + (1093000001 : ℤ)))) kappa Passes.leaf r = none := by
  refine ⟨(formed _).1, (formed _).2, ?_⟩
  have ends : low[36]! = 17816 ∧ high[36]! = 17829 := by unfold low high glaze.tables.LOW glaze.tables.HIGH; constructor <;> decide +kernel
  have shell (o) : shellOf (st o) Passes.leaf = 36 := rfl
  simp only [split_eq, witness_eq, meets, Option.isSome_ite, ite_eq_right_iff, reduceCtorEq, imp_false]
  simp only [Range.Holds, vals, slackT, leftA, leftK, leftR, rest, room, both, f1, product, form_diag, shell, ends]
  decide +kernel

end Refine.GlazeSamples.Score.Row

