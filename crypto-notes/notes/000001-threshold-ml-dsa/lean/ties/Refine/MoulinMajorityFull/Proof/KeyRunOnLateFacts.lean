import Refine.MoulinMajorityFull.Proof.CheckOddFill
import Refine.MoulinMajorityFull.Proof.CheckTests
import Refine.MoulinMajorityFull.Proof.Class
import Refine.MoulinMajorityFull.Proof.KeyMakingRunsTest
import Refine.MoulinMajorityFull.Proof.KeyRunBase
import Refine.MoulinMajorityFull.Proof.WireRounds
open Moulin
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open Classical Finset

theorem goodIn_lt {f : ℕ → Fp} {k u : ℕ} (h : u ∈ goodIn f k) : u < k := by
  simp only [goodIn, List.mem_filter, List.mem_range] at h; exact h.1

theorem val_of_take {val : Aeneas.Std.Array Usize 2#usize} {l : List ℕ} (h : val.val.map (·.val) = l.take 2)
    (hl : 2 ≤ l.length) {u : ℕ} (hu : u < 2) : l.getD u 0 = (val.val[u]!).val := by
  have hv : val.val.length = 2 := val.property
  have e := congrArg (·[u]?) h
  simp only [List.getElem?_map, List.getElem?_take, if_pos hu] at e
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at e
  simp only [Option.map_some, Option.some.injEq] at e
  rw [List.getD_eq_getElem _ _ (by omega), ← e, getElem!_pos val.val u (by omega)]

theorem testSegs_congr (e : ℕ → Fp) (a : ℕ → ℕ) (pv : ℕ → Ys → ℕ → Fp) {ov ov' : ℕ → Fp} (cap : ℕ → ℕ) (ys : Ys)
    (h : ∀ u < 2, ov u = ov' u) : testSegs e a pv ov cap ys 4 = testSegs e a pv ov' cap ys 4 := by
  unfold testSegs
  apply List.map_congr_left
  intro j hj
  have : j / 2 < 2 := by have := List.mem_range.1 hj; omega
  simp only [testBound, h _ this]

theorem segments_length (x : MoulinMajority.Num Fp) (k : ℕ) : (x.segments k).length = x.g := by
  simp [Num.segments]

theorem testSegs_lengths (e : ℕ → Fp) (a : ℕ → ℕ) (pv : ℕ → Ys → ℕ → Fp) (ov : ℕ → Fp) (cap : ℕ → ℕ) (ys : Ys) :
    (testSegs e a pv ov cap ys 4).map (·.length) = [22, 22, 22, 22] := by
  unfold testSegs
  rw [List.map_map]
  simp only [Function.comp_def, segments_length, candNum]
  rfl

theorem keyTest_stage (r : Row) (kept e : ℕ → Fp) (z : (ℕ → Fp) × ((ℕ → Fp) × Fp) × (ℕ → (ℕ → Fp) × Fp)) (o : ℕ → Fp)
    (K : List (List (Fp × Fp))) (hK : ∀ n < 4, testSegsOf r (candsOf e z) o n = K.getD n []) :
    keyTestRest r (candsOf e z) o >>= makingEnd kept z =
      testsAt (5 - 1) (fun n => K.getD n []) >>= capStage r o >>= makingEnd kept z := by
  have h : testsAt 4 (testSegsOf r (candsOf e z) o) = testsAt 4 (fun n => K.getD n []) := by
    unfold testsAt; exact all_congr fun n hn => by rw [hK n hn]
  show _ = testsAt 4 _ >>= _ >>= _
  rw [keyTestRest_eq, h]

theorem getD_map_range4 {α : Type} (f : ℕ → α) (d : α) {n : ℕ} (hn : n < 4) : ((List.range 4).map f).getD n d = f n := by
  rw [List.getD_eq_getElem _ _ (by simpa using hn), List.getElem_map, List.getElem_range]

end Refine.MoulinMajorityFull.Key
