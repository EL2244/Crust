import Refine.Glaze.Proof.Pins.Shells
import Refine.Glaze.Proof.Steer
import Fips204.Proof.Sample
/-! # The rows, and the weight of a challenge -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

theorem tabled : Tabled := by
  refine ⟨?_, ?_, ?_⟩
  · have row : ∀ t n d1 d2 (b lv : I64) c p, |b.val| < 2 ^ 20 → |lv.val| < 2 ^ 20 → params.row65 t n d1 d2 b lv c p ⦃ r =>
        printed r = (.MlDsa65, [7200, 1475], 10, [(t.val : ℤ), n.val, t.val, d1.val, d2.val, b.val * 10, lv.val * 10, c.val, p.val]) ⦄ := by
      intro t n d1 d2 b lv c p h1 h2
      have := abs_lt.1 h1
      have := abs_lt.1 h2
      unfold params.row65
      step as ⟨x, ex⟩
      step as ⟨y, ey⟩
      simp only [printed, ex, ey, params.WIDTHS_65]; rfl
    unfold params.ROWS
    iterate 12 (refine spec_bind (row _ _ _ _ _ _ _ _ (by decide) (by decide)) fun _ _ => ?_)
    simp only [spec_ok, Array.make, Array.from_val, List.map_cons, List.map_nil, *]
    rfl
  · unfold params.ROWS_87 params.row87
    simp only [bind_tc_ok, spec_ok, params.WIDTHS_RIME_87, params.WIDTHS_ONE_87]
    rfl
  · unfold params.ROWS_65_GROUPS params.row65_cells11
    simp only [bind_tc_ok, spec_ok, params.WIDTHS_65]
    rfl

theorem ball_weight {P : Fips204.Params} (h : P.tau ≤ 64) {X : Fips204.Xof} {rho : Bytes} {a : R}
    (e : Fips204.sampleInBall P X Mldsa.used rho = some a) : (a.toList.map (· ^ 2)).sum = (P.tau : ℤ) := by
  obtain ⟨w1, ws⟩ := Fips204.sampleInBall_weight h e
  rw [← ws, ← Vector.ofFn_getElem (xs := a), Vector.toList_ofFn, List.map_ofFn, List.sum_ofFn]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  have := w1 k
  simp only [Function.comp, Fin.getElem_fin, Vector.getElem_ofFn] at this ⊢
  generalize a[k.val] = v at *
  obtain rfl | rfl | rfl : v = -1 ∨ v = 0 ∨ v = 1 := by omega
  all_goals rfl

theorem weighs : Weighs := by
  intro f A t0 dev cell file mu x T S y hy hs
  obtain ⟨c, ec⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨-, -, h3, h4⟩ := picks f A t0 dev cell file mu x T y hy
  have w : (y.c.toList.map (· ^ 2)).sum = (S.P.tau : ℤ) := by
    rw [h3 c ec]; exact ball_weight (P := par (setOf f)) (by cases f <;> decide) ec
  exact ⟨w, (admitted.2 S y.c (show 0 ≤ Steering.spreadOf f by cases f <;> decide) w).1 h4⟩

end Refine.Glaze
