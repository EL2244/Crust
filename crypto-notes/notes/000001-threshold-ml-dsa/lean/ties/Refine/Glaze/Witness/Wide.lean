import Refine.Glaze.Proof.Wide
import Refine.Glaze.Proof.Nonce.Mass
/-! # A key in range at each centred row -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

theorem Wide.met : Wide.Met := by
  intro r d hr h0 e
  have := Wide.rowsHold.1 r hr
  rw [e, spec_ok] at this
  obtain ⟨D, S⟩ := this
  have v1 := S.draw.2 (d.var1.1.val, d.var1.2.val) (by simp [pairs])
  have v2 := S.draw.2 (d.var2.1.val, d.var2.2.val) (by simp [pairs])
  obtain ⟨w0, w1, w2, w3, w4, w5⟩ := S.wide
  dsimp only at v1 v2
  have kl : 1 ≤ (par (setOf r.format)).k := by cases r.format <;> decide
  have fits := S.draw.1
  let o : R := Vector.replicate 256 0
  have so : sq o.toList = 0 := by
    rw [sq, show o.toList = List.replicate 256 0 from Vector.toList_replicate, List.map_replicate, List.sum_replicate]; rfl
  refine ⟨⟨.replicate ((par (setOf r.format)).l + (par (setOf r.format)).k) o, 1, o, o, _, _, _⟩, rfl, fun c => h0 (w5.1 ?_),
    by simp, by dsimp only; omega, fits, fun v hv => ?_, fun j hj => ?_, (Finset.sum_eq_zero fun j hj => ?_).trans_le (by positivity),
    by rw [so]; norm_num, by rw [so]; norm_num, .inr ⟨w0, kl⟩⟩
  · simp only [Prod.mk.injEq] at c
    exact Prod.ext (IScalar.eq_of_val_eq (by omega)) (IScalar.eq_of_val_eq (by omega))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> dsimp only <;> omega
  · dsimp only
    rw [getElem!_pos _ j (by rw [List.length_replicate]; exact hj), List.getElem_replicate, so]
    exact ⟨by rw [zero_mul, zero_mul, one_pow, one_mul]; exact Int.natCast_nonneg _, by norm_num⟩
  · dsimp only
    rw [getElem!_pos _ j (by rw [List.length_replicate]; exact Finset.mem_range.1 hj), List.getElem_replicate, so]; simp

end Refine.Glaze
