import Graupel.Proof.NoiseSplitHeads
import Graupel.Proof.NoiseSplitWeights
noncomputable section
namespace Graupel.Proof.Noise.Walk
open Finset Graupel.Proof.Rows Graupel.Proof.Noise.Name Graupel.Proof.Rows.Name
open Graupel (RQ)
open Graupel.RingOk (X X_prim)
open Graupel (junk)

variable {h : Hidden} {sw : Switch}
theorem junk_add (J J' : Fin 15 → ℤ) : junk (J + J') = junk J + junk J' := by
  simp only [junk, Pi.add_apply, add_smul, sum_add_distrib, map_add]
theorem dot_split (hR : Ring) (S : Ready h sw) (ct : RingSk × RingSk) {g : Fin 256 → ℤ}
    (hg : ∃ k, trace (h.phase false ct) = poly (fun i => undo 80 * g i) + Q * k) (v : Fin 256 → ℤ) :
    ∃ J, Beside h (dot v (split sw ct)) ((∑ i, v i * g i : ℤ) + junk J) ((∑ i, |v i| : ℤ) * strandGain) := by
  obtain ⟨k, hk⟩ := hg
  refine dot_beside g v fun j => (split_beside hR.2.1 hR.2.2.1 S ct hk j).mono ?_ le_rfl
  simp only [map_sum, mk_undo undo_mod.1]
theorem turn_heads (a : Fin 7 → ℤ) (J : Fin 8 → ℤ) (k : Fin 7) :
    X ^ (512 - 32 * k.val) * (∑ k', a k' • X ^ (32 * k'.val) + ∑ n, J n • X ^ (32 * n.val + 16)) - a k ∈ junky := by
  have one : (a k : RingOk) = ∑ k', if k' = k then (a k : RingOk) else 0 := by simp
  rw [mul_add, add_sub_right_comm, one, mul_sum, mul_sum, ← sum_sub_distrib]
  refine add_mem (sum_mem fun k' _ => ?_) (sum_mem fun n _ => ?_) <;> rw [mul_smul_comm, ← pow_add]
  · split_ifs with e
    · rw [e, show 512 - 32 * k.val + 32 * k.val = 512 by omega, X_prim.pow_eq_one]; simp
    · have : k'.val ≠ k.val := fun e' => e (Fin.ext e')
      rw [sub_zero]
      exact Submodule.smul_mem _ _ (pow_junky (by omega) (by omega))
  · exact Submodule.smul_mem _ _ (pow_junky (by omega) (by omega))
theorem const_held (hR : Ring) (hD : Dual) (hG : Gain) (hF : Figures) : Const := by
  intro G h sw k hB H
  have S := ready_of hG hB H
  refine ⟨fun hs u yh yu yg c a b d ok => ?_, fun holder y g a => ?_⟩
  · choose w hw using fun k => trace_scaled hR hD (a k) (headWeights k) 128
    obtain ⟨J, p⟩ := heads_beside hR.2.1 hR.2.2.1 S _ hw
    obtain ⟨J0, e⟩ := junk_of (turn_heads (fun k => weigh (headWeights k) (yh k) 0) J k)
    obtain ⟨J1, q⟩ := dot_split hR S _ (trace_scaled hR hD b 1 80) (-c)
    obtain ⟨J2, r⟩ := dot_split hR S _ (trace_scaled hR hD d rowZero 80) (-filled c)
    refine ⟨J0 + J1 + J2, (close_iff (by positivity)).2 (((((p.smul zero_le_one fun σ => (norm_X σ _).le).add q).add r).add
      (beside_const h constant)).mono ?_ (le_trans ?_ hF.1))⟩
    · simp only [map_add, map_mul, map_sum, map_intCast, mk_undo undo_mod.2] at e ⊢
      rw [e, junk_add, junk_add]
      simp only [Pi.neg_apply, neg_mul, sum_neg_distrib]
      push_cast; ring
    · have f : ((∑ i, |(-filled c) i| : ℤ) : ℝ) ≤ 400 := by exact_mod_cast size_filled ok
      rw [size_chal ok]
      push_cast at f ⊢
      nlinarith [strand_nonneg]
  · choose w hw using fun k => trace_scaled hR hD a (hotWeights k) 80
    obtain ⟨J, p⟩ := dot_split hR S (∑ k : Fin 7, RingSk.ofOk X ^ (32 * k.val) • scaled (hotWeights k) 80 holder)
      (g := fun i => ∑ k : Fin 7, turned (32 * k) (weigh (hotWeights k) y) i) ⟨∑ k : Fin 7, RingSk.ofOk X ^ (32 * k.val) * w k, by
        have all (f : Fin 7 → Fin 256 → ℤ) : poly (fun i => ∑ k, f k i) = ∑ k, poly (f k) := by
          simp only [poly, sum_smul]; exact sum_comm
        rw [poly_smul, all, phase_eq, map_sum, map_sum, mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun k _ => ?_
        rw [map_smul, smul_eq_mul, trace_turn hR.2.1, ← phase_eq, hw, poly_smul, ← poly_turned (by omega)]
        ring⟩ (fails k g)
    refine ⟨J, (close_iff (by positivity)).2 (p.mono ?_ ?_)⟩
    · simp only [mul_sum]; rw [sum_comm]
    · rw [size_fails]; exact_mod_cast hF.2
end Graupel.Proof.Noise.Walk
