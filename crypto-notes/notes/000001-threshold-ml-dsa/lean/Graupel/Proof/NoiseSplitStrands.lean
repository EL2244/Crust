import Graupel.Proof.NoiseSplitFigures
import Graupel.Proof.NoiseSplitFold
import Graupel.Proof.NoiseSplitLayers
noncomputable section
namespace Graupel.Proof.Noise.Walk
open Finset Graupel.Proof.Rows Graupel.Proof.Noise.Name Graupel.Proof.Rows.Name
open Graupel.RingOk (X)

def packer (z : RingSk) : RingSk := 1 - z ^ 2 - 2 * z ^ 3 + 2 * z ^ 4
theorem packer_sums : packer RingSk.zeta5 * RingSk.zeta5 + packer (RingSk.zeta5 ^ 4) * RingSk.zeta5 ^ 4 = 5 ∧
    packer RingSk.zeta5 * RingSk.zeta5 ^ 4 + packer (RingSk.zeta5 ^ 4) * RingSk.zeta5 = 0 := by
  simp only [packer, ← pow_mul, pow_mod_of_pow_eq_one zeta5_prim.pow_eq_one (4 * _)]
  constructor
  · linear_combination (-1) * phi5 + (4 - 2 * RingSk.zeta5 - RingSk.zeta5 ^ 2) * zeta5_prim.pow_eq_one
  · linear_combination (2 * RingSk.zeta5 ^ 3 - 2 * RingSk.zeta5 ^ 2 - RingSk.zeta5) * zeta5_prim.pow_eq_one
variable {h : Hidden} {sw : Switch} (hA : Autos)
include hA
theorem unpack {T T' : RingSk} (hT : auto (1, 2, 0, 0) T = T) (hT' : auto (1, 2, 0, 0) T' = T') :
    tr5 (packer RingSk.zeta5 * (RingSk.zeta5 * T + RingSk.zeta5 ^ 4 * T')) = 5 * (T + auto (1, 1, 0, 0) T) ∧
    tr5 (packer (RingSk.zeta5 ^ 4) * (RingSk.zeta5 * T + RingSk.zeta5 ^ 4 * T')) = 5 * (T' + auto (1, 1, 0, 0) T') := by
  have a : auto (1, 2, 0, 0) RingSk.zeta5 = RingSk.zeta5 ^ 4 := (hA (1, 2, 0, 0) odd_one).2.2.1
  have b : auto (1, 2, 0, 0) (RingSk.zeta5 ^ 4) = RingSk.zeta5 := by rw [auto_five hA, pow_mod_of_pow_eq_one zeta5_prim.pow_eq_one]; simp
  have m (z) : auto (1, 2, 0, 0) (packer z) = packer (auto (1, 2, 0, 0) z) := by
    simp only [packer, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
  obtain ⟨p, q⟩ := packer_sums
  have fin {x t : RingSk} (e : x + auto (1, 2, 0, 0) x = 5 * t) : tr5 x = 5 * (t + auto (1, 1, 0, 0) t) := by
    rw [tr5_eq hA, e, map_mul, map_ofNat, mul_add]
  constructor <;> refine fin ?_ <;> rw [map_mul, map_add, map_mul, map_mul, m, b, a, hT, hT']
  · linear_combination T * p + T' * q
  · linear_combination T * q + T' * p
theorem rs6_twice (x : RingSk) : (rs 6).map ((rs 6).map x) = x := (auto_auto hA (k := 257) (k' := 257) rfl rfl ..).trans (auto_one hA x)
theorem first_level (hC : Abelian) {u : RingSk} (hu : auto (1, 2, 0, 0) u = u) : let y := swept u
    y + frob.map y + (rs 6).map (y + frob.map y) = strand 1 0 (tr7 (tr11 u)) ∧
    back 1 * (y - frob.map y - (rs 6).map (y - frob.map y)) = strand 1 1 (tr7 (tr11 u)) := by
  intro y
  have e : frob.map y = _ := frob_swept hA hC hu
  rw [e, ← swept_sum hA]
  refine ⟨Eq.trans ?_ (dbl_apply ..).symm, Eq.trans (congrArg _ ?_) (odds_apply 0 _).symm⟩
  · show _ = (y + _) + (rs 6).map (y + _)
    rw [map_add, map_add, rs6_twice hA]; abel
  · show _ = (y + _) - (rs 6).map (y + _)
    rw [map_sub, map_add, rs6_twice hA]; abel
omit hA in
theorem two_list {c d y B} (a : Near h false c (strand 1 0 y) B) (b : Near h false d (strand 1 1 y) B) :
    [c, d].length = 2 ^ 1 ∧ ∀ j < 2 ^ 1, Near h false ([c, d].getD j 0) (strand 1 j y) B := ⟨rfl, fun j hj => by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  exacts [a, b]⟩
theorem split_beside (hC : Abelian) (S : Ready h sw) (ct : RingSk × RingSk) {g k} (hg : trace (h.phase false ct) = poly g + Q * k)
    (j : Fin 16) : Beside h (split sw ct j) (mk (∑ n : Fin 16, (80 * g ⟨16 * n + j, by omega⟩) • X ^ (16 * n.val))) strandGain := by
  set f := h.phase false ct
  set u := f + auto (1, 2, 0, 0) f with hu
  have fixed : auto (1, 2, 0, 0) u = u := by
    rw [hu, map_add, auto_auto hA rfl rfl, add_comm]; exact congrArg (· + _) (auto_one hA f)
  obtain ⟨v0, v1⟩ := first_level hA hC fixed
  have y : Near h false _ (swept u) _ := S.sweep (S.double (n := rs 8) (by simp [used]) (near_self h false ct))
  have t0 := (S.double (n := rs 6) (by simp [used]) (y.add (S.main frob (by simp [used]) y))).mono v0 le_rfl
  have t1 := ((S.less (n := rs 6) (by simp [used]) (S.less (n := frob) (by simp [used]) y)).turn (512 - 1)).mono v1 le_rfl
  set w := tr7 (tr11 u) with hw
  have T := S.layer (i := 3) (by simp [used]) (S.layer (i := 2) (by simp [used]) (S.layer (i := 1) (by simp [used])
    (two_list (t0.mono rfl (le_of_eq (by ring))) t1)))
  have P := S.last (((T.2 (j / 2 * 2) (by omega)).root (n := 5) (by norm_num) zeta5_prim.pow_eq_one).add
    ((T.2 (j / 2 * 2 + 1) (by omega)).five 4))
  have hX (a) : auto (1, a, 0, 0) (RingSk.ofOk X) = RingSk.ofOk X := auto_up hA a X
  have keep (i) : auto (1, 2, 0, 0) (strand 4 i w) = strand 4 i w := by
    rw [strand_comm hC (hX 2), hw, tr7, tr11, maps_comm hC, maps_comm hC, fixed]
  have all : w + auto (1, 1, 0, 0) w = poly g + Q * k := by
    rw [← hg, trace_eq hA, tr5_eq hA, hw, hu]
    simp only [tr7, tr11, maps_comm hC, map_add]
  have val : 5 * (strand 4 j w + auto (1, 1, 0, 0) (strand 4 j w)) =
      RingSk.ofOk (∑ n : Fin 16, (80 * g ⟨16 * n + j, by omega⟩) • X ^ (16 * n.val)) + Q * (5 * strand 4 j k) := by
    rw [strand_comm hC (hX 1), ← map_add, all, map_add, ← nsmul_eq_mul Q k, map_nsmul, strand_poly hA, mul_add, mul_sum, map_sum,
      nsmul_eq_mul, mul_left_comm]
    exact congrArg (· + _) (sum_congr rfl fun n _ => by rw [map_zsmul, map_pow, zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring)
  obtain ⟨even, odd⟩ := unpack hA (keep (j / 2 * 2)) (keep (j / 2 * 2 + 1))
  unfold split
  by_cases e : j.val % 2 = 0
  · simp only [if_pos e]
    exact (P.fold hA (Real.sqrt_nonneg 50) (size_pack hA (pow_one _).symm (.inl rfl))
      (even.trans (by rwa [show j.val / 2 * 2 = j by omega]))).mono rfl (le_of_eq (by rw [strandGain, sweepGain, early]; ring))
  · simp only [if_neg e]
    exact (P.fold hA (Real.sqrt_nonneg 50) (size_pack hA rfl (.inr rfl))
      (odd.trans (by rwa [show j.val / 2 * 2 + 1 = j by omega]))).mono rfl (le_of_eq (by rw [strandGain, sweepGain, early]; ring))
omit hA
theorem traced_iff (f : RingSk) (g : Fin 256 → ℤ) : Traced f g ↔ ∃ k, trace f = poly g + Q * k := by
  rw [Traced, cong_iff, trace, maps_apply, poly]
theorem split_held (hR : Ring) (hG : Gain) : Split := fun _ _ _ ct _ hB H hg j => by
  obtain ⟨k, hk⟩ := (traced_iff ..).1 hg
  exact (close_iff strand_nonneg).2 (split_beside hR.2.1 hR.2.2.1 (ready_of hG hB H) ct hk j)
end Graupel.Proof.Noise.Walk
