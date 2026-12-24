import Refine.Glaze.Proof.Errors
import Refine.Glaze.Witness.KeyCheck
/-! # The premises on the errors hold together -/
noncomputable section
namespace Refine.Glaze.Errors
open Aeneas Aeneas.Std Rust glaze Classical Matrix Finset
open Fips204 (R)
open Mldsa (intProduct par)
open _root_.Glaze (Elt times value Checked avg)
open _root_.Glaze.Proof
open Rotation (Space vec)
open Nonce (Rest KeyIn Drawn real exactW centres)

theorem sq_same (n : ℕ) (a : ℤ) : sq (List.replicate n a) = n * a ^ 2 := by rw [sq, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
/-- Reflections in vectors of equal entries. -/
def even : Rot :=
  let v := (List.range 257).map fun t => List.replicate (257 - t) (2 ^ 28 : ℤ)
  ⟨v, v.map sq, .replicate 257 1, []⟩
theorem even_in : ranges.rotation even := by
  have l : even.vectors.length = 257 := (List.length_map _).trans List.length_range
  refine ⟨l, rfl, List.length_replicate, fun s hs => .inl (List.mem_replicate.1 hs).2, (by norm_num : 0 < 2 ^ 10), fun t ht => ?_⟩
  have e : even.vectors[t]! = List.replicate (257 - t) (2 ^ 28 : ℤ) := by
    rw [getElem!_pos _ t (l ▸ ht)]; simp only [even, List.getElem_map, List.getElem_range]
  rw [e, sq_same, List.length_replicate]
  omega
theorem met_of (x : List R) (lx : x.length = 11) (o : R) (zero : ∀ j < 11, x[j]! = o) (ho : ∀ i : Fin 256, o[i] = 0) (w : R)
    (hw : ∀ i : Fin 256, w[i] = if i = 0 then 2 ^ 96 else 0) : Met := by
  have so : sq o.toList = 0 := by rw [sq_vector]; exact sum_eq_zero fun i _ => by rw [ho]; rfl
  have sw : sq w.toList = (2 ^ 96) ^ 2 := by
    rw [sq_vector, sum_eq_single 0 (fun i _ h => by rw [hw, if_neg h]; rfl) (by simp), hw, if_pos rfl]
  have ro (c : ℝ) : real o c = 0 := funext fun i => by rw [real, ho]; simp
  let κ := real (KeyCheck.selfAdjoint [1]) 1
  have rw' : real w (2 ^ 96 / ((1 : ℤ) : ℝ)) = κ := funext fun i => by
    simp only [κ, real, hw, KeyCheck.one_get]; split_ifs <;> norm_num
  let M : Checked (5 + 6) := ⟨fun _ => 0, κ, fun _ => 1, 16, 0, 8⟩
  have ks : M.kappaSq = fun _ => 1 := funext fun j => by
    show (value κ j).re ^ 2 = 1
    rw [KeyCheck.one_value]; simp
  have ld : M.load = fun _ => 0 := funext fun j => by simp [Checked.load, M, value]
  have var (j : ℕ) : Rest.var 5 ⟨x, 1, w, o, (1, 1), (1, 1), (1, 1)⟩ j = (1, 1) := by simp [Rest.var]
  let z : List ℤ := .replicate 257 (2 ^ 80)
  let y := (Sample.latent ⟨Sample.direction z, [], 0, 0⟩ (0, 0) even (fun _ => 0) 0).1
  refine ⟨⟨x, 1, w, o, (1, 1), (1, 1), (1, 1)⟩, x, M, 49, 44.76, 1, 0, z, even, y, y.rho / 2 ^ 64, held z,
    ⟨lx, by dsimp only; decide, by dsimp only; decide +kernel, by simp, fun j hj => ?_, (sum_eq_zero fun j hj => ?_).trans_le (by positivity), ?_, ?_, .inl rfl⟩,
    ⟨lx, fun j hj v hv => ?_⟩, by dsimp only; decide, fun j => ⟨?_, ?_, by norm_num [M]⟩, ⟨fun _ => one_pos, le_rfl, one_pos, by norm_num [M]⟩,
    ⟨KeyCheck.adjoint_of [1] 1, fun j => ?_, fun j => ?_, ?_, ?_⟩, fun j => ⟨?_, ?_⟩,
    ⟨List.length_replicate, fun v hv => ?_, ?_, even_in, _, _, _, _, rfl, rfl⟩, by simp, fun i => by simp⟩
  · dsimp only; rw [zero j hj, so]; simp
  · dsimp only; rw [zero j (mem_range.1 hj), so]; simp
  · dsimp only; rw [sw]; norm_num
  · dsimp only; rw [so]; norm_num
  · rw [zero j hj] at hv
    obtain ⟨i, hi, rfl⟩ := Vector.getElem_of_mem hv
    rw [var, show o[i] = 0 from ho ⟨i, hi⟩]; decide +kernel
  · dsimp only; rw [zero j j.isLt, ro]
  · rw [var]; norm_num [M]
  · show _ ≤ (value κ j).re
    rw [KeyCheck.one_value]; norm_num
  · rw [ks, ld]; norm_num
  · rw [ks, KeyCheck.sd_eq, avg_const]; simp only [one_pow, avg_const]; norm_num [M]
  · rw [ld, KeyCheck.sd_eq, avg_const]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, avg_const]; norm_num [M]
  · dsimp only; rw [rw', KeyCheck.one_value]; simp
  · rw [ld]; simp
  · rw [(List.mem_replicate.1 hv).2]; norm_num
  · rw [sq_same]; norm_num
theorem met : Met := met_of (.replicate 11 (.replicate 256 0)) List.length_replicate (.replicate 256 0)
  (fun j hj => by rw [getElem!_pos _ j (by rwa [List.length_replicate]), List.getElem_replicate])
  (fun i => by rw [Fin.getElem_fin, Vector.getElem_replicate]) (.ofFn fun i => if i = 0 then 2 ^ 96 else 0)
  fun i => by rw [Fin.getElem_fin, Vector.getElem_ofFn]

end Refine.Glaze.Errors
