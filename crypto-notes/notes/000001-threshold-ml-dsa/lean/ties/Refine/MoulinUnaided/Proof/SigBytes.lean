import Refine.MoulinUnaided.Statement.Core
import Fips204.Proof.Pack
import Fips204.Proof.HintPack
/-! # The bytes of a signature, field by field -/
noncomputable section
namespace Refine.MoulinUnaided
open Common Finset

/-- The places of row i at which h is set. -/
def rowPlaces (h : Vec 6 Bool) (i : Fin 6) : List (Fin 256) := (List.finRange 256).filter fun j => h (finProdFinEquiv (i, j))
/-- All places at which h is set, counted through the rows, in rising order. -/
def hintPlaces (h : Vec 6 Bool) : List ℕ := ((List.finRange (6 * 256)).filter fun c => h c).map Fin.val
theorem rows_range : List.finRange (6 * 256) =
    (List.finRange 6).flatMap fun i => (List.finRange 256).map fun j => finProdFinEquiv (i, j) := by decide +kernel
theorem hintPlaces_eq (h : Vec 6 Bool) : hintPlaces h = (List.finRange 6).flatMap fun i => (rowPlaces h i).map fun j => j.val + 256 * i.val := by
  rw [hintPlaces, rows_range, List.filter_flatMap, List.map_flatMap]
  refine List.flatMap_congr fun i _ => ?_
  rw [List.filter_map, List.map_map]; rfl
theorem count_below (l : List (Fin 256)) (i k : ℕ) :
    (l.map fun j => j.val + 256 * i).countP (fun a => decide (a < 256 * (k + 1))) = if i ≤ k then l.length else 0 := by
  rw [List.countP_map]
  split_ifs with c
  · exact List.countP_eq_length.2 fun j _ => by have := j.2; simp only [Function.comp, decide_eq_true_eq]; nlinarith
  · exact List.countP_eq_zero.2 fun j _ => by simp only [Function.comp, decide_eq_true_eq]; nlinarith
/-- Byte j of the 61 that hold the hints. -/
def hintByte (l : List ℕ) (j : Fin 61) : Fin 256 :=
  if j.val < 55 then Fin.ofNat 256 (l.getD j.val 0 % 256)
  else Fin.ofNat 256 (l.countP fun a => decide (a < 256 * (j.val - 55 + 1)))

theorem hint_bytes (h : Vec 6 Bool) (w : (hintPlaces h).length ≤ 55) :
    Fips204.hintBitPack Fips204.ml65 (Vector.ofFn fun (i : Fin 6) => Vector.ofFn fun k => h (finProdFinEquiv (i, k))) =
      List.ofFn (hintByte (hintPlaces h)) := by
  set v : Vector Fips204.R2 6 := Vector.ofFn fun (i : Fin 6) => Vector.ofFn fun k => h (finProdFinEquiv (i, k)) with hv
  have rows : v.toList = (List.finRange 6).map fun i => Vector.ofFn fun k => h (finProdFinEquiv (i, k)) := by
    rw [hv, Vector.toList_ofFn, List.ofFn_eq_map]
  have pl (i : Fin 6) : Fips204.places (Vector.ofFn fun k => h (finProdFinEquiv (i, k))) = rowPlaces h i := by
    simp [Fips204.places, rowPlaces]
  have ct (i : Fin 6) : (Vector.ofFn fun k => h (finProdFinEquiv (i, k))).count true = (rowPlaces h i).length := by
    rw [← Fips204.places_length, pl]
  have all : v.toList.flatMap Fips204.places = (hintPlaces h).map fun a => Fin.ofNat 256 (a % 256) := by
    rw [rows, List.flatMap_map, hintPlaces_eq, List.map_flatMap]
    refine List.flatMap_congr fun i _ => ?_
    rw [pl, List.map_map]
    exact (List.map_id _).symm.trans (List.map_congr_left fun j _ => Fin.ext (by have := j.2; simp; omega))
  have total : (v.toList.map (·.count true)).sum = (hintPlaces h).length := by
    rw [← Fips204.places_sum, all, List.length_map]
  have upto (k : ℕ) : ((v.toList.take (k + 1)).map (·.count true)).sum =
      (hintPlaces h).countP fun a => decide (a < 256 * (k + 1)) := by
    rw [hintPlaces_eq, List.countP_flatMap, rows, ← List.map_take, List.map_map]
    simp only [Function.comp_def, ct, count_below]
    rw [show List.finRange 6 = [0, 1, 2, 3, 4, 5] from rfl]
    rcases k with _ | _ | _ | _ | _ | k <;> simp
  rw [Fips204.hintBitPack_eq (p := Fips204.ml65) v (total ▸ w), all, total]
  simp only [upto]
  refine List.ext_getElem (by simp [Fips204.ml65]; omega) fun j h1 h2 => ?_
  have o : Fips204.ml65.omega = 55 := rfl
  have hj : j < 61 := by simpa using h2
  rw [List.getElem_ofFn, hintByte]
  simp only [List.getElem_append, List.length_append, List.length_map, List.length_replicate, o, List.getElem_map,
    List.getElem_replicate, List.getElem_range]
  split_ifs with c1 c2 c3 c3 c3
  · rw [List.getD_eq_getElem _ _ c2]
  · omega
  · rw [List.getD_eq_default _ _ (by omega)]; rfl
  · omega
  · omega
  · exact congrArg (fun n => Fin.ofNat 256 ((hintPlaces h).countP fun a => decide (a < 256 * (n + 1)))) (by omega)

theorem sigBytes_eq (σ : Sig) (z : size (centred σ.z) < 524288) (w : (hintPlaces σ.h).length ≤ 55) : sigBytes σ =
    σ.ct ++ bitPack 20 (fun i => (524288 - centred σ.z i).toNat) ++ List.ofFn (hintByte (hintPlaces σ.h)) := by
  have small (i) : (524288 - centred σ.z i).toNat < 2 ^ 20 := by
    have : (centred σ.z i).natAbs ≤ size (centred σ.z) := le_sup (f := fun i => (centred σ.z i).natAbs) (mem_univ i)
    omega
  rw [sigBytes, Fips204.sigEncode, hint_bytes _ w, ← Fips204.flatMap_bitPack 20 _ small, Vector.toList_ofFn, List.ofFn_eq_map,
    List.flatMap_map]
  refine congrArg₂ (· ++ ·) (congrArg (σ.ct ++ ·) (List.flatMap_congr fun i _ => ?_)) rfl
  have b : Fips204.bitlen (Fips204.ml65.gamma1 - 1 + Fips204.ml65.gamma1) = 20 := Fips204.bitlens.2.2.2.2.2.1
  rw [Fips204.bitPack_eq _ _ _ fun k => by rw [b]; simpa using small (finProdFinEquiv (i, k)), b]
  exact congrArg _ (funext fun k => by simp; rfl)
end Refine.MoulinUnaided
