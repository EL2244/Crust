import Refine.Freshet.Witness.Honest.Quiet
import Refine.Freshet.Statement.Live
import Refine.Nilas.Witness.SignsParts
/-! # A commitment that the first shift cancels is steered to that shift -/
noncomputable section
namespace Refine.Freshet.Prepare.Honest.Signing
open Common Rust Spec Classical
open Refine.RangeKeys.Spec (cut)
open Refine.Nilas.Signs (highBits_small)

theorem least_zero (l : List (ℕ × ℕ)) : least ((0, 0) :: l) = (0, 0) := by
  rw [least, List.foldl_cons, if_pos (by norm_num)]
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, if_neg (Nat.not_lt_zero _), ih]
theorem scaled (c : ℕ) : ∃ C, c * 2 ^ 20 / (q - 1) = C ∧ 8380416 * C ≤ c * 1048576 ∧ c * 1048576 < 8380416 * C + 8380416 :=
  ⟨c * 1048576 / 8380416, rfl, by omega, by omega⟩
theorem near_nat {c d C D : ℕ} (a : c < 8380417) (b : d < 8380417)
    (s : c + d ≤ 2000 ∨ (8378417 ≤ c + d ∧ c + d ≤ 8382417) ∨ 16758834 ≤ c + d)
    (ec : 8380416 * C ≤ c * 1048576 ∧ c * 1048576 < 8380416 * C + 8380416)
    (ed : 8380416 * D ≤ d * 1048576 ∧ d * 1048576 < 8380416 * D + 8380416) :
    min ((C % 2 ^ 16 + D % 2 ^ 16) % 2 ^ 16) (2 ^ 16 - (C % 2 ^ 16 + D % 2 ^ 16) % 2 ^ 16) ≤ 26868 := by
  have t : C + D ≤ 300 ∨ (1048276 ≤ C + D ∧ C + D ≤ 1048876) ∨ (2096800 ≤ C + D ∧ C + D ≤ 2097200) := by omega
  rw [← Nat.add_mod]
  generalize C + D = S at t
  omega
/-- Two values with a small sum have places whose sum is near the middle of a cell. -/
theorem phase_near {x y : Fq} (h : (x + y).valMinAbs.natAbs ≤ 2000) :
    min ((phase x + phase y) % 2 ^ 16) (2 ^ 16 - (phase x + phase y) % 2 ^ 16) ≤ 26868 := by
  have a : x.val < 8380417 := ZMod.val_lt x
  have b : y.val < 8380417 := ZMod.val_lt y
  have hq : (q : ℕ) = 8380417 := rfl
  rw [ZMod.valMinAbs_def_pos, ZMod.val_add] at h
  obtain ⟨C, eC, c⟩ := scaled x.val
  obtain ⟨D, eD, d⟩ := scaled y.val
  rw [phase, phase, eC, eD]
  refine near_nat a b ?_ c d
  simp only [hq] at h
  split at h <;> omega
theorem score_zero {w c : Vec 6 Fq} (h : size (centred (w + c)) ≤ 2000) (i : Fin 6) :
    rowScore (phases w i) (cut (unrolled (phases c i)) (512 - 0) 256) = 0 := by
  have l : (phases c i).length = 256 := List.length_ofFn
  rw [unrolled, cut, List.drop_left' (by rw [List.length_append, List.length_map, l]), List.take_of_length_le l.le, rowScore]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  have := phase_near (size_le_iff.1 h (finProdFinEquiv (i, ⟨j, hj⟩)))
  simp only [phases]
  rw [getElem!_pos _ j (by rwa [List.length_ofFn]), getElem!_pos _ j (by rwa [List.length_ofFn]), List.getElem_ofFn, List.getElem_ofFn,
    Nat.sub_eq_zero_of_le this, Nat.zero_div, Nat.zero_pow two_pos]
variable {O : Oracles} {A : Mat}
theorem best_zero (hs : O.score = rowScore) {w : Vec 6 Fq} (h : size (centred (w + column A 0)) ≤ 2000) : best O A w = (0, 0) := by
  rw [best, show List.range 512 = 0 :: (List.range 511).map (· + 1) from List.range_succ_eq_map, List.map_cons, hs,
    Finset.sum_eq_zero fun i _ => score_zero h i]
  exact least_zero _
theorem steer_zero (hs : O.score = rowScore) {W : Vec 6 Fq} (h : size (centred (W + (column A 0 + column A 1))) ≤ 2000) (v n : ℕ) :
    steer O A v W (n + 1) = ⟨v, 0, 0⟩ := by
  have b : best O A (W + rot ((0 : ℕ) : ZMod 512) (column A 1)) = (0, 0) :=
    best_zero hs (by rwa [Nat.cast_zero, rot_zero, add_assoc, add_comm (column A 1)])
  have s : (steer O A v W (n + 1)).shift = 0 := by
    simp only [steer]
    rw [List.range_succ_eq_map, List.map_cons, b]
    exact congrArg Prod.snd (least_zero _)
  have w := Quiet.steer_w1 O A v W (n + 1)
  rw [s, Nat.zero_mod, Nat.zero_div, Nat.cast_zero, rot_zero, rot_zero, add_assoc, highBits_small (h.trans (by norm_num))] at w
  exact (show steer O A v W (n + 1) = ⟨v, (steer O A v W (n + 1)).shift, (steer O A v W (n + 1)).w1⟩ from rfl).trans (by rw [s, w])

/-- The nonce that cancels the first shift. -/
def back : Pair := (fun i => if i.modNat = 0 ∧ (i.divNat = 0 ∨ i.divNat = 1) then -1 else 0, 0)
theorem back_short : size back.1 ≤ 4 ∧ size back.2 ≤ 4 :=
  ⟨size_le_iff.2 fun i => by simp only [back]; split <;> simp, size_zero.le.trans (Nat.zero_le _)⟩
theorem zero_short : size (0 : Pair).1 ≤ 4 ∧ size (0 : Pair).2 ≤ 4 :=
  ⟨size_zero.le.trans (Nat.zero_le _), size_zero.le.trans (Nat.zero_le _)⟩
theorem modq_back : modq back.1 = -shiftOf 0 := funext fun i => by
  simp only [modq, back, shiftOf, power, Pi.neg_apply, Nat.zero_mod, Nat.zero_div, Fin.ext_iff, Fin.val_zero, Fin.val_one]
  split_ifs <;> first | omega | simp
theorem image_back (A : Mat) : image A back = -(column A 0 + column A 1) := by
  rw [image, modq_back, app_neg, Quiet.app_shift A (by norm_num), Nat.zero_mod, Nat.zero_div, Nat.cast_zero, rot_zero, rot_zero,
    show back.2 = 0 from rfl, modq_zero, add_zero]
/-- The three bounds, for a short key, the nonce back and high bits 0. -/
theorem bounds {s : Pair} (hs : size s.1 ≤ 4 ∧ size s.2 ≤ 4) {W : Vec 6 Fq}
    (small : size (centred (W + (column A 0 + column A 1))) ≤ 2000) (o : Out) :
    let c := sampleInBall o; let z := modq (back.1 + scale c s.1) + shiftOf 0
    size (centred (_root_.RangeKeys.Progress.noise A c s back W)) < 261888 ∧ size (centred z) < 524288 - 196 ∧
      weight (Nilas.hintsFor (A.app z - scale c (scaleUp (high (image A s)))) 0) ≤ 55 := by
  have s1 := (size_centred_modq _).trans (size_scale_challenge_int o hs.1)
  have s2 := (size_centred_modq _).trans (size_scale_challenge_int o hs.2)
  have t0 := size_challenge_low o (image A s)
  have z : modq (back.1 + scale (sampleInBall o) s.1) + shiftOf 0 = modq (scale (sampleInBall o) s.1) := by
    rw [modq_add, modq_back]; abel
  dsimp only
  rw [z]
  refine ⟨?_, by omega, ?_⟩
  · rw [_root_.RangeKeys.Progress.noise, image_back, sub_neg_eq_add, show back.2 = 0 from rfl, zero_add]
    have := size_add (W + (column A 0 + column A 1)) (modq (scale (sampleInBall o) s.2))
    exact (size_sub ..).trans_lt (by omega)
  · have gap := gap_of_response A (sampleInBall o) 0 s
    rw [image_zero, Prod.fst_zero, Prod.snd_zero, zero_add, zero_add, zero_sub] at gap
    have u := (size_neg _).symm.trans_le (gap ▸ size_sub (modq (scale (sampleInBall o) s.2)) _)
    generalize A.app _ - _ = r at u ⊢
    have lo : lowBits 0 = 0 := funext fun i => by simp [lowBits_form, decompose_form, modpm]
    have := highBits_stable (w := 0) (s := r) (by rw [lo, size_zero]; omega)
    rw [zero_add, highBits_small (v := 0) (by simp [centred_zero, size])] at this
    simp [weight, Nilas.hintsFor, this]

end Refine.Freshet.Prepare.Honest.Signing
