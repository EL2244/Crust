import Refine.Rime.Witness.Twin.Best
/-! # The offset of least score at hid = 20,000, where the reach is 30 -/
namespace Refine.Ogive.Witness.Narrow
open Common Finset Fips204.Twin Fips204.Pack ShortLived.Packed
open Fips204 (joined_digit)
open Rime (co turn least Phases)
open RimeTwin hiding costN scores bestIs costN_lanes cost costN_one cost_le cost_eq lane scores_eq lane_lt score_eq bestIs_spec

/-- Each lane less 2, or 0. -/
def lessN (O d : ℕ) : ℕ := now (Nat.add d (Nat.mul 62 O)) fun e => Nat.land e (Nat.mul 63 (bitN O e 6))
def costN (O y u : ℕ) : ℕ :=
  now (Nat.land (Nat.add y (Nat.mul (Nat.add u 32) O)) (Nat.mul 255 O)) fun h => now (tentN O h) fun d => now (lessN O d) (squareN O)
/-- The score of the offset 512 i + e stands in lane 1024 i + e + 255. -/
noncomputable def scores (w a0 a1 : ℕ) : ℕ := now (mk 24576 (fun _ => mk 24 (fun _ => 1) 1024) 8) fun O =>
  now (mk 24576 (fun _ => mk 24 (fun _ => 1) 256) 8) fun M => now (mk 24 (fun _ => 1) 768) fun O' =>
  sumN 6 fun r => now (mk 24 (yN a0 r) 768) fun y => now (mk 24576 (fun i => mk 24 (xN w a1 r i) 256) 8) fun x =>
    sumN 256 fun u => Nat.mul (Nat.land (sameN O x u) M) (costN O' y u)
/-- The offset κ has the score m, those before it have a larger one, and none has a smaller one. -/
noncomputable def bestIs (w a0 a1 κ m : ℕ) : Bool := now (scores w a0 a1) fun N => allN 8 fun i => allN 512 fun e =>
  now (dig 24 N (Nat.add (Nat.add (Nat.mul 1024 i) e) 255)) fun s => now (Nat.add (Nat.mul 512 i) e) fun j =>
    cond (Nat.blt j κ) (Nat.blt m s) (cond (Nat.beq j κ) (Nat.beq m s) (Nat.ble m s))

section
variable {n : ℕ} {f : ℕ → ℕ}
theorem lessN_lanes (h : ∀ j < n, f j ≤ 63) : lessN (joined 24 (fun _ => 1) n) (joined 24 f n) = joined 24 (fun j => lessN 1 (f j)) n := by
  simp only [lessN, now_eq]
  show (joined 24 f n + 62 * _) &&& 63 * bitN _ (joined 24 f n + 62 * _) 6 = _
  have fit := fits_of (n := n) (f := fun j => f j + 62 * 1) 125 (by decide) fun j hj => by have := h j hj; omega
  rw [lanes_mul, lanes_add, bitN_lanes fit (by decide), lanes_mul,
    lanes_and fit (fits_of 63 (by decide) fun j _ => by have := bitN_le (f j + 62 * 1) 6; omega)]
  rfl
theorem costN_lanes (h : ∀ j < n, f j < 256) {u : ℕ} (hu : u < 256) :
    costN (joined 24 (fun _ => 1) n) (joined 24 f n) u = joined 24 (fun j => costN 1 (f j) u) n := by
  simp only [costN, now_eq]
  show squareN _ (lessN _ (tentN _ ((joined 24 f n + (u + 32) * _) &&& 255 * _))) = _
  rw [lanes_mul, lanes_mul, lanes_add, lanes_and (fits_of 600 (by decide) fun j hj => by have := h j hj; omega)
    (fits_of 255 (by decide) fun j _ => by omega), tentN_lanes fun j _ => Nat.and_le_right,
    lessN_lanes fun j _ => by rw [tentN, now_eq]; exact Nat.and_le_right.trans (by simp only [Nat.mul_eq, Nat.sub_eq]; omega),
    squareN_lanes (fits_of 63 (by decide) fun j _ => by
      rw [lessN, now_eq]; exact Nat.and_le_right.trans (Nat.mul_le_mul_left 63 (bitN_le ..)))]
  rfl
end
def cost (g : ℕ) : ℕ := if g < 30 then (30 - g) ^ 2 else (g - 226) ^ 2
theorem costN_one (y u : ℕ) : costN 1 y u = cost ((u + y) % 256) := by
  have all : ∀ g < 256, squareN 1 (lessN 1 (tentN 1 ((g + 32) % 256))) = cost g := by decide +kernel
  have e : Nat.land (Nat.add y (Nat.mul (Nat.add u 32) 1)) (Nat.mul 255 1) = ((u + y) % 256 + 32) % 256 := by
    show (y + (u + 32) * 1) &&& (2 ^ 8 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]; omega
  rw [costN, now_eq, now_eq, now_eq, e, all _ (Nat.mod_lt _ (by decide))]
theorem cost_le : ∀ g < 256, cost g ≤ 1024 := by decide +kernel
theorem cost_eq : ∀ g : ℕ, g < 256 → max ((30 : ℕ) - |if (g : ℤ) < 128 then (g : ℤ) else g - 256|) 0 ^ 2 = (cost g : ℤ) := by decide +kernel
/-- What lane P of row i holds. -/
def lane (w a0 a1 i P : ℕ) : ℕ := ∑ r ∈ range 6, ∑ k ∈ range 256,
  if k ≤ P ∧ P - k < 768 then cost ((xN w a1 r i k + yN a0 r (P - k)) % 256) else 0
theorem scores_eq (w a0 a1 : ℕ) : scores w a0 a1 = joined 24 (fun l => lane w a0 a1 (l / 1024) (l % 1024)) (1024 * 8) := by
  simp only [scores, now_eq, mk_eq, sumN_eq, Nat.mul_eq]
  have one (r u : ℕ) (hu : u ∈ range 256) : Nat.land (sameN (joined 24576 (fun _ => joined 24 (fun _ => 1) 1024) 8)
      (joined 24576 (fun i => joined 24 (xN w a1 r i) 256) 8) u) (joined 24576 (fun _ => joined 24 (fun _ => 1) 256) 8) *
      costN (joined 24 (fun _ => 1) 768) (joined 24 (yN a0 r) 768) u =
      joined 24 (fun l => ∑ k ∈ range 256, if k ≤ l % 1024 ∧ l % 1024 - k < 768 then
        (if xN w a1 r (l / 1024) k = u then 1 else 0) * cost ((u + yN a0 r (l % 1024 - k)) % 256) else 0) (1024 * 8) := by
    rw [sameN_rows (xN_lt w a1 r) (mem_range.1 hu), rows_mul, ← lanes_rows fun i P => ∑ k ∈ range 256, if k ≤ P ∧ P - k < 768 then
      (if xN w a1 r i k = u then 1 else 0) * cost ((u + yN a0 r (P - k)) % 256) else 0]
    refine joined_congr fun i hi => ?_
    rw [costN_lanes (f := yN a0 r) (fun j _ => coN_lt _) (mem_range.1 hu), lanes_prod]
    simp only [costN_one]
  rw [sum_congr rfl fun r _ => (sum_congr rfl (one r)).trans (lanes_sum ..), lanes_sum]
  refine joined_congr fun l _ => sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  split_ifs
  · simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range, xN_lt, if_true]
  · exact sum_const_zero
theorem lane_lt (w a0 a1 i P : ℕ) : lane w a0 a1 i P < 2 ^ 24 := by
  refine (sum_le_card_nsmul _ _ (256 * 1024) fun r _ => (sum_le_card_nsmul _ _ 1024 fun k _ => ?_).trans (by simp)).trans_lt (by simp)
  split_ifs
  exacts [cost_le _ (Nat.mod_lt _ (by decide)), Nat.zero_le _]

theorem score_eq (w a0 a1 : ℕ) (κ : Fin 4096) : (∑ p, let g : ℤ := (((co ((phasesOf w a0 a1).a κ p) ^^^ 128) + co ((phasesOf w a0 a1).b κ p)) % 256 : ℕ)
    max ((30 : ℕ) - |if g < 128 then g else g - 256|) 0 ^ 2) = lane w a0 a1 (κ / 512) (κ % 512 + 255) := by
  have := κ.isLt
  rw [lane, Nat.cast_sum, sum_range, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  rw [Nat.cast_sum, sum_range]
  refine sum_congr rfl fun k _ => ?_
  have := k.isLt
  have v (N) : (fun p : Fin (6 * 256) => (Vector.ofFn (rests (2 ^ 16) 6 16 N))[p]) = rests (2 ^ 16) 6 16 N :=
    funext fun p => Vector.getElem_ofFn ..
  dsimp only
  rw [cost_eq _ (Nat.mod_lt _ (by decide : 0 < 256)), if_pos (by omega)]
  simp only [Phases.a, Phases.b, phasesOf, v, congrFun (v w)]
  rw [turn_ext _ (by omega), turn_ext _ (by omega), rests, ← Nat.cast_add, co_cast, co_cast, xN, yN, now_eq, now_eq, finProdFinEquiv_apply_val,
    add_comm k.val, show (k.val + 512 - κ.val % 512) % 512 = Nat.mod (Nat.sub 767 (κ.val % 512 + 255 - k.val)) 512 from by
      show _ = (767 - (κ.val % 512 + 255 - k.val)) % 512; omega]
  rfl
theorem bestIs_spec {w a0 a1 m : ℕ} {κ : Fin 4096} (h : bestIs w a0 a1 κ m = true) : (phasesOf w a0 a1).best 20000 = κ := by
  have r : ((20000 ^ 2 + 49 * 2 ^ 26 / 12).sqrt * 24 / 10 * 4096 + q / 2) / q = 30 := by decide +kernel
  have s (j : Fin 4096) : let s := lane w a0 a1 (j / 512) (j % 512 + 255)
      if j.val < κ.val then m < s else if j.val = κ.val then m = s else m ≤ s := by
    have := j.isLt
    rw [bestIs, now_eq, allN_iff] at h
    have := allN_iff _ |>.1 (h (j / 512) (by omega)) (j % 512) (by omega)
    rw [now_eq, now_eq, scores_eq, dig_eq, joined_digit (fun l _ => lane_lt ..) (by simp only [Nat.add_eq, Nat.mul_eq]; omega)] at this
    simp only [Nat.add_eq, Nat.mul_eq, Nat.div_add_mod, Bool.cond_eq_ite, Nat.blt_eq, Nat.beq_eq,
      show (1024 * (j.val / 512) + j.val % 512 + 255) / 1024 = j.val / 512 by omega,
      show (1024 * (j.val / 512) + j.val % 512 + 255) % 1024 = j.val % 512 + 255 by omega] at this
    dsimp only
    split_ifs at this ⊢ <;> simpa using this
  have own := s κ
  simp only [lt_irrefl, if_false, if_true] at own
  simp only [Phases.best, r, score_eq, Fin.getElem_fin, Vector.getElem_ofFn]
  rw [least_at _ κ (fun j c => ?_) fun j => ?_, Option.getD_some]
  all_goals
    have := s j
    dsimp only at this ⊢
    split_ifs at this <;> omega
end Refine.Ogive.Witness.Narrow
