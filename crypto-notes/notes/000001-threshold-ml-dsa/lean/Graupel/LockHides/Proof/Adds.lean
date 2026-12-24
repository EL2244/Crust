import Graupel.LockHides.Proof.Lead
/-! # What each secret adds to the mask, and the forced order -/
noncomputable section
namespace Graupel.Lock
open Classical Finset Function Common
theorem dot_zero {S : Type} [CommRing S] (a : LockRow S) (i) : lockDot a 0 i = 0 := by simp [lockDot, ringMul]
theorem dot_smul (c : ZP) (a : LockRow ZP) (D i) : lockDot (c • a) D i = c * lockDot a D i := by
  simp only [lockDot, ringMul, mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  split_ifs <;> simp [mul_assoc]
theorem dot_single {S : Type} [CommRing S] (a : LockRow S) (i) : lockDot a (Pi.single (finProdFinEquiv (0, 0)) 1) i = a 0 i := by
  unfold lockDot ringMul
  rw [sum_eq_single 0 (fun c _ hc => sum_eq_zero fun e _ => by simp [hc]) (by simp),
    sum_eq_single 0 (fun e _ he => by simp [he]) (by simp)]
  simp
theorem term_zero (a x) : product a 0 x = 0 := dot_zero ..
theorem term_cast (a D x) : (product a D x : ZP) = lockDot (a x.divNat) (fun k => (D k : ZP)) x.modNat := by
  simp only [product, lockDot, ringMul]
  push_cast
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  split_ifs <;> simp
def share (m : Fin 5) (d b : ℤ) : ℝ := if m = 4 then b / P else P ^ m.val * d / P4
theorem mask_sub (m : Fin 5) (A D d b x) :
    mask A D d b x - mask A (update D m 0) d b x = share m d b * product (A m) (D m) x := by
  have e (j : Fin 5) : product (A j) (update D m 0 j) x = if j = m then 0 else product (A j) (D j) x := by
    split_ifs with h
    · rw [h, update_self, term_zero]
    · rw [update_of_ne h]
  simp only [mask, e, share, Fin.sum_univ_four]
  fin_cases m <;> simp [Fin.ext_iff] <;> ring
theorem whole_of_cast {y : ℤ} {w : ZP} (h : (y : ZP) = w) : Whole (y / P - w.val / P) := by
  obtain ⟨z, hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (y - w.val) P).1 (by simp [h])
  refine ⟨z, ?_⟩
  have : (y : ℝ) - w.val = P * z := by exact_mod_cast hz
  rw [← sub_div, this, mul_div_cancel_left₀ _ p_ne]
theorem fails_one {a : Picked} {l'} (h : a.rejected l' ≠ 0) : a.rejected l' = 1 := by
  unfold Picked.rejected at *; split_ifs at * <;> simp_all
theorem unit_onto {m : Fin 5} (h : m ≠ 4) {u : ZP} (hu : u ≠ 0) : ∃ e : Fin (plantCount m), unit e = u := by
  have a : u.val < 769 := u.val_lt
  have b : u.val ≠ 0 := fun z => hu ((ZMod.val_eq_zero u).1 z)
  refine ⟨⟨u.val - 1, by rw [plantCount, if_neg h]; show _ < 769 - 1; omega⟩, ?_⟩
  show ((u.val - 1 + 1 : ℕ) : ZP) = u
  rw [Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]
theorem gap_ne {a : Picked} {l'} (h : a.delta l' ≠ 0) : a.v ≠ l' := fun e => h (by simp [Picked.delta, e])
theorem adds : Adds := fun m => by
  refine ⟨fun a l' F D x => ?_, fun k lt a l' A D x => ?_⟩
  · intro d b A hl
    rw [mask_sub]
    by_cases h : d = 0
    · have hb : b ≠ 0 := fun z => by simp [lead_none.2 ⟨h, z⟩] at hl
      obtain rfl : m = 4 := by simpa [lead, h, hb] using hl.symm
      refine ⟨⟨0, by decide⟩, rfl, ?_⟩
      rw [share, if_pos rfl, show b = 1 from fails_one hb, Int.cast_one, one_div, ← div_eq_inv_mul]
      exact whole_of_cast (by rw [term_cast, show unit 0 = 1 from rfl, one_smul]; rfl)
    obtain ⟨n, u, small, -, -, -, cast, ne, leads, named, terms⟩ := leading a.v l' (gap_ne h)
    obtain rfl : .ofNat 5 (3 - n) = m := Option.some.inj ((leads b).symm.trans hl)
    have m4 : Fin.ofNat 5 (3 - n) ≠ 4 := by interval_cases n <;> decide
    have mv : (Fin.ofNat 5 (3 - n)).val = 3 - n := by interval_cases n <;> rfl
    obtain ⟨e, he⟩ := unit_onto m4 (u := u) (by rw [cast]; exact sub_ne_zero.2 ne.symm)
    have own : lockTag (.ofNat 5 (3 - n)) a.v = some (.ofNat 4 (3 - n), digitP n a.v) := by interval_cases n <;> rfl
    have hs : plantTag (.ofNat 5 (3 - n)) a.v e = lockTag (.ofNat 5 (3 - n)) l' := by
      rw [plantTag, own, named, he, cast]; simp
    refine ⟨e, hs, ?_⟩
    have t : (P : ℝ) ^ (3 - n) * _ * d / P4 = _ :=
      (terms (3 - n) (product (A (.ofNat 5 (3 - n))) (D (.ofNat 5 (3 - n))) x) (by omega)).2.2 rfl
    rw [share, if_neg m4, mv, div_mul_eq_mul_div, mul_right_comm, t, ← Int.cast_mul]
    exact whole_of_cast (by rw [Int.cast_mul, term_cast, dot_smul, he, hs, mul_comm])
  · intro d b hl
    have m4 : m ≠ 4 := (by decide : ∀ m k, turn m < turn k → m ≠ 4) m k lt
    rw [mask_sub, share, if_neg m4]
    by_cases h : d = 0
    · exact ⟨0, by simp [h]⟩
    obtain ⟨n, u, small, -, -, -, -, -, leads, -, terms⟩ := leading a.v l' (gap_ne h)
    obtain rfl : .ofNat 5 (3 - n) = k := Option.some.inj ((leads b).symm.trans hl)
    have above : 3 - n < m.val ∧ m.val ≤ 3 :=
      (by decide : ∀ m, ∀ n ≤ 3, turn m < turn (.ofNat 5 (3 - n)) → 3 - n < m.val ∧ m.val ≤ 3) m n small lt
    rw [div_mul_eq_mul_div, mul_right_comm]
    exact (terms m _ above.2).2.1 above.1
theorem not_whole {x : ℝ} (a : 0 < x) (b : x < 1) : ¬ Whole x := fun ⟨z, hz⟩ => by
  rw [hz] at a b
  have : 0 < z := by exact_mod_cast a
  have : z < 1 := by exact_mod_cast b
  omega
theorem not_vanishes {m k : Fin 5} (lt : turn k < turn m) : ¬ Vanishes m k := fun h => by
  have small : turn k ≤ 3 ∧ Fin.ofNat 5 (3 - turn k) = k ∧ (m ≠ 4 → m.val + turn k < 4) := by
    clear h; revert m k; decide
  let a : Picked := ⟨0, ⟨P ^ turn k, Nat.pow_lt_pow_right (by decide) (by omega)⟩, fun _ => false⟩
  have hd : a.delta ⟨0, by decide⟩ = (P ^ turn k : ℕ) := sub_zero _
  have hb : a.rejected ⟨0, by decide⟩ = 1 := rfl
  have := h a ⟨0, by decide⟩ (fun _ _ _ _ => 1) (fun _ => Pi.single (finProdFinEquiv (0, 0)) 1) 0 (by
    rw [hd, lead, if_pos (by norm_num [P]), padicValInt.of_nat, padicValNat.prime_pow, small.2.1])
  rw [mask_sub, product, dot_single, hd, hb, show (1 : ZP).valMinAbs = 1 from rfl, Int.cast_one, mul_one, share] at this
  have one : (1 : ℝ) < P := by norm_num [P]
  split_ifs at this with h4
  · exact not_whole (by norm_num [P]) (by norm_num [P]) this
  · refine not_whole (by rw [tt_eq]; push_cast; positivity) ?_ this
    rw [tt_eq, div_lt_one (by positivity)]
    push_cast
    rw [← pow_add]
    exact pow_lt_pow_right₀ one (small.2.2 h4)
theorem forced : Forced := by
  refine ⟨by decide, fun σ => ⟨fun h => ?_, fun h i j lt => ?_⟩⟩
  · have rises (i j) (lt : i < j) : turn (σ i) < turn (σ j) := by
      have a : ¬ turn (σ j) < turn (σ i) := fun b => not_vanishes b (h i j lt)
      have one : ∀ m k, turn m = turn k → m = k := by decide
      have b : turn (σ i) ≠ turn (σ j) := fun e => lt.ne (σ.injective (one _ _ e))
      omega
    have top : ∀ m, turn m ≤ 4 := by decide
    have back : ∀ m (i : Fin 5), turn m = i → m = order i := by decide
    have := rises 0 1 (by decide); have := rises 1 2 (by decide); have := rises 2 3 (by decide)
    have := rises 3 4 (by decide); have := top (σ 4)
    funext i
    refine back _ _ ?_
    fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> omega
  · have turns : ∀ i, turn (order i) = i := by decide
    exact (adds _).2 _ (by rw [h, turns, turns]; exact lt)
end Graupel.Lock
