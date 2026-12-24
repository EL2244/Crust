import Refine.Rime.Witness.Twin.CheckInt
/-! # The accept test -/
namespace RimeTwin.Check
open Common Finset Fips204.Twin Fips204.Pack
open Rime (times scaled accept powers cross energy)

/-- The thresholds of the coins for Z = 14,259,200,000, at 64 bits each. -/
def trials : ℕ := 0x14c000000123cca367800044541b71c9743021107ea6ecdcc2517002c0d5fda242c4cbc0351aee2217b8c2837c5acc34c6abd6bb5cf5da96481dc35555a21ada7dbed6e41d148dbdde0f68a6362da613512fb39cc27ee8d6aedfd9a05cfe7dbeaf8fecc49f8e8b5fd12ff65f6a4d3565baeffb2efb903ccd8d9ffd974f5b89dbee0ffecb9c11c00b96cfff65cb21c2d3664fffb2e4d7169dc2bfffd9723d182bf88fffecb912ef3f445ffff65c869068347ffffb2e428e6606dffffd972118bf779ffffecb9080c2d7ffffff65c83d7a32efffffb2e41e034b2fffffd9720ed3320fffffecb9075dfc1ffffff65c83ac16dffffffb2e41d5519ffffffd9720ea7a5ffffffecb9075319fffffff65c83a95efffffffb2e41d4a3fffffffd9720ea4efffffffecb907526ffffffff65c83a93ffffffffb2e41d49
/-- The sum over one row of (f y + g v) v, for v = c s. -/
noncomputable def rowSum (M E c s Y l f g : ℕ) : ℤ := now (lift M E 32768 (Nat.mul c s)) fun R => now (dig 5120 Y l) fun y =>
  sumZ 256 fun k => Int.mul (Int.add (Int.mul f (Int.subNatNat (dig 20 y k) 524288)) (Int.mul g (signed R 32768 k))) (signed R 32768 k)
/-- The exponent of the test, with the constant term L. -/
noncomputable def exponent (L C S Y : ℕ) : ℤ := now modulus fun M => now ones fun E => now (wide E 1 (dig 2 C)) fun c =>
  Int.add (Int.add (sumZ 5 fun l => rowSum M E c (rowN E S 1 l) Y l 2 1) (sumZ 6 fun l => rowSum M E c (rowN E S 4 (5 + l)) Y (5 + l) 16 2)) L
/-- The coins U pass the thresholds T at each set bit of E, or E is not positive. -/
noncomputable def verdict (T U : ℕ) (E : ℤ) : Bool := E.casesOn (fun e => now e fun e => Nat.beq e 0 ||
  allN 64 fun j => Nat.beq (dig 1 e j) 0 || Nat.blt (dig 64 U j) (dig 64 T j)) fun _ => true
/-- The verdict at the constant term L on the challenge C, the piece S, the nonce Y and the coins U. -/
noncomputable def _root_.RimeTwin.acceptN (L C S Y U : ℕ) : Bool := verdict trials U (exponent L C S Y)

theorem trials_eq : ∀ j : Fin 64, (powers 14259200000 64 192).getD j 0 = dig 64 trials j := by decide +kernel
theorem ballOf_le (C : ℕ) (k) : (ballOf C k).natAbs ≤ 2 := by have := dig_lt 2 C k; rw [ballOf]; omega
theorem rowSum_eq {C c : ℕ} (hc : Ev c (ballOf C)) (S Y l f g x : ℕ) (hx : x ≤ 4) : rowSum modulus ones c (rowN ones S x l) Y l f g =
    ∑ k : Fin 256, (f * ((dig 20 Y (256 * l + k) : ℤ) - 524288) + g * times (ballOf C) (rowOf S x l) k) * times (ballOf C) (rowOf S x l) k := by
  rw [rowSum, now_eq, now_eq, sumZ_eq, sum_range]
  refine sum_congr rfl fun k _ => ?_
  rw [(hc.mul (ev_row S x l)).signed (by decide) fun k => (times_le (ballOf_le C) (rowOf_le S x l) k).trans_lt (by omega),
    dig_row 20 _ _ _ rfl k.isLt, Int.subNatNat_eq_coe]
  rfl
theorem sum_rows {n : ℕ} (f : Fin (n * 256) → ℤ) : ∑ i, f i = ∑ l : Fin n, ∑ k : Fin 256, f (finProdFinEquiv (l, k)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
theorem scale_row {n : ℕ} (c : Fin 256 → ℤ) (v : Vec n ℤ) (l k) : scale c v (finProdFinEquiv (l, k)) = times c (part v l) k := by
  rw [scale, Negacyclic.divNat_pair, Negacyclic.modNat_pair]; rfl
theorem exponent_eq (L C S Y : ℕ) : exponent L C S Y =
    2 * (1 : ℕ) * cross (ballOf C) (scaled (pieceOf S)) (nonceOf Y) + energy (ballOf C) (scaled (pieceOf S)) + L := by
  have hc : Ev (wide ones 1 (dig 2 C)) (ballOf C) := ev_wide fun _ => rfl
  have y₁ (l : Fin 5) (k) : (nonceOf Y).1 (finProdFinEquiv (l, k)) = (dig 20 Y (256 * l + k) : ℤ) - 524288 := by
    have := part_ints 5 20 524288 Y 0 l k
    rw [zero_add] at this; exact this
  have y₂ (l : Fin 6) (k) : (nonceOf Y).2 (finProdFinEquiv (l, k)) = (dig 20 Y (256 * (5 + l) + k) : ℤ) - 524288 := part_ints 6 20 524288 Y 5 l k
  rw [exponent, now_eq, now_eq, now_eq, sumZ_eq, sumZ_eq, sum_range, sum_range]
  simp only [rowSum_eq hc _ _ _ _ _ 1 (by omega), rowSum_eq hc _ _ _ _ _ 4 le_rfl, cross, energy, Rime.dot, sum_rows (n := 5), sum_rows (n := 6),
    scale_row, part_first, part_second, y₁, y₂, Int.add_def, add_mul, mul_assoc, sum_add_distrib, ← mul_sum, sq]
  push_cast; ring
theorem verdict_eq {T U : ℕ} {P : List ℤ} (hT : ∀ j : Fin 64, P.getD j 0 = dig 64 T j) {u : Fin 64 → Rime.B 8}
    (h : ∀ m : Fin 64, Rime.le (u m) = dig 64 U m) (E : ℤ) :
    (decide (E ≤ 0) || decide (∀ j : Fin 64, E.toNat.testBit j → Rime.le (u j) < P.getD j 0)) = verdict T U E := by
  cases E with
  | negSucc n => rw [decide_eq_true (Int.negSucc_lt_zero n).le, Bool.true_or]; rfl
  | ofNat e =>
    have bit (j : ℕ) : dig 1 e j = 0 ↔ ¬ e.testBit j := by rw [dig_eq, one_mul, pow_one, Nat.testBit_eq_decide_div_mod_eq]; simp
    refine Bool.eq_iff_iff.2 ?_
    unfold verdict
    dsimp only
    simp only [now_eq, Bool.or_eq_true, decide_eq_true_eq, allN_iff, Nat.beq_eq, Nat.blt_eq, Int.ofNat_eq_natCast, Int.toNat_natCast, h,
      hT, Nat.cast_lt, bit, ← imp_iff_not_or]
    exact or_congr (by omega) ⟨fun a j hj => a ⟨j, hj⟩, fun a j => a j j.isLt⟩
theorem accept_eq (Z D L c N x u) : accept Z D L c N x u = (decide (2 * D * cross c N x + energy c N + L ≤ 0) ||
    decide (∀ j : Fin 64, (2 * D * cross c N x + energy c N + L).toNat.testBit j → Rime.le (u j) < (powers Z 64 192).getD j 0)) := rfl
theorem _root_.RimeTwin.acceptN_spec {L C S Y U : ℕ} {u : Fin 64 → Rime.B 8} (h : ∀ m : Fin 64, Rime.le (u m) = dig 64 U m) :
    accept 14259200000 1 L (ballOf C) (scaled (pieceOf S)) (nonceOf Y) u = acceptN L C S Y U :=
  (accept_eq ..).trans ((verdict_eq trials_eq h _).trans (congrArg (verdict trials U) (exponent_eq L C S Y).symm))
end RimeTwin.Check
