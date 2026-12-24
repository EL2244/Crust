import SeedEngine.Statement.Rules
import SeedEngine.Proof.LinkCoins
import SeedEngine.Proof.Sharing
import Mathlib.Tactic.NormNum.Prime

/-! # The moduli of ties: what the facts on sizes give, and the two moduli in use -/
noncomputable section
namespace SeedEngine.Proof
open Finset Function Classical

theorem sum_testBit (n B : ℕ) : ∑ i : Fin n, 2 ^ i.val * (B.testBit i).toNat = B % 2 ^ n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Nat.mod_pow_succ]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    rw [Nat.toNat_testBit]

theorem number_le {B : Type} [Fintype B] (w : B → ℕ) (β : B → Bool) : number w β ≤ ∑ i, w i :=
  sum_le_sum fun i _ => by cases β i <;> simp

/-- The sum of a dealer is at most the largest sum. -/
theorem sum_le_most (m : Modulus) {L : Type} (s : Finset L) (a V : L → ℕ) (hs : #s ≤ 2 ^ 20) (ha : ∀ l ∈ s, a l < m.p)
    (hV : ∀ l ∈ s, a l ≠ 0 → V l < 2 ^ m.bits) : ∑ l ∈ s, a l * V l ≤ m.most := by
  calc ∑ l ∈ s, a l * V l ≤ ∑ _l ∈ s, (m.p - 1) * (2 ^ m.bits - 1) :=
        sum_le_sum fun l hl => by
          by_cases z : a l = 0
          · rw [z, zero_mul]; exact Nat.zero_le _
          · exact Nat.mul_le_mul (Nat.le_sub_one_of_lt (ha l hl)) (Nat.le_sub_one_of_lt (hV l hl z))
    _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hs

/-- The sum of a dealer of a program under a modulus is at most the largest sum. -/
theorem shape_le_most {G : Setting} [G.Chosen] {X : G.Profile} {P : G.Program} (hP : P.Shape X) {j} (hj : j ∈ P.dealers) (v : G.Seen)
    (t : G.Sums) (β : G.Num → G.Digit → Bool) :
    ∑ l ∈ P.numbers j, P.hatted v j t l * number (P.weight j l) (β l) ≤ (G.modulus t.1).most := by
  refine sum_le_most _ _ _ _ (hP.dealers j hj).2.1 (fun _ _ => hat_lt _ _) fun l hl z => number_lt _ _ ?_
  by_cases b : (G.modulus t.1).bits < 23
  · by_contra c
    refine z ?_
    have (ι : G.Tie t.1) : P.factor j l ⟨t.1, ι⟩ (P.pub (P.before (P.tied + 1) (P.replies v))) = 0 :=
      by_contra fun n => c (hP.short _ b j hj l hl ι _ n)
    simp [Setting.Program.hatted, hat, this]
  · exact ((hP.dealers j hj).2.2.2.1 l hl).1.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 b))

/-- The true quotient fits its bits and leaves no slack. -/
theorem honest_quotient {m : Modulus} (ok : m.Ok) {Z : ℕ} (hZ : Z ≤ m.most) (ν : ZMod m.p) :
    let e := ((Z : ZMod m.p) - ν).val
    let N := number m.weight (m.preimage ν)
    let k := (((Z : ℤ) - e - N) / m.p + 1).toNat
    k < 2 ^ m.kbits ∧ slack m.p Z e N k = 0 := by
  intro e N k
  have hp : (0 : ℤ) < m.p := by exact_mod_cast ok.prime.pos
  have he : (e : ℤ) < m.p := by exact_mod_cast ZMod.val_lt _
  have hN : (N : ℤ) < m.p := by
    have : N = ν.val := ok.onto ν
    rw [this]
    exact_mod_cast ZMod.val_lt _
  have hd : (m.p : ℤ) ∣ (Z : ℤ) - e - N := by
    have := (note_modEq Z N ν (by rw [show N = ν.val from ok.onto ν, ZMod.natCast_zmod_val])).symm.dvd
    rwa [Nat.cast_add, ← sub_sub] at this
  obtain ⟨c, hc⟩ := hd
  have hq : ((Z : ℤ) - e - N) / m.p = c := by rw [hc, Int.mul_ediv_cancel_left _ hp.ne']
  have low : -2 < c := by
    by_contra h
    have : (m.p : ℤ) * c ≤ m.p * (-2) := mul_le_mul_of_nonneg_left (not_lt.1 h) hp.le
    omega
  have hk : (k : ℤ) = c + 1 := by rw [show k = (c + 1).toNat by simp only [k, hq], Int.toNat_of_nonneg (by omega)]
  have high : c ≤ (m.most / m.p : ℕ) := by
    rw [Int.natCast_div, Int.le_ediv_iff_mul_le hp, mul_comm]
    omega
  refine ⟨?_, ?_⟩
  · have := ok.fits
    omega
  · rw [slack, hk, hc]
    ring

theorem largeFits : LargeFits := fun n =>
  { prime := by norm_num
    onto := fun a => by
      have h : a.val < 8380417 := ZMod.val_lt a
      show ∑ i, gammaWeight i * ((min (a.val + a.val / 1023) (2 ^ 23 - 1)).testBit i).toNat = a.val
      rw [gamma_eq, sum_testBit]
      omega
    fits := by show 2 ^ 20 * ((8380417 - 1) * (2 ^ 23 - 1)) / 8380417 + 1 < 2 ^ 43; norm_num
    under := fun Z hZ e he N hN k hk => by
      have hZ : Z ≤ 2 ^ 20 * ((8380417 - 1) * (2 ^ 23 - 1)) := hZ
      have he : e < 8380417 := he
      have hN : N ≤ 8380416 := hN.trans (by show ∑ i, gammaWeight i ≤ 8380416; decide)
      have hk : k < 2 ^ 43 := hk
      show |slack 8380417 Z e N k| < ((8380417 + 1) * 2 ^ 43 : ℕ)
      rw [abs_lt]; unfold slack; omega }

theorem smallFits : SmallFits := fun n =>
  ⟨{ prime := by norm_num
     onto := fun a => by
      have h : a.val < 1021 := ZMod.val_lt a
      show ∑ i : Fin 10, 2 ^ i.val * (a.val.testBit i).toNat = a.val
      rw [sum_testBit]
      omega
     fits := by show 2 ^ 20 * ((1021 - 1) * (2 ^ 23 - 1)) / 1021 + 1 < 2 ^ 43; norm_num
     under := fun Z hZ e he N hN k hk => by
      have hZ : Z ≤ 2 ^ 20 * ((1021 - 1) * (2 ^ 23 - 1)) := hZ
      have he : e < 1021 := he
      have hN : N ≤ 1023 := hN.trans (by show ∑ i : Fin 10, 2 ^ i.val ≤ 1023; decide)
      have hk : k < 2 ^ 43 := hk
      show |slack 1021 Z e N k| < ((1021 + 1) * 2 ^ 43 : ℕ)
      rw [abs_lt]; unfold slack; omega }, by show (1021 + 1) * 2 ^ 43 ≤ 2 ^ 66; norm_num⟩

theorem shortFits : ShortFits := fun n =>
  ⟨{ prime := by norm_num
     onto := (smallFits n).1.onto
     fits := by show 2 ^ 20 * ((1021 - 1) * (2 ^ 10 - 1)) / 1021 + 1 < 2 ^ 31; norm_num
     under := fun Z hZ e he N hN k hk => by
      have hZ : Z ≤ 2 ^ 20 * ((1021 - 1) * (2 ^ 10 - 1)) := hZ
      have he : e < 1021 := he
      have hN : N ≤ 1023 := hN.trans (by show ∑ i : Fin 10, 2 ^ i.val ≤ 1023; decide)
      have hk : k < 2 ^ 31 := hk
      show |slack 1021 Z e N k| < ((1021 + 1) * 2 ^ 31 : ℕ)
      rw [abs_lt]; unfold slack; omega }, by show (1021 + 1) * 2 ^ 31 ≤ 2 ^ 41; norm_num⟩

end SeedEngine.Proof
