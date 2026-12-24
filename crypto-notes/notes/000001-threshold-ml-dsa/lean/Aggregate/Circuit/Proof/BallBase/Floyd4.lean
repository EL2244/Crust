import Aggregate.Circuit.Proof.BallBase.Floyd3
import Aggregate.Circuit.Proof.BallBase.Val
open Aggregate.Circuit.Ball

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ

variable (L : SibLayout) (z : ℕ → W)

def pos (e : ℕ) : ℕ := bval (fun b => P L z b e) 8

def S (t e : ℕ) : Bool := ((sigma L t).eval z).getLsbD e

def cAfter (t : ℕ) : Fin 256 → ℤ := sibFold (signBit L z) ((List.range (t + 1)).map (jbyte L z))

def xorUpTo (f : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => xorUpTo f n ^^ f n

theorem xorUpTo_congr {f g : ℕ → Bool} : ∀ {n : ℕ}, (∀ e < n, f e = g e) → xorUpTo f n = xorUpTo g n
  | 0, _ => rfl
  | n + 1, h => by
      rw [xorUpTo, xorUpTo, xorUpTo_congr fun e he => h e (by omega), h n (by omega)]

theorem xorUpTo_change {f g : ℕ → Bool} {e0 : ℕ} : ∀ {n : ℕ}, e0 < n → (∀ e < n, e ≠ e0 → f e = g e) →
    xorUpTo f n = (xorUpTo g n ^^ f e0 ^^ g e0)
  | 0, h, _ => by omega
  | n + 1, h0, h => by
      by_cases hn : e0 = n
      · subst hn
        rw [xorUpTo, xorUpTo, xorUpTo_congr fun e he => h e (by omega) (by omega)]
        cases xorUpTo g e0 <;> cases f e0 <;> cases g e0 <;> rfl
      · rw [xorUpTo, xorUpTo, xorUpTo_change (n := n) (by omega) fun e he hne => h e (by omega) hne,
          h n (by omega) (Ne.symm hn)]
        cases xorUpTo g n <;> cases f e0 <;> cases g e0 <;> cases g n <;> rfl

theorem xorUpTo_false {f : ℕ → Bool} : ∀ {n : ℕ}, (∀ e < n, f e = false) → xorUpTo f n = false
  | 0, _ => rfl
  | n + 1, h => by rw [xorUpTo, xorUpTo_false fun e he => h e (by omega), h n (by omega)]; rfl

theorem xorUpTo_one {f : ℕ → Bool} {e0 : ℕ} {n : ℕ} (h0 : e0 < n) (he0 : f e0 = true)
    (h : ∀ e < n, e ≠ e0 → f e = false) : xorUpTo f n = true := by
  rw [xorUpTo_change (g := fun _ => false) h0 h, xorUpTo_false fun _ _ => rfl, he0]; rfl

theorem pos_lt (e : ℕ) : pos L z e < 256 := bval_lt _ 8

theorem jbyte_lt (t : ℕ) : jbyte L z t < 256 := bval_lt _ 8

theorem bval8_eq_iff (f g : ℕ → Bool) : bval f 8 = bval g 8 ↔ ∀ b < 8, f b = g b := by
  constructor
  · intro h b hb
    have := congrArg (fun x => x.testBit b) h
    simpa [testBit_bval, hb] using this
  · exact fun h => bval_congr h

theorem pos_eq_jbyte_iff (e t : ℕ) : pos L z e = jbyte L z t ↔ ∀ b < 8, P L z b e = jbb L z t b :=
  bval8_eq_iff _ _

theorem nx_true (a b : Bool) : ((!(a ^^ b)) = true) ↔ a = b := by cases a <;> cases b <;> simp

theorem hit_eq (h4 : ∀ x ∈ step4 L, x.Ok z) {t e : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ 48) (he : e < t) :
    (E L z 4 t e && E L z 5 t e) = decide (pos L z e = jbyte L z t) := by
  rw [level4_bit h4 h1 h2 he, level5_bit h4 h1 h2 he, level_bit h4 h1 h2 he (i := 0) (by norm_num),
    level_bit h4 h1 h2 he (i := 1) (by norm_num), level_bit h4 h1 h2 he (i := 2) (by norm_num),
    level_bit h4 h1 h2 he (i := 3) (by norm_num)]
  simp only [Nat.reduceMul, Nat.reduceAdd]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, pos_eq_jbyte_iff]
  simp only [Bool.and_eq_true, nx_true]
  constructor
  · rintro ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩ b hb
    interval_cases b <;> assumption
  · intro h
    exact ⟨⟨⟨h 0 (by norm_num), h 1 (by norm_num)⟩, ⟨h 2 (by norm_num), h 3 (by norm_num)⟩⟩,
      ⟨⟨h 4 (by norm_num), h 5 (by norm_num)⟩, ⟨h 6 (by norm_num), h 7 (by norm_num)⟩⟩⟩

section Steps

variable {L z} (h4 : ∀ x ∈ step4 L, x.Ok z) {t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ 48)
include h4 h1 h2

abbrev hit (t e : ℕ) : Bool := decide (pos L z e = jbyte L z t)

theorem E6_prefix : ∀ e < t, E L z 6 t e = xorUpTo (hit (L := L) (z := z) t) (e + 1)
  | 0, he => by
      have := level6_bit h4 h1 h2 he
      rw [hit_eq L z h4 h1 h2 he] at this
      have h6 : E L z 6 t 0 = decide (pos L z 0 = jbyte L z t) := by simpa using this
      simp [xorUpTo, h6]
  | e + 1, he => by
      have := level6_bit h4 h1 h2 he
      rw [hit_eq L z h4 h1 h2 he] at this
      simp only [show 1 ≤ e + 1 by omega, decide_true, Bool.true_and, Nat.add_sub_cancel] at this
      rw [E6_prefix e (by omega)] at this
      rw [xorUpTo]
      show _ = (_ ^^ decide (pos L z (e + 1) = jbyte L z t))
      rw [← this]
      cases E L z 6 t (e + 1) <;> cases xorUpTo (hit (L := L) (z := z) t) (e + 1) <;> rfl

theorem col_eq (hc : (linCol L).eval z &&& low 49 = 0) :
    (z L.col).getLsbD t = xorUpTo (hit (L := L) (z := z) t) t := by
  rw [col_bit L z hc (by omega), E6_prefix h4 h1 h2 (t - 1) (by omega)]
  simp only [h1, decide_true, Bool.true_and]
  congr 1; omega

theorem S_old {e : ℕ} (he : e < t) :
    S L z t e = if decide (pos L z e = jbyte L z t) then signBit L z t else S L z (t - 1) e := by
  have h7 := level7_bit h4 h1 h2 he
  rw [level6_bit h4 h1 h2 he, hit_eq L z h4 h1 h2 he] at h7
  have hs : S L z t e = (E L z 7 t e ^^ (decide (1 ≤ e) && E L z 7 t (e - 1))) := by
    rw [S, sigma_bit L z h1 h2 (by omega)]
    have a : (1 ≤ e ∧ e - 1 < t) ↔ 1 ≤ e := by omega
    have b : e ≠ t := by omega
    simp only [a, he, b, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.xor_false]
    cases E L z 7 t e <;> cases (decide (1 ≤ e) && E L z 7 t (e - 1)) <;> rfl
  rw [hs]
  unfold S at *
  revert h7
  generalize decide (pos L z e = jbyte L z t) = hb
  cases hb <;> cases ((sigma L (t - 1)).eval z).getLsbD e <;> cases signBit L z t <;>
    cases (E L z 7 t e ^^ (decide (1 ≤ e) && E L z 7 t (e - 1))) <;> simp

theorem E7_prefix : ∀ e < t, E L z 7 t e = xorUpTo (S L z t) (e + 1)
  | 0, he => by
      have hs : S L z t 0 = E L z 7 t 0 := by
        rw [S, sigma_bit L z h1 h2 (by omega)]
        simp [show 0 < t by omega, show (0 : ℕ) ≠ t by omega]
      rw [xorUpTo, xorUpTo, hs]; simp
  | e + 1, he => by
      have hs : S L z t (e + 1) = (E L z 7 t (e + 1) ^^ E L z 7 t e) := by
        rw [S, sigma_bit L z h1 h2 (by omega)]
        have e1 : decide (1 ≤ e + 1 ∧ e + 1 - 1 < t) = true := by simp; omega
        have b : e + 1 ≠ t := by omega
        rw [e1, Nat.add_sub_cancel]
        simp only [he, b, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.xor_false]
        cases E L z 7 t e <;> cases E L z 7 t (e + 1) <;> rfl
      rw [xorUpTo, ← E7_prefix e (by omega), hs]
      cases E L z 7 t e <;> cases E L z 7 t (e + 1) <;> rfl

theorem S_self : S L z t t = (xorUpTo (S L z t) t ^^ SPb L z t) := by
  rw [S, sigma_bit L z h1 h2 (by omega)]
  have a : (1 ≤ t ∧ t - 1 < t) := ⟨h1, by omega⟩
  simp only [a, lt_irrefl, decide_true, decide_false, and_self, Bool.true_and, Bool.false_and, Bool.false_xor]
  rw [E7_prefix h4 h1 h2 (t - 1) (by omega), show t - 1 + 1 = t by omega]
  cases xorUpTo (S L z t) t <;> cases SPb L z t <;> rfl

end Steps

theorem S_zero (hs : (linSp L).eval z &&& low 49 = 0) {e : ℕ} (he : e < 64) :
    S L z 0 e = (decide (e = 0) && signBit L z 0) := by
  rw [S, sigma0_bit L z he, sp_bit L z hs (by norm_num)]; simp

theorem pos_eq (h4 : ∀ x ∈ step4 L, x.Ok z) {t : ℕ} (ht : t < 49) :
    pos L z t = if (z L.col).getLsbD t then 207 + t else jbyte L z t := by
  unfold pos
  rw [bval_congr (g := fun b => if (z L.col).getLsbD t then (207 + t).testBit b else jbb L z t b)
    fun b hb => plane_bit L z h4 hb ht]
  split_ifs
  · exact bval_testBit _ _ (by norm_num; omega)
  · rfl

theorem sibFold_snoc (h : ℕ → Bool) (js : List ℕ) (j : ℕ) :
    sibFold h (js ++ [j]) =
      swapIn (idx (207 + js.length)) (Fin.ofNat 256 j) (h js.length) (sibFold h js) := by
  unfold sibFold
  rw [List.zipIdx_append, List.foldl_append]
  simp

theorem cAfter_succ (t : ℕ) : cAfter L z (t + 1) =
    swapIn (idx (207 + (t + 1))) (Fin.ofNat 256 (jbyte L z (t + 1))) (signBit L z (t + 1))
      (cAfter L z t) := by
  unfold cAfter
  rw [List.range_succ, List.map_append, List.map_singleton, sibFold_snoc]
  simp

theorem cAfter_zero : cAfter L z 0 =
    swapIn (idx 207) (Fin.ofNat 256 (jbyte L z 0)) (signBit L z 0) 0 := by
  unfold cAfter sibFold; simp

end Aggregate.Circuit.Rounds.Circ
