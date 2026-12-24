import Prog.Proof.Arith
import Prog.Code.Parts
/-! The hints: HintBitPack step by step, and HighBits and UseHint on numbers. -/
namespace Threshold.Code
open Threshold.Lang Threshold.Pf
open Threshold.Spec
open E2E (Y bytesOf Rho Mat Wv ofFin tab rhoBytes polysQ polyQ wOfA upd)
open Vecs (T48 cut48)
open Sig.Assemble (Rq coef toq ofInts matVec)
open Classical
open Sig.Encode (packRows packRow weightTo weight hintBitPack)
open Sig.Assemble (hintBit)
variable (O : Oracle)

/-- The inner loop of Algorithm 20 after j places. -/
def rowTo (h : Nat → Bool) (st : List Nat × Nat) (j : Nat) : List Nat × Nat :=
  (List.range j).foldl (fun st j => if h j then (st.1.set st.2 j, st.2 + 1) else st) st
theorem rowTo_succ (h : Nat → Bool) (st : List Nat × Nat) (j : Nat) : rowTo h st (j + 1) =
    if h j then ((rowTo h st j).1.set (rowTo h st j).2 j, (rowTo h st j).2 + 1) else rowTo h st j := by
  rw [rowTo, foldl_range_succ]; rfl
theorem packRows_succ (h : Nat → Nat → Bool) (i : Nat) : packRows h (i + 1) =
    ((rowTo (h i) (packRows h i) 256).1.set (75 + i) (rowTo (h i) (packRows h i) 256).2, (rowTo (h i) (packRows h i) 256).2) := rfl
theorem packRows_weight (h : Nat → Nat → Bool) (i : Nat) : (packRows h i).2 = weightTo h i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    show (packRow (h i) (packRows h i)).2 = weightTo h i + (Sig.Encode.ones (h i)).length
    unfold packRow
    rw [show packRows h i = ((packRows h i).1, weightTo h i) by rw [← ih], Sig.Encode.fold_eq]; rfl

theorem high_low (x : Nat) (hx : x < 8380417) :
    MLDSA.highBits 261888 x = (((x + 261887) / 523776 % 16 : Nat) : Int) ∧
      (0 < MLDSA.lowBits 261888 x ↔ (x + 261887) / 523776 * 523776 < x) := by
  have a := MLDSA.decompose_cases Sig.Assemble.valid (x : Int)
  generalize MLDSA.highBits 261888 x = r1 at *
  generalize MLDSA.lowBits 261888 x = r0 at *
  simp only [Int.reduceSub, Int.reduceMul] at a
  omega
theorem hint_iff (x : Nat) (hx : x < 8380417) (w : Int) (hw : 0 ≤ w ∧ w < 16) :
    (hintBit x w = true ↔ (x + 261887) / 523776 % 16 ≠ w.toNat) ∧
    (MLDSA.useHint 261888 (hintBit x w) x = w ↔ ((x + 261887) / 523776 % 16 ≠ w.toNat →
      if (x + 261887) / 523776 * 523776 < x then ((x + 261887) / 523776 + 1) % 16 = w.toNat
      else ((x + 261887) / 523776 + 15) % 16 = w.toNat)) := by
  obtain ⟨a, b⟩ := high_low x hx
  have u := MLDSA.useHint_cases 261888 (hintBit x w) x
  have hb : hintBit x w = true ↔ MLDSA.highBits 261888 x ≠ w := by simp [hintBit]
  have hb' : hintBit x w = false ↔ MLDSA.highBits 261888 x = w := by simp [hintBit]
  rw [hb, hb'] at u
  rw [hb]
  generalize MLDSA.useHint 261888 (hintBit x w) x = v at *
  generalize MLDSA.highBits 261888 x = r1 at *
  generalize MLDSA.lowBits 261888 x = r0 at *
  generalize (x + 261887) / 523776 = y at *
  simp only [Int.reduceSub, Int.reduceMul, Int.reduceDiv] at u
  clear hb hb'
  split <;> omega

theorem toList_wr (a : Vec) (i v : Nat) : (wr a i v).toList = a.toList.set i v := by simp [wr]

theorem hints.spec (y r w1 : Vec) (p : Nat → Rq) (w : Nat → Nat → Int) (hy : y.size = 83) (hr : Coefs r 8 p)
    (hw : Is w1 2048 fun n => (w (n / 256) (n % 256)).toNat) (bw : ∀ i j, 0 ≤ w i j ∧ w i j < 16) :
    hints.Does O [] [y, r, w1] fun x out =>
      x = bit (weight (fun i j => hintBit (coef (p i) j) (w i j)) ≤ 75 ∧ ∀ i, i < 8 → ∀ j, j < 256 →
        MLDSA.useHint 261888 (hintBit (coef (p i) j) (w i j)) (coef (p i) j) = w i j) ∧
      (x = 1 → (out 0).toList = hintBitPack fun i j => hintBit (coef (p i) j) (w i j)) := by
  have sr : r.size = 2048 := hr.size
  have sw : w1.size = 2048 := hw.1
  have br := hr.bnd
  generalize hH : (fun i j => hintBit (coef (p i) j) (w i j)) = H
  have key : ∀ i j, i < 8 → j < 256 → (H i j = true ↔ (rd r (256 * i + j) + 261887) / 523776 % 16 ≠ rd w1 (256 * i + j)) ∧
      (MLDSA.useHint 261888 (hintBit (coef (p i) j) (w i j)) (coef (p i) j) = w i j ↔
        ((rd r (256 * i + j) + 261887) / 523776 % 16 ≠ rd w1 (256 * i + j) →
        if (rd r (256 * i + j) + 261887) / 523776 * 523776 < rd r (256 * i + j) then
          ((rd r (256 * i + j) + 261887) / 523776 + 1) % 16 = rd w1 (256 * i + j)
        else ((rd r (256 * i + j) + 261887) / 523776 + 15) % 16 = rd w1 (256 * i + j))) := by
    intro i j hi hj
    have e1 := hr.2 (256 * i + j) (by omega)
    have e2 := hw.2 (256 * i + j) (by omega)
    simp only [show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega] at e1 e2
    have c := Sig.Assemble.coef_range (p i) j
    have e3 : coef (p i) j = (rd r (256 * i + j) : Nat) := by omega
    rw [← hH, e2]; simp only [e3]
    exact hint_iff _ (br _) _ (bw i j)
  generalize hG : (fun i j => MLDSA.useHint 261888 (hintBit (coef (p i) j) (w i j)) (coef (p i) j) = w i j) = G
  have eG : ∀ i j, (MLDSA.useHint 261888 (hintBit (coef (p i) j) (w i j)) (coef (p i) j) = w i j) = G i j :=
    fun i j => by rw [← hG]
  simp only [eG] at key ⊢
  clear hG eG hH hr hw bw
  vc_start
  vc
  vc_for n = (packRows H i).2 ∧ n ≤ 256 * i ∧ (n ≤ 75 → y.toList = (packRows H i).1) ∧ ok ≤ 1 ∧
    (ok = 1 ↔ n ≤ 75 ∧ ∀ a, a < i → ∀ b, b < 256 → G a b)
  · exact ⟨rfl, by omega, fun _ => by rw [toList_zeros, hy]; rfl, by omega, by simp⟩
  · vc_for n = (rowTo (H i) (packRows H i) j).2 ∧ n₀ ≤ n ∧ n ≤ n₀ + j ∧ (n ≤ 75 → y.toList = (rowTo (H i) (packRows H i) j).1) ∧
      ok ≤ 1 ∧ (ok = 1 ↔ ok₀ = 1 ∧ ∀ b, b < j → G i b)
    · exact ⟨inv.1, by omega, by omega, inv.2.2.1, inv.2.2.2.1, by simp⟩
    · vc
      · obtain ⟨k1, k2⟩ := key i j hi_i hi_j
        rw [← hx, ← hu, ← hw] at k1 k2
        obtain ⟨i1, i2, i3, i4, i5, i6⟩ := inv
        have i0 := inv_0.2.1
        have hh := k1.2 hc
        have i7 : (ok_0 = 1 ∧ ∀ b, b < j + 1 → G i b) ↔ ok = 1 ∧ G i j := by rw [forall_lt_succ', ← and_assoc, ← i6]
        clear key k1
        vc_cut n < 75 → y.toList = (rowTo (H i) (packRows H i) j).1.set n j
        · vc
          · intro _; rw [toList_wr, i4 (by omega)]
          · intro h; omega
        · vc!
          all_goals
            rw [rowTo_succ, if_pos hh, i7, k2, ← i1]
            refine ⟨rfl, by omega, by omega, fun h => hcut (by omega), by omega, ?_⟩
            split <;> omega
      · obtain ⟨k1, k2⟩ := key i j hi_i hi_j
        rw [← hx, ← hu, ← hw] at k1 k2
        obtain ⟨i1, i2, i3, i4, i5, i6⟩ := inv
        have i7 : (ok_0 = 1 ∧ ∀ b, b < j + 1 → G i b) ↔ ok = 1 ∧ G i j := by rw [forall_lt_succ', ← and_assoc, ← i6]
        rw [rowTo_succ, if_neg (fun h => hc (k1.1 h)), i7, k2]
        exact ⟨i1, i2, by omega, i4, i5, fun h => ⟨h, fun c => absurd c hc⟩, fun h => h.1⟩
    · obtain ⟨a1, a2, a3, a4, a5⟩ := inv_0
      obtain ⟨i1, i2, i3, i4, i5, i6⟩ := inv
      vc
      · rw [packRows_succ, forall_lt_succ', i6, a5, toList_wr, i4 hc, ← i1]
        exact ⟨rfl, by omega, fun _ => rfl, i5, fun h => ⟨hc, h.1.2, h.2⟩, fun h => ⟨⟨by omega, h.2.1⟩, h.2.2⟩⟩
      · rw [packRows_succ, ← i1]
        exact ⟨rfl, by omega, fun h => absurd h hc, by omega, by omega, fun h => absurd h.1 hc⟩
  · vc
    obtain ⟨a1, a2, a3, a4, a5⟩ := inv
    rw [Sig.Encode.weight_eq, ← packRows_weight, ← a1]
    exact ⟨eq_bit a5.2 fun h => by have := mt a5.1 h; omega, fun h => a3 (a5.1 h).1⟩
end Threshold.Code
