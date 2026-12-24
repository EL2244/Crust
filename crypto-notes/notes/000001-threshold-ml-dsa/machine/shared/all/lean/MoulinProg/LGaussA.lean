import MoulinProg.LDef
import MoulinProg.LGaussCode
/-! The scan of the table of Gauss, and one block of draws. -/
namespace Threshold.JPf.G
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.JCode Lean.Grind Classical
open Threshold.Num (sumN)

theorem _root_.Threshold.JCode.j_tailLo.size : j_tailLo.data.size = 155 := by decide +kernel
theorem _root_.Threshold.JCode.j_tailHi.size : j_tailHi.data.size = 121 := by decide +kernel
theorem _root_.Threshold.JCode.j_tailLo.bnd : Bnd j_tailLo.data 9223372036854775808 := Bnd.of_all (by decide) (by decide +kernel)
theorem _root_.Threshold.JCode.j_tailHi.bnd : Bnd j_tailHi.data 9223372036854775808 := Bnd.of_all (by decide) (by decide +kernel)
/-- The tail number k + 1 without the bit 2^126. -/
def tl (k : Nat) : Nat := rd j_tailLo.data k + 9223372036854775808 * rd j_tailHi.data k
theorem tails : ∀ k, k < 155 → Sig.tail gaussM (k + 1) = ((tl k + if k < 9 then 2 ^ 126 else 0 : Nat) : Int) := by decide +kernel
def magN (y : Nat) : Nat := sumN 155 fun k => if y < tl k + (if k < 9 then 2 ^ 126 else 0) then 1 else 0
theorem sum_cast (n : Nat) (f : Nat → Nat) (g : Nat → Int) (h : ∀ k, k < n → g k = f k) : Sig.sumTo n g = ((sumN n f : Nat) : Int) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Sig.sumTo, ih fun k hk => h k (by omega), h n (by omega), sumN_succ, Int.natCast_add]
theorem gcount_eq (y : Nat) : Sig.gcount gaussM y = magN y := by
  refine sum_cast _ _ _ fun k hk => ?_
  rw [tails k hk]
  generalize tl k + (if k < 9 then 2 ^ 126 else 0) = t
  unfold Sig.iv
  by_cases h : y < t
  · rw [if_pos h, if_pos (by simp only [gt_iff_lt, decide_eq_true_eq]; omega)]; rfl
  · rw [if_neg h, if_neg (by simp only [gt_iff_lt, decide_eq_true_eq]; omega)]; rfl
theorem tl_lt (k : Nat) : tl k < 2 ^ 126 := by
  have := j_tailLo.bnd k; have := j_tailHi.bnd k; unfold tl; omega
theorem tl_low {k : Nat} (h : 121 ≤ k) : tl k = rd j_tailLo.data k := by
  unfold tl; rw [rd_of_le (a := j_tailHi.data) (by rw [j_tailHi.size]; exact h), Nat.mul_zero, Nat.add_zero]
theorem limb2 {lo hi a b : Nat} (h1 : lo < 2 ^ 63) (h2 : hi < 2 ^ 63) (h3 : a < 9223372036854775808) (h4 : b < 9223372036854775808) :
    ((hi + 2 ^ 64 - b) % 2 ^ 64 + 2 ^ 64 - (lo + 2 ^ 64 - a) % 2 ^ 64 / 2 ^ 63) % 2 ^ 64 / 2 ^ 63 =
      if lo + 2 ^ 63 * hi < a + 9223372036854775808 * b then 1 else 0 := by
  have e : (lo + 2 ^ 64 - a) % 2 ^ 64 / 2 ^ 63 = if lo < a then 1 else 0 := by split <;> omega
  rw [e]; split <;> split <;> omega
theorem limb1 {lo a : Nat} (h1 : lo < 2 ^ 63) (h3 : a < 9223372036854775808) :
    (lo + 2 ^ 64 - a) % 2 ^ 64 / 2 ^ 63 = if lo < a then 1 else 0 := by split <;> omega
theorem parts (t : Nat → Nat) (t1 : ∀ k, t k < 2 ^ 126) (t2 : ∀ k, 121 ≤ k → t k < 2 ^ 63) {lo mid top : Nat} (h1 : lo < 2 ^ 63)
    (h2 : mid < 2 ^ 63) (h3 : top ≤ 1) (n1 n2 n3 : Nat) (e1 : n1 = 9) (e2 : n2 = 112) :
    sumN (n1 + n2 + n3) (fun k => if lo + 2 ^ 63 * mid + 2 ^ 126 * top < t k + (if k < 9 then 2 ^ 126 else 0) then 1 else 0) =
      if top = 1 then sumN n1 (fun k => if lo + 2 ^ 63 * mid < t k then 1 else 0)
      else sumN n1 (fun _ => 1) + sumN n2 (fun k => if lo + 2 ^ 63 * mid < t (9 + k) then 1 else 0) +
        if mid = 0 then sumN n3 (fun k => if lo < t (121 + k) then 1 else 0) else 0 := by
  rw [sumN_split, sumN_split]
  have u : ∀ k, (if n1 + k < 9 then 2 ^ 126 else 0) = 0 := fun k => if_neg (by omega)
  have u' : ∀ k, (if n1 + n2 + k < 9 then 2 ^ 126 else 0) = 0 := fun k => if_neg (by omega)
  have u0 : ∀ k, k < n1 → (if k < 9 then 2 ^ 126 else 0) = 2 ^ 126 := fun k hk => if_pos (by omega)
  simp only [u, u', Nat.add_zero]
  by_cases ht : top = 1
  · rw [if_pos ht, sumN_zero (n := n2), sumN_zero (n := n3)]
    · exact sumN_same fun k hk => by rw [u0 k hk]; exact Basics.ite_iff (by omega)
    · intro k _; have := t1 (n1 + n2 + k); exact if_neg (by omega)
    · intro k _; have := t1 (n1 + k); exact if_neg (by omega)
  · rw [if_neg ht]
    refine congr (congrArg _ (congr (congrArg _ (sumN_same fun k hk => ?_)) (sumN_same fun k _ => ?_))) ?_
    · rw [u0 k hk]; exact if_pos (by omega)
    · rw [e1]; exact Basics.ite_iff (by omega)
    · by_cases z : mid = 0
      · rw [if_pos z]
        exact sumN_same fun k _ => by rw [show n1 + n2 + k = 121 + k by omega]; exact Basics.ite_iff (by omega)
      · rw [if_neg z]
        refine sumN_zero fun k _ => if_neg ?_
        have := t2 (n1 + n2 + k) (by omega); omega
theorem magN_le (y : Nat) : magN y ≤ 155 :=
  Nat.le_trans (sumN_bound (L := 1) fun k _ => by generalize (if k < 9 then 2 ^ 126 else 0) = u; split <;> omega) (by decide)

variable (O : Oracle)
theorem _root_.Threshold.JCode.j_mag.spec (lo mid top : Nat) (h1 : lo < 2 ^ 63) (h2 : mid < 2 ^ 63) (h3 : top ≤ 1) :
    j_mag.Does O [lo, mid, top] [] fun r _ => r = magN (lo + 2 ^ 63 * mid + 2 ^ 126 * top) ∧ r ≤ 155 := by
  vc_start
  vc
  vc_for a = sumN k (fun j => if lo + 2 ^ 63 * mid < tl j then 1 else 0) ∧ a ≤ k
  · exact ⟨rfl, Nat.le_refl _⟩
  · vc
    rw [limb2 h1 h2 (j_tailLo.bnd k) (j_tailHi.bnd k)] at ha
    refine ⟨by rw [sumN_succ, ← inv.1, ha]; rfl, ?_⟩
    have := inv.2
    split at ha <;> omega
  · have i8 := inv
    vc_step 1
    have a9 : a = sumN 9 (fun j => if lo + 2 ^ 63 * mid < tl j then 1 else 0) ∧ a ≤ 9 := by
      rw [limb2 h1 h2 (j_tailLo.bnd 8) (j_tailHi.bnd 8)] at ha
      refine ⟨by rw [sumN_succ, ← i8.1, ha]; rfl, ?_⟩
      have := i8.2
      split at ha <;> omega
    vc_for b = sumN (k - 9) (fun j => if lo + 2 ^ 63 * mid < tl (9 + j) then 1 else 0) ∧ b ≤ k - 9
    · exact ⟨rfl, Nat.le_refl _⟩
    · vc
      rw [limb2 h1 h2 (j_tailLo.bnd k) (j_tailHi.bnd k)] at hb
      refine ⟨?_, ?_⟩
      · rw [show k + 1 - 9 = (k - 9) + 1 by omega, sumN_succ, ← inv.1, show 9 + (k - 9) = k by omega, hb]; rfl
      · have := inv.2
        split at hb <;> omega
    · vc_for c = sumN (k - 121) (fun j => if lo < tl (121 + j) then 1 else 0) ∧ c ≤ k - 121
      · exact ⟨rfl, Nat.le_refl _⟩
      · vc
        rw [limb1 h1 (j_tailLo.bnd k), ← tl_low lo_k] at hc
        refine ⟨?_, ?_⟩
        · rw [show k + 1 - 121 = (k - 121) + 1 by omega, sumN_succ, ← inv.1, show 121 + (k - 121) = k by omega, hc]
        · have := inv.2
          split at hc <;> omega
      · have := inv.2; have := a9.2; have := inv_1.2
        vc
        have e := parts tl tl_lt (fun k hk => by rw [tl_low hk]; exact j_tailLo.bnd k) h1 h2 h3 9 112 34 rfl rfl
        rw [← a9.1, ← show b = sumN 112 _ from inv_1.1, ← show c = sumN 34 _ from inv.1, show sumN 9 (fun _ => 1) = 9 by decide] at e
        rw [← e]
        exact ⟨rfl, magN_le _⟩

theorem le_num (l : List Nat) : ∀ n, l.length = n → num l = Num.le l 0 n := by
  induction l with
  | nil => intro n h; subst h; rfl
  | cons x l ih =>
    intro n h
    subst h
    have c : ∀ w, Num.le (x :: l) 0 (w + 1) = x + 256 * Num.le l 0 w := fun w => by
      induction w with
      | zero => simp [Num.le]
      | succ w ih =>
        rw [Num.le, ih, Num.le, Nat.zero_add, Nat.zero_add, List.getD_cons_succ, Nat.pow_succ]
        generalize l.getD w 0 = a; generalize 256 ^ w = b; grind
    rw [List.length_cons, c, ← ih _ rfl]; rfl
theorem num_cut {s : Vec} {o : Nat} (h : o + 16 ≤ s.size) :
    num (cut s.toList o 16) = Num.le s.toList o 8 + 2 ^ 64 * Num.le s.toList (o + 8) 8 := by
  rw [le_num _ 16 (by simp [cut]; omega)]
  have g : ∀ j, j < 16 → (cut s.toList o 16).getD j 0 = s.toList.getD (o + j) 0 := fun j hj => by
    simp [cut, List.getD_eq_getElem?_getD, List.getElem?_take, hj]
  simp only [Num.le, Nat.zero_add, g _ (by decide : (0 : Nat) < 16), g _ (by decide : (1 : Nat) < 16), g _ (by decide : (2 : Nat) < 16),
    g _ (by decide : (3 : Nat) < 16), g _ (by decide : (4 : Nat) < 16), g _ (by decide : (5 : Nat) < 16), g _ (by decide : (6 : Nat) < 16),
    g _ (by decide : (7 : Nat) < 16), g _ (by decide : (8 : Nat) < 16), g _ (by decide : (9 : Nat) < 16), g _ (by decide : (10 : Nat) < 16),
    g _ (by decide : (11 : Nat) < 16), g _ (by decide : (12 : Nat) < 16), g _ (by decide : (13 : Nat) < 16),
    g _ (by decide : (14 : Nat) < 16), g _ (by decide : (15 : Nat) < 16), Nat.add_assoc, Nat.reduceAdd]
  omega
theorem gauss_limbs {x y : Nat} (h : x < 2 ^ 64) : Sig.gauss gaussM (x + 2 ^ 64 * y) =
    if x % 2 = 1 then -(magN (x / 2 ^ 1 + 2 ^ 63 * (y % 2 ^ 63) + 2 ^ 126 * (y / 2 ^ 63)) : Int)
    else magN (x / 2 ^ 1 + 2 ^ 63 * (y % 2 ^ 63) + 2 ^ 126 * (y / 2 ^ 63)) := by
  unfold Sig.gauss
  rw [gcount_eq, show (x + 2 ^ 64 * y) % 2 = x % 2 by omega,
    show (x + 2 ^ 64 * y) / 2 = x / 2 ^ 1 + 2 ^ 63 * (y % 2 ^ 63) + 2 ^ 126 * (y / 2 ^ 63) by omega]
theorem signed_step {z : Int} {v b : Nat} (hv : v < 2 ^ 64) (hb : b ≤ 1) :
    (enc (2 ^ 64) z + ((v ^^^ (0 + 2 ^ 64 - b) % 2 ^ 64) + 2 ^ 64 - (0 + 2 ^ 64 - b) % 2 ^ 64) % 2 ^ 64) % 2 ^ 64 =
      enc (2 ^ 64) (z + if b = 1 then -(v : Int) else v) := by
  have e : (0 + 2 ^ 64 - b) % 2 ^ 64 = if b = 1 then 2 ^ 64 - 1 else 0 := by split <;> omega
  have n := enc_negIf (L := 2 ^ 64) (k := 64) (x := (v : Int)) (p := b = 1) rfl
  rw [enc_nat hv] at n
  rw [e, n, enc_add (by decide)]
theorem gauss_run {e s : Vec} {w : Nat} {z : Nat → Int} (he : Is e 256 fun k => enc (2 ^ 64) (z k)) (hs : s.size = 4096) (bs : Bnd s 256)
    (hw : w < 2 ^ 55) : j_gauss.Does O [w] [e, s] fun _ out =>
      Is (out 0) 256 fun k => enc (2 ^ 64) (z k + w * Sig.gauss gaussM (num (cut s.toList (16 * k) 16))) := by
  have se := he.1
  vc_start
  vc_for Fill e e₀ (fun k => enc (2 ^ 64) (z k + w * Sig.gauss gaussM (num (cut s.toList (16 * k) 16)))) k
  · exact Fill.start
  · have hk : rd e k = enc (2 ^ 64) (z k) := inv.here.trans (he.2 k hi_k)
    have bk : rd e k < 2 ^ 64 := hk ▸ enc_lt (by decide)
    vc
    · refine inv.wr (by omega) ?_
      rw [le_slice_zero (Nat.le_refl _)] at h_load64 h_load64_0
      rw [num_cut (by omega), ← h_load64_0.1, ← h_load64.1, gauss_limbs h_load64_0.2, ← h_j_mag.1, hk, hm,
        signed_step (by omega) (by omega), hv, show x % 2 ^ 1 = x % 2 from rfl]
      congr 2
      split
      · rw [Int.mul_neg, Int.natCast_mul]
      · rw [Int.natCast_mul]
  · vc; exact inv.is sz_e
end Threshold.JPf.G
