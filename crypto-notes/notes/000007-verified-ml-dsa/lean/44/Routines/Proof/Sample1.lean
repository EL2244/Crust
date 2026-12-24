import Routines.Proof.Arith
import Routines.Proof.SampleMath
/-! The two phases of SampleInBall. -/
namespace MlDsa.Code
open MlDsa.Lang MlDsa.Pf MlDsa.Spec
open Problems (Y bytesOf Rho Mat tab rhoBytes polysQ polyQ upd)
open Sig.Polys (Rq coef toq ofInts matVec)
variable (O : Oracle)

/-- The accepted bytes of the stream s, and their places in the array. -/
def taken (s : Vec) (t : Nat) : List Nat := accepted (fun k => rd s (8 + k)) t
def posOf (l : List Nat) (k : Nat) : Nat := if k < l.length then l.getD k 0 else 256
theorem taken_succ (s : Vec) {t : Nat} (h : 8 ≤ t) : taken s (t + 1 - 8) = take1 (taken s (t - 8)) (rd s t) := by
  rw [show t + 1 - 8 = t - 8 + 1 by omega, taken, accepted, show 8 + (t - 8) = t by omega]; rfl
theorem posOf_append (l : List Nat) (j k : Nat) : posOf (l ++ [j]) k = if k = l.length then j else posOf l k := by
  unfold posOf
  by_cases a : k < l.length
  · rw [if_pos (by simp; omega), if_neg (by omega), if_pos a, List.getD_eq_getElem?_getD, List.getElem?_append_left a,
      ← List.getD_eq_getElem?_getD]
  · by_cases b : k = l.length
    · subst b; simp [List.getD_eq_getElem?_getD]
    · rw [if_neg (by simp; omega), if_neg b, if_neg a]

/-- The code of a coefficient: 1 for 1, 2 for -1. -/
def tri (x : Int) : Nat := (x % 3).toNat
theorem swap_step {sg : Nat → Bool} {l : List Nat} (hl : ∀ n, n < l.length → l.getD n 0 ≤ 217 + n) {d : Nat → Nat} {i j v m : Nat}
    (h0 : ∀ k, k < 256 → d k = tri (swaps sg l i k)) (hi : i < 39) (hj : j = posOf l i) (hv : v = 1 + if sg i then 1 else 0)
    (hm : m < 256) : (if m < 256 ∧ m = j then v else if m = 217 + i then (if j < 256 then d j else 0) else d m) =
      tri (swaps sg l (i + 1) m) := by
  rw [swaps]
  unfold posOf at hj
  by_cases c : i < l.length
  · rw [if_pos c] at hj ⊢
    have := hl i c
    rw [← hj] at this ⊢
    unfold Sig.sibStep
    by_cases e : m = j
    · rw [if_pos ⟨hm, e⟩, if_pos e, hv]; cases sg i <;> rfl
    · rw [if_neg (by omega), if_neg e]
      split
      · rw [if_pos (by omega), h0 j (by omega)]
      · exact h0 m hm
  · rw [if_neg c] at hj ⊢
    rw [if_neg (by omega)]
    split
    · next e => rw [if_neg (by omega), swaps_zero sg l hl i m (by omega)]; rfl
    · exact h0 m hm
theorem sib_coeff {s : Vec} {ct : Bytes} (hs : s.size = 256) (h : s.toList = stream O .shake256 (ct.take 32) 256) {k : Nat} (hk : k < 256) :
    (sib O ct).coeff k = swaps (fun t => (s.toList.getD (t / 8) 0).testBit (t % 8)) (taken s 248) 39 k := by
  have e : s.toList.drop 8 = (List.range 248).map fun k => rd s (8 + k) := by
    rw [← toList_slice_map (by omega), toList_slice, List.take_of_length_le (by simp; omega)]
  simp only [sib]
  rw [Sig.NP.coeff_ofCoeffs _ hk, ← h, e, loop_accepted]; rfl

end MlDsa.Code
