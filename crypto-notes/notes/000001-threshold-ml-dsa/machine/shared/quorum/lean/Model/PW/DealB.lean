import Model.PW.DealA
/-! A shift of the late streams that moves keys and rows by given amounts. -/
namespace E2E.PW.Dl
open Lean.Grind MM Fields Classical Skel Skel.Dist PF2 E2E.PF
attribute [local instance] Semiring.natCast Ring.intCast

section
variable (i0 i1 : Id) (T : Nat → Tb)
def mate (i : Id) : Id := if i = i0 then i1 else i0
/-- The amount at value m of the range of l toward k. -/
def gain (l k : Id) (m : Nat) : FP :=
  if m % 8192 < 7740 then (if k = mate i0 i1 l then T (m / 8192) l l (m % 8192 - 7680) else 0) else T (m / 8192) l k (m % 8192 - 7740)
def amt (a b : Id) (n : Nat) : FP := if n < 524288 then gain i0 i1 T a b (n - 262144) else gain i0 i1 T b a (n - 524288)
def bump (lt : Ix → FP) (x : Ix) : FP := lt x + amt i0 i1 T x.2.2.1 x.2.2.2.1 x.2.2.2.2.val
theorem rdS_bump (lt : Ix → FP) (l : Lab) (a b : Id) {n : Nat} (h : n < 2 ^ 22) :
    rdS (bump i0 i1 T lt) (.inl ()) l a b n = rdS lt (.inl ()) l a b n + amt i0 i1 T a b n := by
  simp only [rdS, h, dite_true, bump]
theorem amt_lo (a b : Id) {m : Nat} (h : m < 262144) : amt i0 i1 T a b (262144 + m) = gain i0 i1 T a b m := by
  unfold amt; rw [if_pos (by omega), Nat.add_sub_cancel_left]
theorem amt_hi (a b : Id) (m : Nat) : amt i0 i1 T a b (524288 + m) = gain i0 i1 T b a m := by
  unfold amt; rw [if_neg (by omega), Nat.add_sub_cancel_left]
theorem gain_key (l k : Id) (p : Nat) {n : Nat} (h : n < 60) :
    gain i0 i1 T l k (8192 * p + 7680 + n) = if k = mate i0 i1 l then T p l l n else 0 := by
  unfold gain
  rw [show (8192 * p + 7680 + n) / 8192 = p by omega, show (8192 * p + 7680 + n) % 8192 = 7680 + n by omega, if_pos (by omega),
    Nat.add_sub_cancel_left]
theorem gain_row (l k : Id) (p : Nat) {n : Nat} (h : n < 60) : gain i0 i1 T l k (8192 * p + 7740 + n) = T p l k n := by
  unfold gain
  rw [show (8192 * p + 7740 + n) / 8192 = p by omega, show (8192 * p + 7740 + n) % 8192 = 7740 + n by omega, if_neg (by omega),
    Nat.add_sub_cancel_left]
theorem row_bump (lt : Ix → FP) (i l : Id) {p n : Nat} (hp : p < 32) (h : n < 60) :
    rowAt (rdS (bump i0 i1 T lt) (.inl ())) i l p n = rowAt (rdS lt (.inl ())) i l p n + T p i l n := by
  by_cases c : i < l
  · have e : rowNo i l p n = 262144 + (8192 * p + 7740 + n) := by unfold rowNo; rw [if_pos c]; omega
    unfold rowAt
    rw [if_pos c, if_pos c, e, rdS_bump _ _ _ _ _ _ _ (by omega), amt_lo _ _ _ _ _ (by omega), gain_row _ _ _ _ _ _ h]
  · have e : rowNo i l p n = 524288 + (8192 * p + 7740 + n) := by unfold rowNo; rw [if_neg c]; omega
    unfold rowAt
    rw [if_neg c, if_neg c, e, rdS_bump _ _ _ _ _ _ _ (by omega), amt_hi, gain_row _ _ _ _ _ _ h]
variable {i0 i1} {H : List Id} (hn : H.Nodup) (h0 : i0 ∈ H) (h1 : i1 ∈ H) (n1 : i1 ≠ i0)
include hn h0 h1 n1
theorem key_amt (i : Id) {e : Nat} (he : e < 262144) {x : FP} (hx : ∀ k, gain i0 i1 T i k e = if k = mate i0 i1 i then x else 0) :
    keyAmong (fun _ => amt i0 i1 T) H i e = x := by
  have hm : mate i0 i1 i ∈ H := by unfold mate; split <;> assumption
  have nm : (mate i0 i1 i).val ≠ i.val := fun x => by
    have := Fin.ext x; unfold mate at this; split at this
    · next y => exact n1 (this.trans y)
    · next y => exact y this.symm
  have lo : ∀ k, amt i0 i1 T i k (262144 + e) = if k = mate i0 i1 i then x else 0 := fun k => (amt_lo _ _ _ _ _ he).trans (hx k)
  have hi : ∀ k, amt i0 i1 T k i (524288 + e) = if k = mate i0 i1 i then x else 0 := fun k => (amt_hi ..).trans (hx k)
  unfold keyAmong
  rw [MM.lsum_single hn hm fun z _ hz => ?_]
  · by_cases a : i < mate i0 i1 i
    · exact (if_pos a).trans ((lo _).trans (if_pos rfl))
    · have b : mate i0 i1 i < i := by have : ¬ i.val < (mate i0 i1 i).val := a; show (mate i0 i1 i).val < i.val; omega
      exact (if_neg a).trans ((if_pos b).trans ((hi _).trans (if_pos rfl)))
  · by_cases a : i < z
    · exact (if_pos a).trans ((lo _).trans (if_neg hz))
    · by_cases b : z < i
      · exact (if_neg a).trans ((if_pos b).trans ((hi _).trans (if_neg hz)))
      · exact (if_neg a).trans (if_neg b)
theorem priv_key (lt : Ix → FP) (i : Id) {e : Nat} (he : e < 262144) {x : FP}
    (hx : ∀ k, gain i0 i1 T i k e = if k = mate i0 i1 i then x else 0) :
    privAt (rdS (bump i0 i1 T lt) (.inl ())) H i (pv + e) = privAt (rdS lt (.inl ())) H i (pv + e) + x := by
  have a : ¬ pv + e < pv := by omega
  have b : pv + e < pd := by unfold pv pd; omega
  have c : ∀ st, privAt st H i (pv + e) = keyAmong st H i e := fun st =>
    ((if_neg a).trans (if_pos b)).trans (by rw [Nat.add_sub_cancel_left])
  rw [c, c, ← key_amt T hn h0 h1 n1 i he hx]
  unfold keyAmong
  rw [← MM.lsum_add]
  refine MM.lsum_congr fun j _ => ?_
  rw [rdS_bump _ _ _ _ _ _ _ (show 262144 + e < 2 ^ 22 by omega), rdS_bump _ _ _ _ _ _ _ (show 524288 + e < 2 ^ 22 by omega)]
  split
  · rfl
  · split <;> grind
end

end E2E.PW.Dl
