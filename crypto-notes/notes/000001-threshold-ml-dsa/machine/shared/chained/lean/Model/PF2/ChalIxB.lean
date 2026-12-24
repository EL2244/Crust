import Model.PF2.ChalIxA
/-! A shift of the late streams that moves pads and keys by given amounts. -/
namespace E2E.PF2
open Lean.Grind MM Fields Classical Skel Skel.Dist
attribute [local instance] Semiring.natCast Ring.intCast

section
variable (i0 i1 : Id) (p : Nat) (δ η : Id → Nat → FP)
def mate (i : Id) : Id := if i = i0 then i1 else i0
def amt (a b : Id) (n : Nat) : FP :=
  if n < 262144 then (if b = i0 then δ a (n - 8192 * p) else if a = i0 then - δ b (n - 8192 * p) else 0)
  else if n < 524288 then (if b = mate i0 i1 a then η a (n - 262144 - 8192 * p - 7680) else 0)
  else if a = mate i0 i1 b then η b (n - 524288 - 8192 * p - 7680) else 0
def bump (lt : Ix → FP) (x : Ix) : FP := lt x + amt i0 i1 p δ η x.2.2.1 x.2.2.2.1 x.2.2.2.2.val
theorem rdS_bump (lt : Ix → FP) (l : Lab) (a b : Id) {n : Nat} (h : n < 2 ^ 22) :
    rdS (bump i0 i1 p δ η lt) (.inl ()) l a b n = rdS lt (.inl ()) l a b n + amt i0 i1 p δ η a b n := by
  simp only [rdS, h, dite_true, bump]
variable {i0 i1} {tl : List Id} (hn : (i0 :: tl).Nodup)
include hn
theorem pad_amt {j : Id} (hj : j ∈ tl) {e : Nat} (hp : p < 32) (he : e < 7680) :
    pad Fin.val (i0 :: tl) (fun a b => amt i0 i1 p δ η a b (8192 * p + e)) j = δ j e := by
  have ne : j ≠ i0 := fun x => (List.nodup_cons.1 hn).1 (x ▸ hj)
  have lt : 8192 * p + e < 262144 := by omega
  have sb : 8192 * p + e - 8192 * p = e := by omega
  unfold pad
  rw [MM.lsum_cons, MM.lsum_eq_zero (l := tl) fun x hx => ?_]
  · have : j.val ≠ i0.val := fun x => ne (Fin.ext x)
    simp only [amt, lt, if_true, sb, ne, if_false]
    by_cases a : j.val < i0.val
    · simp only [a, if_true]; grind
    · have b : i0.val < j.val := by omega
      simp only [a, b, if_true, if_false]; grind
  · have nx : x ≠ i0 := fun y => (List.nodup_cons.1 hn).1 (y ▸ hx)
    simp only [amt, lt, if_true, ne, nx, if_false]
    split
    · rfl
    · split <;> grind
theorem pad_amt0 {e : Nat} (hp : p < 32) (he : e < 7680) :
    pad Fin.val (i0 :: tl) (fun a b => amt i0 i1 p δ η a b (8192 * p + e)) i0 = - MM.lsum tl fun j => δ j e := by
  have := pad_sum Fin.val (i0 :: tl) fun a b => amt i0 i1 p δ η a b (8192 * p + e)
  rw [MM.lsum_cons, MM.lsum_congr fun j hj => pad_amt p δ η hn hj hp he] at this
  grind
theorem key_amt (h1 : i1 ∈ tl) {i : Id} (hi : i ∈ i0 :: tl) {e : Nat} (hp : p < 32) (he : e < 60) :
    keyAmong (fun _ => amt i0 i1 p δ η) (i0 :: tl) i (8192 * p + 7680 + e) = η i e := by
  have n1 : i1 ≠ i0 := fun x => (List.nodup_cons.1 hn).1 (x ▸ h1)
  have hm : mate i0 i1 i ∈ i0 :: tl := by unfold mate; split <;> simp [h1]
  have nm : (mate i0 i1 i).val ≠ i.val := fun x => by
    have := Fin.ext x; unfold mate at this; split at this
    · next y => exact n1 (this.trans y)
    · next y => exact y this.symm
  have a1 : ¬ 262144 + (8192 * p + 7680 + e) < 262144 := by omega
  have a2 : 262144 + (8192 * p + 7680 + e) < 524288 := by omega
  have a3 : ¬ 524288 + (8192 * p + 7680 + e) < 262144 := by omega
  have a4 : ¬ 524288 + (8192 * p + 7680 + e) < 524288 := by omega
  have b1 : 262144 + (8192 * p + 7680 + e) - 262144 - 8192 * p - 7680 = e := by
    rw [Nat.add_sub_cancel_left, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  have b2 : 524288 + (8192 * p + 7680 + e) - 524288 - 8192 * p - 7680 = e := by
    rw [Nat.add_sub_cancel_left, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  unfold keyAmong
  rw [MM.lsum_single hn hm fun x _ hx => ?_]
  · simp only [amt, a1, a2, a3, a4, b1, b2, if_true, if_false]
    by_cases a : i < mate i0 i1 i
    · simp only [a, if_true]
    · have b : mate i0 i1 i < i := by have : ¬ i.val < (mate i0 i1 i).val := a; show (mate i0 i1 i).val < i.val; omega
      simp only [a, b, if_true, if_false]
  · simp only [amt, a1, a2, a3, a4, hx, if_true, if_false]
    split
    · rfl
    · split <;> rfl
omit hn
theorem pad_bump (lt : Ix → FP) (H : List Id) (i : Id) {n : Nat} (h : n < 2 ^ 22) :
    padAt (rdS (bump i0 i1 p δ η lt) (.inl ())) .late H i n =
      padAt (rdS lt (.inl ())) .late H i n + pad Fin.val H (fun a b => amt i0 i1 p δ η a b n) i := by
  unfold padAt
  simp only [rdS_bump _ _ _ _ _ _ _ _ _ h]
  exact pad_add Fin.val H _ _ i
theorem key_bump (lt : Ix → FP) (H : List Id) (i : Id) {n : Nat} (h : n < 262144) :
    keyAmong (rdS (bump i0 i1 p δ η lt) (.inl ())) H i n =
      keyAmong (rdS lt (.inl ())) H i n + keyAmong (fun _ => amt i0 i1 p δ η) H i n := by
  unfold keyAmong
  rw [← MM.lsum_add]
  refine MM.lsum_congr fun j _ => ?_
  rw [rdS_bump _ _ _ _ _ _ _ _ _ (show 262144 + n < 2 ^ 22 by omega), rdS_bump _ _ _ _ _ _ _ _ _ (show 524288 + n < 2 ^ 22 by omega)]
  split
  · rfl
  · split <;> grind
end

end E2E.PF2
