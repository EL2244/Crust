import Model.PF2.ChalIxB
/-! The terms of a challenge under the shift. -/
namespace E2E.PF2
open Lean.Grind MM Fields Classical Skel Skel.Dist
attribute [local instance] Semiring.natCast Ring.intCast

theorem alg1 {t τ U T R r o a m x S : FP} (s1 : τ + T = m * 0) (s2 : r + R = o) (s3 : t + S = a * 0 + x) :
    t + τ + -(U - T - R) + r = x + o - (U + S) := by grind
theorem alg2 {t τ U T R r o u : FP} (s1 : τ + T = u + U - o) (s2 : r + R = o) : t + τ + -(U - T - R) + r = u + t := by grind
theorem alg3 {a y : FP} (z : ¬ y = 0) : a / y * y = a := by grind
theorem alg4 (t τ u r : FP) : t + τ + (u - τ - r) + r = u + t := by grind

section
variable (H : List Id) (g : ChalIxIn) (p : Nat) (bs : List FP)
def xiOf (lt : Ix → FP) (i : Id) (e : Nat) : FP := keyAmong (rdS lt (.inl ())) H i (8192 * p + 7680 + e)
def tm (al : Nat → FP) (lt : Ix → FP) (i : Id) (e : Nat) : FP :=
  g.term i e (al e) (nuOf bs (e % 60 / 10)) + padAt (rdS lt (.inl ())) .late H i (8192 * p + e) +
    if e / 60 = g.pos i then xiOf H p lt i (e % 60) else 0
noncomputable def ownG (η : Id → Nat → FP) (e : Nat) : FP :=
  match H.find? fun l => g.pos l = e / 60 with | some l => η l (e % 60) | none => 0
def tau (i : Id) (e : Nat) (a : FP) : FP := g.lam i * (a * g.ell i * (g.nv i (e % 60 / 10) + nuOf bs (e % 60 / 10) * g.ell i))
noncomputable def mv (u η : Id → Nat → FP) (e : Nat) : FP :=
  if 1 + nuOf bs (e % 60 / 10) = 0 then 0 else (MM.lsum H (fun i => u i e) - ownG H g η e) / (1 + nuOf bs (e % 60 / 10))
noncomputable def dl (u η : Id → Nat → FP) (j : Id) (e : Nat) : FP :=
  u j e - tau g bs j e (mv H g bs u η e) - if e / 60 = g.pos j then η j (e % 60) else 0
theorem term_add (i : Id) (e : Nat) (A a : FP) :
    g.term i e (A + a) (nuOf bs (e % 60 / 10)) = g.term i e A (nuOf bs (e % 60 / 10)) + tau g bs i e a := by
  unfold ChalIxIn.term tau; grind
variable {H g} (hn : H.Nodup) (ok : g.Ok H)
include hn ok
theorem row_sum (η : Id → Nat → FP) (e : Nat) :
    MM.lsum H (fun i => if e / 60 = g.pos i then η i (e % 60) else 0) = ownG H g η e := by
  unfold ownG
  cases h : H.find? fun l => g.pos l = e / 60 with
  | none =>
    refine MM.lsum_eq_zero fun i hi => if_neg fun x => ?_
    have := List.find?_eq_none.1 h i hi
    simp only [decide_eq_true_eq] at this; exact this x.symm
  | some l =>
    have hl := List.mem_of_find?_eq_some h
    have e1 : g.pos l = e / 60 := by simpa using List.find?_some h
    rw [MM.lsum_single hn hl fun b hb nb => if_neg fun x => nb ((ok.2.1 b hb).2 l hl (x.symm.trans e1.symm)), if_pos e1.symm]
omit hn in
theorem tau_sum {e : Nat} (he : e < 60 * g.m) (a : FP) : MM.lsum H (fun i => tau g bs i e a) = a * (1 + nuOf bs (e % 60 / 10)) := by
  have h1 := ok.2.2.2 e he (0 + a) (nuOf bs (e % 60 / 10))
  have h0 := ok.2.2.2 e he 0 (nuOf bs (e % 60 / 10))
  simp only [term_add, MM.lsum_add] at h1
  grind
theorem tm_sum (al : Nat → FP) (lt : Ix → FP) {e : Nat} (he : e < 60 * g.m) :
    MM.lsum H (fun i => tm H g p bs al lt i e) = al e * (1 + nuOf bs (e % 60 / 10)) + ownG H g (xiOf H p lt) e := by
  unfold tm
  rw [MM.lsum_add, MM.lsum_add, ok.2.2.2 e he, row_sum hn ok]
  have : MM.lsum H (fun i => padAt (rdS lt (.inl ())) .late H i (8192 * p + e)) = 0 := pad_sum Fin.val H _
  rw [this]; grind
end

section
variable {i0 i1 : Id} {tl : List Id} {g : ChalIxIn} {p : Nat} (bs : List FP) (hn : (i0 :: tl).Nodup) (h1 : i1 ∈ tl) (ok : g.Ok (i0 :: tl))
  (hp : p < 32) (u η : Id → Nat → FP) (al : Nat → FP) (lt : Ix → FP)
include hn h1 hp
theorem xi_bump (δ : Id → Nat → FP) {i : Id} (hi : i ∈ i0 :: tl) {e : Nat} (he : e < 60) :
    xiOf (i0 :: tl) p (bump i0 i1 p δ η lt) i e = xiOf (i0 :: tl) p lt i e + η i e := by
  unfold xiOf
  rw [key_bump _ _ _ _ _ _ (by omega), key_amt p δ η hn h1 hi hp he]
include ok
theorem tm_bump {i : Id} (hi : i ∈ i0 :: tl) {e : Nat} (he : e < 60 * g.m) :
    tm (i0 :: tl) g p bs (fun e => al e + mv (i0 :: tl) g bs u η e) (bump i0 i1 p (dl (i0 :: tl) g bs u η) η lt) i e =
      if i = i0 ∧ 1 + nuOf bs (e % 60 / 10) = 0 then
        ownG (i0 :: tl) g (fun l e => xiOf (i0 :: tl) p lt l e + η l e) e - MM.lsum tl fun l => u l e + tm (i0 :: tl) g p bs al lt l e
      else u i e + tm (i0 :: tl) g p bs al lt i e := by
  have hm := ok.1
  have e4 : e < 7680 := by omega
  have x := xi_bump hn h1 hp η lt (dl (i0 :: tl) g bs u η) hi (show e % 60 < 60 by omega)
  have base : tm (i0 :: tl) g p bs (fun e => al e + mv (i0 :: tl) g bs u η e) (bump i0 i1 p (dl (i0 :: tl) g bs u η) η lt) i e =
      tm (i0 :: tl) g p bs al lt i e + tau g bs i e (mv (i0 :: tl) g bs u η e) +
        pad Fin.val (i0 :: tl) (fun a b => amt i0 i1 p (dl (i0 :: tl) g bs u η) η a b (8192 * p + e)) i +
        if e / 60 = g.pos i then η i (e % 60) else 0 := by
    unfold tm
    rw [term_add, pad_bump _ _ _ _ _ _ (by omega), x]
    split <;> grind
  rw [base]
  by_cases c : i = i0
  · subst c
    rw [pad_amt0 p _ η hn hp e4]
    have s1 := tau_sum bs ok he (mv (i :: tl) g bs u η e)
    have s2 := row_sum hn ok η e
    have s3 := tm_sum p bs hn ok al lt he
    have s4 := row_sum hn ok (fun l e => xiOf (i :: tl) p lt l e + η l e) e
    have s5 := row_sum hn ok (xiOf (i :: tl) p lt) e
    have s6 : MM.lsum (i :: tl) (fun l => if e / 60 = g.pos l then xiOf (i :: tl) p lt l (e % 60) + η l (e % 60) else 0) =
        MM.lsum (i :: tl) (fun l => if e / 60 = g.pos l then xiOf (i :: tl) p lt l (e % 60) else 0) +
        MM.lsum (i :: tl) (fun l => if e / 60 = g.pos l then η l (e % 60) else 0) := by
      rw [← MM.lsum_add]; exact MM.lsum_congr fun l _ => by split <;> grind
    rw [s6, s5, s2] at s4
    have s7 : MM.lsum tl (fun j => dl (i :: tl) g bs u η j e) = MM.lsum tl (fun j => u j e) -
        MM.lsum tl (fun j => tau g bs j e (mv (i :: tl) g bs u η e)) - MM.lsum tl fun j => if e / 60 = g.pos j then η j (e % 60) else 0 := by
      unfold dl; rw [MM.lsum_sub, MM.lsum_sub]
    rw [MM.lsum_cons] at s1 s2 s3
    rw [s7, MM.lsum_add]
    by_cases z : 1 + nuOf bs (e % 60 / 10) = 0
    · rw [if_pos (show i = i ∧ 1 + nuOf bs (e % 60 / 10) = 0 from ⟨rfl, z⟩), ← s4]
      rw [z] at s1 s3
      exact alg1 s1 s2 s3
    · rw [if_neg (show ¬ (i = i ∧ 1 + nuOf bs (e % 60 / 10) = 0) from fun h => z h.2)]
      have s8 : mv (i :: tl) g bs u η e * (1 + nuOf bs (e % 60 / 10)) = u i e + MM.lsum tl (fun j => u j e) - ownG (i :: tl) g η e := by
        unfold mv; rw [if_neg z, MM.lsum_cons]
        exact alg3 z
      exact alg2 (s1.trans s8) s2
  · have ht : i ∈ tl := (List.mem_cons.1 hi).resolve_left c
    rw [pad_amt p _ η hn ht hp e4, if_neg (show ¬ (i = i0 ∧ 1 + nuOf bs (e % 60 / 10) = 0) from fun h => c h.1)]
    unfold dl; exact alg4 ..
end

end E2E.PF2
