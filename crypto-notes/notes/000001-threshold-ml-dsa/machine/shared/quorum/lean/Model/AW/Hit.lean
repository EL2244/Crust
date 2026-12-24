import Model.AW.Eta
import Model.PW.Alg
import Model.PW.FormsA
import Model.PW.Rows
import Model.PF.Prod
/-! The shift of one row of one owner, at the present set. -/
namespace E2E.AW
open Lean.Grind MM Fields Classical Skel PF2 PW PW.Al PW.Fm
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT tab

def lv (st : Lab → Id → Id → Nat → FP) (l k : Id) (r : Nat) : FP := if l < k then st .late l k (262144 + r) else st .late k l (524288 + r)
/-- Amounts g k r on the pair values of the owner l toward k. -/
def bump (l : Id) (g : Id → Nat → FP) (t : Ix → FP) : Ix → FP := fun x => t x +
  if x.2.2.1 = l ∧ l < x.2.2.2.1 ∧ 262144 ≤ x.2.2.2.2.val ∧ x.2.2.2.2.val < 524288 then g x.2.2.2.1 (x.2.2.2.2.val - 262144)
  else if x.2.2.2.1 = l ∧ x.2.2.1 < l ∧ 524288 ≤ x.2.2.2.2.val then g x.2.2.1 (x.2.2.2.2.val - 524288) else 0
theorem lv_bump (l : Id) (g : Id → Nat → FP) (t : Ix → FP) {i k : Id} (h : k ≠ i) {r : Nat} (hr : r < 262144) :
    lv (rdS (bump l g t) (.inl ())) i k r = lv (rdS t (.inl ())) i k r + if i = l then g k r else 0 := by
  have ne : k.val ≠ i.val := fun e => h (Fin.ext e)
  unfold lv rdS bump
  by_cases c : i < k
  · rw [if_pos c, if_pos c, dif_pos (by omega), dif_pos (by omega)]
    refine congrArg _ ?_
    by_cases e : i = l
    · subst e; rw [if_pos ⟨rfl, c, by simp, by show 262144 + r < _; omega⟩, if_pos rfl]; simp
    · rw [if_neg fun z => e z.1, if_neg fun z => by have : 524288 ≤ 262144 + r := z.2.2; omega, if_neg e]
  · rw [if_neg c, if_neg c, dif_pos (by omega), dif_pos (by omega)]
    refine congrArg _ ?_
    rw [if_neg fun z => by have : 524288 + r < 524288 := z.2.2.2; omega]
    by_cases e : i = l
    · subst e; rw [if_pos ⟨rfl, by show k.val < i.val; have : ¬ i.val < k.val := c; omega, by simp⟩, if_pos rfl]; simp
    · rw [if_neg fun z => e z.1, if_neg e]
theorem slice_bump {l c : Id} {g : Id → Nat → FP} (h : c ≠ l) (z : ∀ r, g c r = 0) (t : Ix → FP) : slice c (bump l g t) = slice c t := by
  funext x; unfold slice bump
  split
  · next m =>
    split
    · next a => rw [(m.resolve_left fun e => h (e.symm.trans a.1)), z, add0]
    · split
      · next a => rw [(m.resolve_right fun e => h (e.symm.trans a.1)), z, add0]
      · exact add0 _
  · rfl
theorem row_lv (st l k p e) : rowAt st l k p e = lv st l k (8192 * p + 7740 + e) := by
  unfold rowAt lv rowNo; split <;> simp only [Nat.add_assoc]
theorem key_lv (st) (G : List Id) (i n) : keyAmong st G i n = MM.lsum G fun j => if j = i then 0 else lv st i j n := by
  refine MM.lsum_congr fun j _ => ?_
  unfold lv
  by_cases c : i < j
  · rw [if_pos c, if_neg fun e => by subst e; exact Nat.lt_irrefl _ c, if_pos c]
  · by_cases d : j < i
    · rw [if_neg c, if_pos d, if_neg fun e => by subst e; exact c d, if_neg c]
    · rw [if_neg c, if_neg d, if_pos (Fin.ext (by have : ¬ i.val < j.val := c; have : ¬ j.val < i.val := d; omega))]
section
variable (V : Views) (H : List Id) (t : Ix → FP) (i : Id) {p n : Nat} (hp : p < 24) (hn : n < 60)
include hp hn
theorem xi_prv : xiAt (prv V H t i) p n = xiAt (V.a i) p n + MM.lsum H fun j => if j = i then 0 else lv (rdS t (.inl ())) i j (8192 * p + 7680 + n) := by
  rw [← key_lv]; unfold xiAt prv Sec.add privAt; dsimp only
  rw [if_neg (by omega), if_pos (by unfold pv pd; omega), show pv + 8192 * p + 7680 + n - pv = 8192 * p + 7680 + n by omega]
theorem own_prv {k : Id} (hk : k.val < 128) : ownAt (prv V H t i) p k n = ownAt (V.a i) p k n +
    if k ∈ H ∧ k ≠ i then lv (rdS t (.inl ())) i k (8192 * p + 7740 + n) else 0 := by
  have d := digits (m := 8192 * p + 60 * k.val + n) 0 (by omega) hp hk hn
  unfold ownAt prv Sec.add; dsimp only
  rw [priv_at _ _ i k (by clear d; omega) d.1 d.2.1 d.2.2, if_pos (show 8192 * p + 60 * k.val + n < 262144 by clear d; omega), row_lv]
theorem far_prv {k : Id} (hk : k.val < 128) : farAt (prv V H t i) p k n = farAt (V.a i) p k n +
    if k ∈ H ∧ k ≠ i then lv (rdS t (.inl ())) k i (8192 * p + 7740 + n) else 0 := by
  have d := digits (m := 262144 + 8192 * p + 60 * k.val + n) 1 (by omega) hp hk hn
  unfold farAt prv Sec.add; dsimp only
  rw [priv_at _ _ i k (by clear d; omega) d.1 d.2.1 d.2.2, if_neg (show ¬ 262144 + 8192 * p + 60 * k.val + n < 262144 by clear d; omega), row_lv]
end
/-- The target: owner l, the peer k0 that carries the key, phase number p, place j, the polynomial X of the shares of b_j, the set C. -/
structure Aim where
  l : Id
  k0 : Id
  p : Nat
  j : Nat
  X : FP → FP
  C : List Id
def Aim.amt (a : Aim) (d : List FP) (x : FP) (n : Nat) : FP :=
  if n / 20 = a.j then (if n % 20 < 10 then 1 else - a.X x) * ell ptP a.C x * d.getD (n % 10) 0 else 0
def Aim.g (a : Aim) (d : List FP) (k : Id) (r : Nat) : FP := if r / 8192 ≠ a.p then 0 else
  if 7740 ≤ r % 8192 then a.amt d (ptP k) (r % 8192 - 7740) else if 7680 ≤ r % 8192 ∧ k = a.k0 then a.amt d 0 (r % 8192 - 7680) else 0
theorem m0 (a b : FP) : a * 0 * b = 0 := by grind
theorem amt_old (a : Aim) (d) {c : Id} (h : c ∈ a.C) (n) : a.amt d (ptP c) n = 0 := by unfold Aim.amt; rw [ell_pt ptP h, m0, ite_self]
theorem g_old (a : Aim) (d) {c : Id} (h : c ∈ a.C) (h0 : a.k0 ∉ a.C) (r) : a.g d c r = 0 := by
  unfold Aim.g; rw [amt_old a d h, if_neg fun z : _ ∧ c = a.k0 => h0 (z.2 ▸ h), ite_self, ite_self]
theorem g_row (a : Aim) (d k) {p n : Nat} (hn : n < 60) : a.g d k (8192 * p + 7740 + n) = if p = a.p then a.amt d (ptP k) n else 0 := by
  unfold Aim.g
  rw [show (8192 * p + 7740 + n) / 8192 = p by omega, show (8192 * p + 7740 + n) % 8192 = 7740 + n by omega, if_pos (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, ite_not]
theorem g_xi (a : Aim) (d k) {p n : Nat} (hn : n < 60) : a.g d k (8192 * p + 7680 + n) = if p = a.p ∧ k = a.k0 then a.amt d 0 n else 0 := by
  unfold Aim.g
  rw [show (8192 * p + 7680 + n) / 8192 = p by omega, show (8192 * p + 7680 + n) % 8192 = 7680 + n by omega, if_neg (show ¬ 7740 ≤ 7680 + n by omega),
    Nat.add_sub_cancel_left]
  by_cases c : p = a.p <;> simp [c]
/-- What the shift adds for the place i in phase number p. -/
def Aim.by (a : Aim) (d : List FP) (i : Id) (p : Nat) (x : FP) (n : Nat) : FP := if i = a.l ∧ p = a.p then a.amt d x n else 0
theorem as3 (a b c : FP) : a + (b + c) = a + b + c := by grind
section
variable (V : Views) {H : List Id} (t : Ix → FP) (a : Aim) (d : List FP) (i : Id) {p n : Nat} (hp : p < 24) (hn : n < 60)
include hp hn
theorem xi_bump (hH : H.Nodup) (h0 : a.k0 ∈ H ∧ a.k0 ≠ a.l) :
    xiAt (prv V H (bump a.l (a.g d) t) i) p n = xiAt (prv V H t i) p n + a.by d i p 0 n := by
  rw [xi_prv V H _ i hp hn, xi_prv V H _ i hp hn, ← as3,
    ← lsum_single hH h0.1 (f := fun j => if j = a.k0 then a.by d i p 0 n else 0) (fun j _ e => if_neg e) |>.trans (if_pos rfl), ← MM.lsum_add]
  refine congrArg _ (MM.lsum_congr fun j _ => ?_)
  unfold Aim.by
  by_cases c : j = i
  · rw [if_pos c, if_pos c, add0']; split
    · next e => rw [if_neg fun z => h0.2 (e.symm.trans (c.trans z.1))]
    · rfl
  · rw [if_neg c, if_neg c, lv_bump _ _ _ c (by omega), g_xi a d j hn]
    by_cases e1 : i = a.l <;> by_cases e2 : p = a.p <;> by_cases e3 : j = a.k0 <;> simp [e1, e2, e3]
theorem own_bump {k : Id} (hk : k.val < 128 ∧ k ≠ i) (hc : k ∉ H → k ∈ a.C) :
    ownAt (prv V H (bump a.l (a.g d) t) i) p k n = ownAt (prv V H t i) p k n + a.by d i p (ptP k) n := by
  rw [own_prv V H _ i hp hn hk.1, own_prv V H _ i hp hn hk.1]; unfold Aim.by
  by_cases c : k ∈ H
  · rw [if_pos ⟨c, hk.2⟩, if_pos ⟨c, hk.2⟩, lv_bump _ _ _ hk.2 (by omega), g_row a d k hn, as3]
    by_cases e1 : i = a.l <;> by_cases e2 : p = a.p <;> simp [e1, e2]
  · rw [if_neg fun z => c z.1, if_neg fun z => c z.1, amt_old a d (hc c), ite_self, add0 (_ + 0)]
theorem far_bump {k : Id} (hk : k.val < 128 ∧ k ≠ i) (hl : a.l ∈ H) :
    farAt (prv V H (bump a.l (a.g d) t) i) p k n = farAt (prv V H t i) p k n + a.by d k p (ptP i) n := by
  rw [far_prv V H _ i hp hn hk.1, far_prv V H _ i hp hn hk.1]; unfold Aim.by
  by_cases c : k ∈ H
  · rw [if_pos ⟨c, hk.2⟩, if_pos ⟨c, hk.2⟩, lv_bump _ _ _ hk.2.symm (by omega), g_row a d i hn, as3]
    by_cases e1 : k = a.l <;> by_cases e2 : p = a.p <;> simp [e1, e2]
  · rw [if_neg fun z => c z.1, if_neg fun z => c z.1, if_neg fun z : k = a.l ∧ p = a.p => c (z.1 ▸ hl), add0 (_ + 0)]
end
def Aim.w (a : Aim) (d : List FP) (i : Id) (p j e : Nat) : FP := if i = a.l ∧ p = a.p ∧ j = a.j then d.getD e 0 else 0
theorem by_at (a : Aim) (d i p x) {j e : Nat} (he : e < 10) : a.by d i p x (20 * j + e) = ell ptP a.C x * a.w d i p j e ∧
    a.by d i p x (20 * j + 10 + e) = - (a.X x * ell ptP a.C x * a.w d i p j e) := by
  unfold Aim.by Aim.amt Aim.w
  rw [show (20 * j + e) / 20 = j by omega, show (20 * j + 10 + e) / 20 = j by omega, show (20 * j + e) % 10 = e by omega,
    show (20 * j + 10 + e) % 10 = e by omega, if_pos (show (20 * j + e) % 20 < 10 by omega), if_neg (show ¬ (20 * j + 10 + e) % 20 < 10 by omega)]
  by_cases e1 : i = a.l <;> by_cases e2 : p = a.p <;> by_cases e3 : j = a.j <;> simp only [e1, e2, e3, and_self, and_true, and_false, false_and,
    if_true, if_false] <;> grind
/-- The facts on a target. -/
structure Aim.Ok (a : Aim) (B : HBat) (V : Views) : Prop where
  v : V.Ok B
  h : B.H.Nodup ∧ a.l ∈ B.H ∧ a.k0 ∈ B.H ∧ a.k0 ≠ a.l
  c : V.C ⊆ a.C ∧ a.C.length ≤ B.f ∧ IsPoly (B.f + 1) a.X
theorem ar_f {u v x X w h : FP} (e : h = 0 ∨ x = X) : (u + w * h) * x + (v + - (X * w * h)) = u * x + v := by grind
theorem ar_g {x X w h : FP} (e : h = 0 ∨ x = X) : w * h * x + - (X * w * h) = 0 := by grind
/-- Parts on true shares stay, in all phases and at all places. -/
theorem part_bump {a : Aim} {B : HBat} {V : Views} (h : a.Ok B V) (d : List FP) (t : Ix → FP) {i : Id} (hi : i ∈ B.H) {p j : Nat} (hp : p < 24)
    (hj : j < 3) (x : FP) (hx : p = a.p → j = a.j → x = a.X (ptP i)) :
    partAt (V.partySlot B i) (prv V B.H (bump a.l (a.g d) t) i) p j x = partAt (V.partySlot B i) (prv V B.H t i) p j x := by
  obtain ⟨wn, -, lt, wl, -, hH⟩ := h.v.sets
  have mH : ∀ k, k ∈ B.H ↔ k ∈ V.W ∧ k ∉ V.C := fun k => by rw [hH, List.mem_filter, decide_eq_true_eq]
  have pl : (V.partySlot B i).peers.length + 1 = V.W.length := length_filter_ne wn ((mH i).1 hi).1
  have lp : IsPoly (B.f + 1) (ell ptP a.C) := (ell_isPoly ptP a.C).mono (Nat.succ_le_succ h.c.2.1)
  have hw : ∀ k e, a.w d k p j e = 0 ∨ x = a.X (ptP i) := fun k e => by
    unfold Aim.w; split
    · next c => exact .inr (hx c.2.1 c.2.2)
    · exact .inl rfl
  have hc : ∀ k ∈ (V.partySlot B i).peers, k ∉ B.H → k ∈ a.C := fun k m c =>
    h.c.1 (Classical.byContradiction fun z => c ((mH k).2 ⟨(List.mem_filter.1 m).1, z⟩))
  rw [part_eq (c := ⟨xiAt _ p, ownAt _ p, farAt _ p⟩) (fun _ _ => ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩) hj,
    part_eq (c := ⟨xiAt _ p, ownAt _ p, farAt _ p⟩) (fun _ _ => ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩) hj]
  refine part_same _ (wn.sublist List.filter_sublist) (fun k m => (peer_of h.v m).1) (show 2 * B.f ≤ _ by omega) _ _ j x
    (fun e y => ell ptP a.C y * a.w d i p j e) (fun e y => - (a.X y * ell ptP a.C y * a.w d i p j e))
    (fun e => lp.mul_const _) (fun e => (((h.c.2.2.mul lp).mul_const _).neg).mono (show _ ≤ 2 * B.f + 1 by omega))
    (fun e he => ?_) (fun e he k m => ?_) (fun e he l m => ?_) fun e he => ar_g (hw i e)
  · dsimp only
    rw [xi_bump V t a d i hp (by omega) h.h.1 h.h.2.2, xi_bump V t a d i hp (by omega) h.h.1 h.h.2.2, (by_at a d i p 0 he).1, (by_at a d i p 0 he).2]
    exact ⟨rfl, rfl⟩
  · dsimp only
    rw [own_bump V t a d i hp (by omega) (peer_of h.v m) (hc k m), own_bump V t a d i hp (by omega) (peer_of h.v m) (hc k m),
      (by_at a d i p _ he).1, (by_at a d i p _ he).2]
    exact ⟨rfl, rfl⟩
  · dsimp only
    rw [far_bump V t a d i hp (by omega) (peer_of h.v m) h.h.2.1, far_bump V t a d i hp (by omega) (peer_of h.v m) h.h.2.1,
      (by_at a d l p _ he).1, (by_at a d l p _ he).2]
    exact ar_f (hw l e)
theorem ar_k (s x w u v : FP) : s * (x + 1 * w) + (u + v) = s * x + u + (s * w + v) := by grind
/-- Keys move by a multiple of d. -/
theorem key_bump {a : Aim} {B : HBat} {V : Views} (h : a.Ok B V) (d : List FP) (t : Ix → FP) (i : Id) {p j : Nat} (hp : p < 24) (hj : j < 3) (s : FP) :
    keyO (prv V B.H (bump a.l (a.g d) t) i) p j s = moved (keyO (prv V B.H t i) p j s) d
      (if i = a.l ∧ p = a.p ∧ a.j ≤ j then (if j = a.j then s else 0) - a.X 0 else 0) := by
  unfold keyO moved
  refine tabE fun e he => ?_
  rw [getT _ _ _ he, xi_bump V t a d i hp (by omega) h.h.1 h.h.2.2, (by_at a d i p 0 he).1, ell_0,
    MM.lsum_congr fun u hu => xi_bump V t a d i hp (n := 20 * u + 10 + e) (by have := List.mem_range.1 hu; omega) h.h.1 h.h.2.2, MM.lsum_add, ar_k,
    MM.lsum_congr fun u _ => (by_at a d i p 0 he (j := u)).2, ell_0]
  refine congrArg _ ?_
  unfold Aim.w
  by_cases c : i = a.l ∧ p = a.p ∧ a.j ≤ j
  · rw [if_pos c, lsum_single List.nodup_range (List.mem_range.2 (Nat.lt_succ_of_le c.2.2)) fun u _ z => by rw [if_neg fun y => z y.2.2]; grind,
      if_pos (show i = a.l ∧ p = a.p ∧ a.j = a.j from ⟨c.1, c.2.1, rfl⟩)]
    by_cases q : j = a.j
    · rw [if_pos q, if_pos ⟨c.1, c.2.1, q⟩]; grind
    · rw [if_neg q, if_neg fun y => q y.2.2]; grind
  · rw [if_neg c, if_neg fun y => c ⟨y.1, y.2.1, by omega⟩, MM.lsum_eq_zero fun u hu => by
      rw [if_neg fun y => c ⟨y.1, y.2.1, by have := List.mem_range.1 hu; omega⟩]; grind]
    grind

end E2E.AW
