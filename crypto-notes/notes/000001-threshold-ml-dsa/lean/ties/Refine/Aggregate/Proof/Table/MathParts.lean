import Aggregate.Outer.Statement.ClaimFold
import Refine.Aggregate.Proof.Table.MathBridge
open Aggregate.Iop.ClaimFold

open Finset

namespace Refine.Aggregate.Terms

open Aggregate.Iop

variable {E : Type} [Field E]

def TermList.res (L : TermList E) : List (ℕ × Template E × Run × E) :=
  L.terms.map fun t => (t.ty, L.tplOf t, t.run, t.coef)

def TermList.resValue (L : TermList E) (P : ℕ → E) (x : ℕ × Template E × Run × E) : E :=
  eqv L.lty (drop (L.MU + L.M + 2) P) x.1 * x.2.2.2 * L.tplValue x.2.1 P *
    L.runValue x.2.1.rb x.2.2.1 P

theorem TermList.value_res (L : TermList E) (P : ℕ → E) : L.value P = (L.res.map (L.resValue P)).sum := by
  rw [res, List.map_map]; rfl

theorem eqv_zeros {n h : ℕ} {p : ℕ → E} (z : ∀ k < n, p k = 0) (hh : h < 2 ^ n) :
    eqv n p h = if h = 0 then 1 else 0 := by
  split_ifs with e
  · exact prod_eq_one fun k hk => by simp [e, z k (mem_range.1 hk)]
  · obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero e
    have : i < n := by
      by_contra c
      rw [Nat.testBit_lt_two_pow (hh.trans_le (Nat.pow_le_pow_right two_pos (by omega)))] at hi
      cases hi
    exact prod_eq_zero (mem_range.2 this) (by rw [if_pos hi, z i this])

theorem eqv_tail {n N x : ℕ} {p : ℕ → E} (hn : n ≤ N) (z : ∀ k, n ≤ k → k < N → p k = 0)
    (hx : x < 2 ^ N) : eqv N p x = if x < 2 ^ n then eqv n p x else 0 := by
  have pos : 0 < 2 ^ n := by positivity
  have s := eqv_split n (N - n) p (x / 2 ^ n) (Nat.mod_lt x pos)
  have hd : x / 2 ^ n < 2 ^ (N - n) := by
    rw [Nat.div_lt_iff_lt_mul pos, ← pow_add, Nat.sub_add_cancel hn]; exact hx
  rw [Nat.add_sub_cancel' hn, Nat.div_add_mod,
    eqv_zeros (p := drop n p) (fun k hk => z (n + k) (by omega) (by omega)) hd] at s
  rw [s]
  by_cases h : x < 2 ^ n
  · simp [h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
  · rw [if_neg h, if_neg (Nat.div_pos (by omega) pos).ne', mul_zero]

theorem own_value {L L' : TermList E} (h : L.Stacked) (hU : L'.MU = L.MU) (hM : L'.M = L.M)
    (hl : L'.lty = L.lty) (hr : L'.res = L.res.filter fun x => x.1 = 0) {P : ℕ → E}
    (z : ∀ i < L.lty, P (L.MU + L.M + 2 + i) = 0) : L'.value P = L.value P := by
  have e : L'.resValue P = L.resValue P := by
    funext x; simp only [TermList.resValue, TermList.tplValue, TermList.runValue, hU, hM, hl]
  rw [L'.value_res, L.value_res, hr, e, sum_filter_ite]
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  split_ifs with c
  · rfl
  · rw [TermList.resValue, eqv_zeros (p := drop _ P) z (h.2 ▸ (h.1.2.2.2.2.2.2 t ht).1),
      if_neg (by simpa using c)]
    simp

def weighs (cols : ℕ) (x : ℕ × Template E × Run × E) : Bool :=
  8 ≤ x.1 && x.2.2.1.r0 < 2 ^ (18 - x.2.1.rb) && x.2.2.1.c0 < 2 ^ (cols - 6)

theorem accumulator_value [CharP E 2] {L L' : TermList E} {cols : ℕ} (h : L.Stacked) (h4 : L.lty = 4)
    (hc : cols ≤ L.MU) (hm : 18 ≤ L.M) (h' : L'.Formed) (hU : L'.MU = cols) (hM : L'.M = 18)
    (hl : L'.lty = 3)
    (hr : L'.res = (L.res.filter (weighs cols)).map fun x => (x.1 - 8, x.2)) {P : ℕ → E}
    (held : Held (zOf L.MU L.M cols) fun k => P k) :
    L'.value (freePt L.MU L.M cols P) = L.value P := by
  have h6 : 6 ≤ cols := hU ▸ h'.1
  have zc : ∀ k, cols ≤ k → k < L.MU → P k = 0 := fun k a b =>
    held ⟨k, by omega⟩ false (by simp [zOf, a, b])
  have zr : ∀ k, L.MU + 18 ≤ k → k < L.MU + L.M → P k = 0 := fun k a b =>
    held ⟨k, by omega⟩ false (by simp [zOf, a, b])
  have top : P (L.MU + L.M + 5) = 1 :=
    held ⟨L.MU + L.M + 5, by omega⟩ true (by
      simp only [zOf]; rw [if_neg (by omega)]; simp)
  have fr : ∀ k j, freeIx L.MU L.M cols k = j → freePt L.MU L.M cols P k = P j :=
    fun k j e => by rw [freePt, e]
  rw [L'.value_res, L.value_res, hr, List.map_map, sum_filter_ite]
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  obtain ⟨t, ht, e⟩ := List.mem_map.1 hx
  obtain ⟨hrb, -, hi⟩ := h.1.term ht
  have hty : x.1 < 2 ^ 4 := by rw [← e, ← h4, ← h.2]; exact (h.1.2.2.2.2.2.2 t ht).1
  replace hrb : x.2.1.rb = 5 ∨ x.2.1.rb = 6 := e ▸ hrb
  replace hi : ∀ i < x.2.2.1.len, x.2.2.1.r0 + x.2.2.1.sr * i < 2 ^ (L.M - x.2.1.rb) ∧
      x.2.2.1.c0 + x.2.2.1.sc * i < 2 ^ (L.MU - 6) := e ▸ hi
  have row : ∀ i < x.2.2.1.len, eqv (L.M - x.2.1.rb) (drop (L.MU + x.2.1.rb) P)
      (x.2.2.1.r0 + x.2.2.1.sr * i) = _ := fun i b =>
    eqv_tail (n := 18 - x.2.1.rb) (by omega) (fun k a b => zr _ (by omega) (by omega)) (hi i b).1
  have col : ∀ i < x.2.2.1.len, eqv (L.MU - 6) (drop 6 P) (x.2.2.1.c0 + x.2.2.1.sc * i) = _ :=
    fun i b => eqv_tail (n := cols - 6) (by omega) (fun k a b => zc _ (by omega) (by omega)) (hi i b).2
  have ty : eqv 4 (drop (L.MU + L.M + 2) P) x.1 =
      if 8 ≤ x.1 then eqv 3 (drop (L.MU + L.M + 2) P) (x.1 - 8) else 0 := by
    have t3 : drop 3 (drop (L.MU + L.M + 2) P) 0 = 1 := top
    split_ifs with c
    · have := eqv_split 3 1 (drop (L.MU + L.M + 2) P) 1 (l := x.1 - 8) (by omega)
      rw [show 2 ^ 3 * 1 + (x.1 - 8) = x.1 by omega] at this
      rw [this]; simp [eqv, t3]
    · have := eqv_split 3 1 (drop (L.MU + L.M + 2) P) 0 (l := x.1) (by omega)
      rw [Nat.mul_zero, Nat.zero_add] at this
      rw [this]; simp [eqv, t3, CharTwo.add_self_eq_zero]
  split_ifs with c
  · have mem : (x.1 - 8, x.2) ∈ L'.res := by
      rw [hr]; exact List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, c⟩, rfl⟩
    obtain ⟨u, hu, eu⟩ := List.mem_map.1 mem
    obtain ⟨-, -, hj⟩ := h'.term hu
    have e1 : L'.tplOf u = x.2.1 := congrArg (fun y => y.2.1) eu
    have e2 : u.run = x.2.2.1 := congrArg (fun y => y.2.2.1) eu
    rw [e1, e2, hU, hM] at hj
    simp only [weighs, Bool.and_eq_true, decide_eq_true_eq] at c
    simp only [Function.comp, TermList.resValue, TermList.tplValue, TermList.runValue, hU, hM, hl, h4]
    rw [ty, if_pos c.1.1]
    congr 1
    · congr 1
      · congr 1
        exact eqv_congr (fun k hk => fr _ _ (by unfold freeIx; split_ifs <;> omega)) _
      · refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
        congr 2
        · congr 1 <;>
            exact eqv_congr (fun k hk => fr _ _ (by unfold freeIx; split_ifs <;> omega)) _
        · exact eqv_congr (fun k hk => fr _ _ (by unfold freeIx; split_ifs <;> omega)) _
    · refine congrArg List.sum (List.map_congr_left fun i b => ?_)
      have b := List.mem_range.1 b
      rw [row i b, col i b, if_pos (hj i b).1, if_pos (hj i b).2]
      congr 1 <;> exact eqv_congr (fun k hk => fr _ _ (by unfold freeIx; split_ifs <;> omega)) _
  · simp only [weighs, Bool.and_eq_true, decide_eq_true_eq] at c
    rw [TermList.resValue, h4, ty]
    split_ifs with c8
    · have : L.runValue x.2.1.rb x.2.2.1 P = 0 := by
        refine List.sum_eq_zero fun y hy => ?_
        obtain ⟨i, b, rfl⟩ := List.mem_map.1 hy
        have b := List.mem_range.1 b
        rw [row i b, col i b]
        split_ifs with a1 a2
        · exact absurd ⟨⟨c8, by omega⟩, by omega⟩ c
        all_goals simp
      rw [this, mul_zero]
    · simp

end Refine.Aggregate.Terms
