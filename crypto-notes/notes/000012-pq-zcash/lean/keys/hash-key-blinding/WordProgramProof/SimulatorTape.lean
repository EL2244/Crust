import WordProgramProof.FixedCoinRuns
/-! On fixed coins the honest run is the simulator's run on the tape that it spells. -/
open Finset Classical Polynomial
namespace TowerProofs.SlotPrograms
open PT
variable {K Msg Cell Qq S : Type} [Field K]
theorem ex_lt {n i} (d : Fin n → K) (h : i < n) : ex d i = d ⟨i, h⟩ := dif_pos h
theorem ex_fin {n} (d : Fin n → K) (i : Fin n) : ex d i = d i := dif_pos i.2
omit [Field K] in
theorem vec_eq {n} {f g : ℕ → K} (e : ∀ i < n, f i = g i) : vec n f = vec n g := List.map_congr_left fun i m => e i (List.mem_range.mp m)
namespace Fr
variable (F : Fr K Msg Cell) {C : PC K Qq Msg Cell S} (W : ℕ → K) (c : Co K)
noncomputable def tw (n : ℕ) : K := if n < 18 then F.tM W 1 (c.cut 1 (c.rho.take (n / 2))) (n % 2) else if n < 30 then F.tM W 2 (c.cut 2 (c.s.take ((n - 18) / 2))) (n % 2) else
  if n < 44 then F.tM W 4 (c.cut 4 (c.r.take ((n - 30) / 2))) (n % 2) else if n < 47 then F.tM W 3 (c.cut 2 c.s) (n - 44) else F.tM W 5 (c.cut 5 (c.sg.take (n - 47))) 0
noncomputable def w1 (p : Fin 54 → K) (i : Fin 54) : K := F.tw W c i + p i
def cw (b : Fin 54 → K) : Co K := { c with ab := ex b 44, bb := ex b 45 }
def b2 (D : ℕ → K) (p : Fin (2 * F.LR) → K) (n : Fin (2 * F.LR)) : K := F.rM D (c.cut 6 (c.u.take (n / 2))) (n % 2) + p n
variable (C) in
noncomputable def cU (D r : ℕ → K) (lo : ℕ → ℕ → K) (x : Fin C.n) (i : Fin (F.w + 1)) : K := (cmb C.B C.k (F.tU D r lo i)).eval (C.pt x)
/-- the free words of the honest run -/
noncomputable def tape (s : Sds C) (q : Qq) (ω : F.Om C) : F.Tp C := let d := F.mask W ω; let b := F.w1 W c ω.1.1.1.1.1.1.2; let c := cw c b; let M := F.hon C d; let n := M.m 7 (c.cut 6 c.u)
  (b, n 0, F.b2 c d.D ω.1.1.1.1.2, n 2, fun j => F.cU C d.D d.r d.lo (C.ps q j), fun x => if x.1 = F.H + F.xs then n 1 else M.Y c 0 x, fun x => M.g s x)
variable {F W c} (h : F.HO C)
theorem tb_U (d : Hd K) {i} (l : i ≤ F.w) : F.tb d i = F.tU d.D d.r d.lo i := funext fun _ => if_pos l
include h
theorem xs_lt : F.xs < F.m := Nat.mod_lt _ (by have := h.num.2.2.1; unfold L at this; omega)
theorem dat_pad (a) {i} (l : i < 61) : F.dat W a (F.NS - 1 - (F.L + i)) = padv a.1.2 i := by
  have := h.num.2.2.2.2; rw [dat, if_neg (by omega), if_neg (by omega), show F.NS - 1 - F.L - (F.NS - 1 - (F.L + i)) = i by omega, if_pos l]
theorem val (r : F.P.Holds (wds fun j => bitT F.τ (W j)) F.u) (ω : F.Om C) : F.Val (F.mask W ω) :=
  ⟨r, fun _ l => if_pos l, by simp only [pd, mask]; rw [dat_pad h _ (by omega), dat_pad h _ (by omega), dat_pad h _ (by omega)]; rfl, fun b l => by
    simp only [pd, mask]; rw [dat_pad h _ (by omega), dat_pad h _ (by omega), padv, padv, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, show 54 + b - 7 = 47 + b by omega]⟩
theorem word {ω : F.Om C} {k i n} {e : Co K} (x : k ≤ 5) (y : e.ix k i = n) (l : n < 54 ∧ n ≠ 46) (t : F.tM W k e i = F.tw W c n) : (F.hon C (F.mask W ω)).m k e i = ex (F.w1 W c ω.1.1.1.1.1.1.2) (e.ix k i) := by
  simp only [hon, x, if_true, y, mask]; rw [dat_pad h _ (by omega), padv, if_neg l.2, if_pos l.1, t, ex_lt _ l.1, ex_lt _ l.1]; rfl
theorem put_hon (ω : F.Om C) : put (F.hon C (F.mask W ω)) c = cw c (F.w1 W c ω.1.1.1.1.1.1.2) := by
  rw [put, word h (c := c) (n := 44) (by omega) rfl (by omega) rfl, word h (c := c) (n := 45) (by omega) rfl (by omega) rfl]; rfl
variable [CharP K 2] (r : F.P.Holds (wds fun j => bitT F.τ (W j)) F.u) (ln : F.Len c)
include r ln
theorem same (s q) (ω : F.Om C) : let τ := F.tape W c s q ω; let e := cw c τ.1; let M := F.hon C (F.mask W ω)
    F.T2 e → F.ser M s e q = F.ser (F.sim τ) s e q ∧ F.sv M e = F.sv (F.sim τ) e ∧ ∀ x < C.k, M.Y e 0 x = F.yS τ e (F.sv M e) x := by
  intro τ e M t
  obtain ⟨l0, la, lb, lr, ld, lo⟩ := ln
  have a1 := trfs (M := mm M e 2 1) (M' := mm (F.sim τ) e 2 1) c.rho [] fun j x => vec_eq fun i y => word h (n := i + 2 * j) (by omega) (by simp [Co.ix, Co.cut, x.le]) (by omega) (by
    rw [tw, if_pos (by omega), show (i + 2 * j) / 2 = j by omega, show (i + 2 * j) % 2 = i by omega]; rfl)
  have a2 := trfs (M := mm M e 2 2) (M' := mm (F.sim τ) e 2 2) c.s [] fun j x => vec_eq fun i y => word h (n := i + (18 + 2 * j)) (by omega) (by simp [Co.ix, Co.cut, x.le]) (by omega) (by
    rw [tw, if_neg (by omega), if_pos (by omega), show (i + (18 + 2 * j) - 18) / 2 = j by omega, show (i + (18 + 2 * j)) % 2 = i by omega]; rfl)
  have a3 : vec 2 (M.m 3 (e.cut 2 c.s)) = vec 2 ((F.sim τ).m 3 (e.cut 2 c.s)) := vec_eq fun i y => word h (n := i + 44) (by omega) rfl (by omega) (by
    rw [tw, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel]; rfl)
  have a4 := trfs (M := mm M e 2 4) (M' := mm (F.sim τ) e 2 4) c.r [] fun j x => vec_eq fun i y => word h (n := i + (30 + 2 * j)) (by omega) (by simp [Co.ix, Co.cut, x.le]) (by omega) (by
    rw [tw, if_neg (by omega), if_neg (by omega), if_pos (by omega), show (i + (30 + 2 * j) - 30) / 2 = j by omega, show (i + (30 + 2 * j)) % 2 = i by omega]; rfl)
  have a5 := trfs (M := mm M e 1 5) (M' := mm (F.sim τ) e 1 5) c.sg [] fun j x => vec_eq fun i y => word h (n := 47 + j) (by omega) (by simp [Co.ix, Co.cut, x.le]; omega) (by omega) (by
    rw [tw, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]; rfl)
  have a6 := trfs (M := mm M e 2 6) (M' := mm (F.sim τ) e 2 6) c.u [] fun j x => vec_eq fun i y => by
    show F.rM _ (e.cut 6 (c.u.take j)) i + F.rv _ _ (1 + (i + 2 * (c.u.take j).length)) = ex (F.b2 e _ _) (i + 2 * (c.u.take j).length)
    rw [List.length_take_of_le x.le, ex_lt _ (by omega), b2, rv, if_neg (by omega), Nat.add_sub_cancel_left, ex_lt _ (by omega)]
    simp only [show (i + 2 * j) / 2 = j by omega, show (i + 2 * j) % 2 = i by omega]; rfl
  have k : F.H + F.xs < C.k := by have := xs_lt h; rw [h.fit.2.1]; omega
  have a7 : ∀ i < 3, M.m 7 (e.cut 6 c.u) i = F.nS τ i := fun i l => by
    interval_cases i; exacts [rfl, ((ex_lt τ.2.2.2.2.2.1 k).trans (if_pos rfl)).symm, rfl]
  have v : F.sv M e = F.sv (F.sim τ) e := by
    show fv _ _ _ (fv _ _ _ (fv _ _ _ (fv _ _ _ (fv _ _ _ _ c.rho) c.s + _ + _ + _) c.r) c.sg) c.u = _
    rw [a1.2, a2.2, a4.2, a5.2, a6.2]; rfl
  have y0 : ∀ x < C.k, x ≠ F.H + F.xs → ex τ.2.2.2.2.2.1 x = M.Y e 0 x := fun x l n => (ex_lt _ l).trans (if_neg n)
  have y : ∀ x < C.k, M.Y e 0 x = F.yS τ e (F.sv M e) x := fun x l => by
    rw [yS]; split; swap; exact (y0 x l ‹_›).symm
    subst x
    have z := lastStep h (val h r ω) (c := e) ⟨l0, la, lb, lr, ld, lo⟩ ((put_hon h ω).trans rfl) 0
    have n : (F.out e (F.sv M e) (F.nS τ)).2.1 (F.H + F.xs) ≠ 0 := by simpa [out] using t.2
    rw [eq_div_iff n, sum_congr rfl fun i m => congrArg _ (y0 i (mem_range.1 (mem_erase.1 m).2) (mem_erase.1 m).1), eq_sub_iff_add_eq, mul_comm, add_sum_erase _ (fun i => (F.out e (F.sv M e) (F.nS τ)).2.1 i * M.Y e 0 i) (mem_range.2 k)]
    refine z.symm.trans ?_
    simp only [out, ← a7 0 (by omega), ← a7 1 (by omega), ← a7 2 (by omega)]; rfl
  have g : ∀ x < C.k + C.r, M.g s x = (F.sim τ).g s x := fun x l => (ex_lt (fun x => M.g s x) l).symm
  have c1 : ∀ j, ∀ i ≤ F.w, M.col s e (F.sv M e) (C.pt (C.ps q j)) j i = ex (τ.2.2.2.2.1 j) i := fun j i l => by
    rw [ex_lt _ (Nat.lt_succ_of_le l)]; simp only [M, hon, h.fit.1, show i < F.w + 2 by omega, if_true, tb_U _ l]; rfl
  have c2 : ∀ j, ∀ i < C.w, M.col s e (F.sv M e) (C.pt (C.ps q j)) j i = F.cS τ e (F.sv M e) (C.pt (C.ps q j)) j i := fun j i l => by
    rw [cS]; split; exact c1 j i ‹_›
    obtain rfl : i = F.w + 1 := by rw [h.fit.1] at l; omega
    rw [← cmb_eq _ y, show M.Y e 0 = M.Y e (F.sv M e) from rfl, rowG s _ _ j, h.fit.1, sum_range_succ, sum_congr rfl fun i m => congrArg _ (c1 j i (Nat.le_of_lt_succ (mem_range.1 m)))]
    simp [co, M]
  refine ⟨?_, v, y⟩
  have c3 : ∀ j, vec (C.w + 1) (M.col s e (F.sv M e) (C.pt (C.ps q j)) j) = vec (C.w + 1) ((F.sim τ).col s e (F.sv M e) (C.pt (C.ps q j)) j) := fun j => vec_eq fun i l => by
    simp only [sim]; split; exact c2 j i ‹_›
    obtain rfl : i = C.w := by omega
    rw [← sum_congr rfl fun i m => congrArg _ (c2 j i (mem_range.1 m)), eq_sub_iff_add_eq]; exact (rowV h ..).symm.trans (congrArg _ (cmb_eq _ g))
  show _ ++ tr _ _ c.rho ++ tr _ _ c.s ++ [vec 2 (M.m 3 (e.cut 2 c.s))] ++ _ ++ tr _ _ c.r ++ tr _ _ c.sg ++ tr _ _ c.u ++ [vec 3 (M.m 7 (e.cut 6 c.u))] ++ _ ++ [vec C.k (M.Y e 0)] ++ _ ++ _ = _
  rw [a1.1, a2.1, a3, a4.1, a5.1, a6.1, vec_eq a7, vec_eq y, vec_eq g, funext c3, v]; rfl
end Fr
end TowerProofs.SlotPrograms
