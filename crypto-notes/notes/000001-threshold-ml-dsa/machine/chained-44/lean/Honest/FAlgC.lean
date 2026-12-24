import Honest.FOpen
import Honest.BRead
/-! The conversion. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical
open MM.Share (groups)
open Sig.Assemble (toq matVec)
open E2E.PB.Alg Lean.Grind
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
attribute [local irreducible] Sig.sumTo tab
noncomputable section

theorem cenP_cast {z : Int} (h : z.natAbs ≤ 8145765324) : cenP (z : FP) = z := by
  have e := valP_cast z
  unfold cenP Sig.cmod
  show (if (((z : FP).val : Nat) : Int) % 16291530649 ≤ 16291530649 / 2 then (((z : FP).val : Nat) : Int) % 16291530649
    else (((z : FP).val : Nat) : Int) % 16291530649 - 16291530649) = z
  rw [e]
  split <;> omega
theorem getD_two {α : Type} (z : α) (u : Nat → α) (l : List α) (n : Nat) :
    (tab 2 u ++ l).getD n z = if n < 2 then u n else l.getD (n - 2) z := by
  have e : tab 2 u = [u 0, u 1] := by unfold tab; rfl
  rw [e]
  match n with
  | 0 => rfl
  | 1 => rfl
  | n + 2 => rw [if_neg (by omega)]; rfl
theorem rowV_congr {F : Type} [Lean.Grind.Field F] (V : List (List Int)) {x y : Nat → F} (h : ∀ n, n < 2048 → x n = y n) (l : Nat) :
    rowV V x l = rowV V y l := by
  unfold rowV
  exact MM.lsum_congr fun n hn => by rw [h n (List.mem_range.1 hn)]
/-- The conversion without a wrap: the Sum d of round 24 holds x − W and b̂ − W modulo P, and W − ŝ_q modulo q. -/
theorem tie_ok (E : Env) {a b : Sec} {x W : Nat → Int} {d : Vec} {V : List (List Int)} (hs : Short x) (ht : rowL.KeyTest x)
    (hx : ∀ n, n < 2048 → a.p n = (x n : FP)) (h0 : a.p 5504 = testSum x 0) (h1 : a.p 5505 = testSum x 1)
    (dp : ∀ n, n < 2097 → d.p.getD n 0 = a.p (if n < 2048 then n else 5518 + (n - 2048)) - (W n : FP))
    (dq : ∀ n, n < 2097 → d.q.getD n 0 = (W n : Fq) - a.q n)
    (w1 : ∀ n, n < 2048 → (x n - W n).natAbs ≤ 8145765324)
    (w2 : ∀ l, l < 49 → (Sig.sumTo 2048 (fun n => (V.getD l []).getD n 0 * x n) + W (2048 + l)).natAbs ≤ 8145765324) :
    KeyTie (form E a b (.tee V)) d V ∧ (∀ n, n < 2048 → conved a d n = (x n : Fq)) ∧
      ∀ ρ d', moveT (E.xa ρ) (form E a b (.tz ρ d')).q (dOf d) = tOf (E.xa ρ) x := by
  have c1 : ∀ n, n < 2048 → cenP (d.p.getD n 0) = x n - W n := fun n hn => by
    rw [dp n (by omega), if_pos hn, hx n hn, ← Lean.Grind.Ring.intCast_sub]; exact cenP_cast (w1 n hn)
  have cv : ∀ n, n < 2048 → a.q n + dOf d n = (x n : Fq) := fun n hn => by
    unfold dOf; rw [c1 n hn, dq n (by omega), Lean.Grind.Ring.intCast_sub]; grind
  have s := (sums_iff' hs).2 ht
  refine ⟨⟨?_, ?_, fun l hl => ?_⟩, cv, fun ρ d' => ?_⟩
  · simp only [form]; rw [getD_two, if_pos (by omega)]; exact h0.trans s.1
  · simp only [form]; rw [getD_two, if_pos (by omega)]; exact h1.trans s.2
  · simp only [form]
    have r1 := rowV_cast V l x a.p hx (W (2048 + l))
    have r2 := rowV_cast (F := Fq) V l x (fun n => (x n : Fq)) (fun _ _ => rfl) (W (2048 + l))
    have e1 : rowV V a.p l + a.p (5518 + l) - d.p.getD (2048 + l) 0 =
        ((Sig.sumTo 2048 (fun n => (V.getD l []).getD n 0 * x n) + W (2048 + l) : Int) : FP) := by
      rw [dp _ (by omega), if_neg (by omega), Nat.add_sub_cancel_left, ← r1]; grind
    have e2 : rowV V (fun n => ((cenP (d.p.getD n 0) : Int) : Fq)) l =
        rowV V (fun n => (x n : Fq)) l + rowV V (fun n => (W n : Fq)) l * (-1) := by
      rw [← rowV_lc]; exact rowV_congr V (fun n hn => by rw [c1 n hn, Lean.Grind.Ring.intCast_sub]; grind) l
    have e3 : rowV V (d.q.getD · 0) l = rowV V (fun n => (W n : Fq)) l + rowV V a.q l * (-1) := by
      rw [← rowV_lc]; exact rowV_congr V (fun n hn => by show d.q.getD n 0 = _; rw [dq n (by omega)]; grind) l
    rw [getD_two, if_neg (by omega), Nat.add_sub_cancel_left, tab_getD, if_pos hl, tab_getD, if_pos hl, e1, cenP_cast (w2 l hl), ← r2, e2, e3,
      dq _ (by omega)]
    grind
  · unfold moveT tOf
    refine tab_congr fun n hn => ?_
    have e : (form E a b (.tz ρ d')).q.getD n 0 = (abar (E.xa ρ) (polyQ a.q 0) (n / 256)).coeff (n % 256) := by
      simp only [form]; rw [tab_getD, if_pos hn]
    rw [e, abar_congr _ (x := polysQ x) (y := polyQ (fun n => a.q n + dOf d n * 1) 0) (r := n / 256)
      (fun i hi => (polyQ_eq fun j hj => by
        show a.q _ + dOf d _ * 1 = _
        rw [Nat.zero_add, ← cv _ (by omega)]; grind).symm) (by omega), polyQ_lc, abar_lc, cf_lc]
    grind
theorem stored_key {a : Sec} {x : Nat → Int} {d : Vec} (hx : ∀ n, n < 2048 → a.p n = (x n : FP))
    (hg : ∀ m, m < 128 → a.p (2048 + m) = (((rowL.Gam x).coeff m : Int) : FP)) (hc : ∀ n, n < 2048 → conved a d n = (x n : Fq)) :
    (E2E.stored .keygen a d).sec = keySec x := by
  refine sec_ext (fun n => ?_) fun n => ?_
  · show (tab 2176 a.p).getD n 0 = _
    simp only [keySec]
    rw [tab_getD]
    by_cases c : n < 2048
    · rw [if_pos (by omega), if_pos c, hx n c]
    · by_cases c' : n < 2176
      · rw [if_pos c', if_neg c, if_pos c', ← hg _ (by omega), show 2048 + (n - 2048) = n by omega]
      · rw [if_neg c', if_neg c, if_neg c']
  · show (tab 1024 (conved a d)).getD n 0 = _
    simp only [keySec]
    rw [tab_getD]
    by_cases c : n < 1024
    · rw [if_pos c, if_pos c, hc n (by omega)]
    · rw [if_neg c, if_neg c]
end
end Threshold.Moulin.Hon
