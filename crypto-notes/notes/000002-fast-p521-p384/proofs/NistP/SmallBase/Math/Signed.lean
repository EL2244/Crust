import NistP.SmallBase.Math.Secant
import NistP.SmallBase.Math.Digits
import Mathlib.Data.List.GetD
/-! # Plans make the entries that their signs name -/
namespace NistP.SmallBase
open Finset
variable {K : Type} [Field K] [DecidableEq K] {a b : K}

namespace Signed
def coef (x : Signed) (v : ℕ) : ℤ := if x.1.testBit v then sg (x.2.testBit v) else 0
def Good (t : ℕ) (x : Signed) : Prop := (∀ v, x.2.testBit v → x.1.testBit v) ∧ ∃ v < t, x.1.testBit v
def val {G : Type} [AddCommGroup G] (T : ℕ → G) (t : ℕ) (x : Signed) : G := ∑ v ∈ range t, x.coef v • T v

theorem disjoint {x y : Signed} (h : x.1 &&& y.1 = 0) (v) : ¬ (x.1.testBit v ∧ y.1.testBit v) := by
  have := congrArg (·.testBit v) h; simpa [Nat.testBit_and] using this

theorem both_spec {G : Type} [AddCommGroup G] (T : ℕ → G) {t} {x y : Signed} (h : x.1 &&& y.1 = 0) (gx : x.Good t) (gy : y.Good t) :
    (Good t (x.1 ||| y.1, x.2 ||| y.2) ∧ val T t (x.1 ||| y.1, x.2 ||| y.2) = x.val T t + y.val T t) ∧
      Good t (x.1 ||| y.1, x.2 ||| (y.1 ^^^ y.2)) ∧ val T t (x.1 ||| y.1, x.2 ||| (y.1 ^^^ y.2)) = x.val T t - y.val T t := by
  obtain ⟨w, hw, e⟩ := gx.2
  simp only [val, ← sum_add_distrib, ← sum_sub_distrib, ← add_smul, ← sub_smul]
  refine ⟨⟨⟨fun v => ?_, w, hw, by simp [e]⟩, sum_congr rfl fun v _ => congrArg (· • _) ?_⟩, ⟨fun v => ?_, w, hw, by simp [e]⟩, sum_congr rfl fun v _ => congrArg (· • _) ?_⟩ <;>
    have := disjoint h v <;> have := gx.1 v <;> have := gy.1 v <;> simp only [coef, Nat.testBit_or, Nat.testBit_xor] <;>
    generalize x.1.testBit v = p at * <;> generalize x.2.testBit v = q at * <;> generalize y.1.testBit v = r at * <;> generalize y.2.testBit v = u at * <;>
    cases p <;> cases q <;> cases r <;> cases u <;> simp_all [sg]

theorem val_full {G : Type} [AddCommGroup G] (T : ℕ → G) {k} {x : Signed} (h : x.1 = 2 ^ (k + 1) - 1) (top : x.2.testBit k) : x.val T (k + 1) = tableF T (T k) k (x.2 - 2 ^ k) := by
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (Nat.ge_two_pow_of_testBit top)
  rw [val, sum_range_succ, tableF, add_comm]
  congr 1
  · simp [coef, h, top, sg]
  · refine sum_congr rfl fun v hv => ?_
    have := mem_range.1 hv
    rw [coef, h, he, Nat.add_sub_cancel_left, Nat.testBit_two_pow_add_gt this, if_pos (by simp; omega)]
end Signed

/-- Sums of different teeth are fine. -/
def Spaced {G : Type} [AddCommGroup G] (T : ℕ → G) (t : ℕ) : Prop := ∀ x y : Signed, x.Good t → x.1 &&& y.1 = 0 → Fine (x.val T t) (y.val T t)

/-- The points l are those of the pool. -/
def Pool (F : K) (T : ℕ → Pt a b) (t : ℕ) (pool : List Signed) (l : List (K × K)) : Prop := List.Forall₂ (fun x q => x.Good t ∧ Over F (x.val T t) q) pool l

variable {F : K} {T : ℕ → Pt a b} {t : ℕ} {pool : List Signed} {l : List (K × K)}

theorem Pool.nth (h : Pool F T t pool l) {i} (hi : i < pool.length) : (pool.getD i (0, 0)).Good t ∧ Over F ((pool.getD i (0, 0)).val T t) ((ringOps K).nth l i) := by
  rw [Ops.nth, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (h.length_eq ▸ hi)]; exact h.get hi _

theorem raise_raise (q : K × K) (D E : K) : (ringOps K).raise ((ringOps K).raise q (D ^ 2, D ^ 3)) (E ^ 2, E ^ 3) = (ringOps K).raise q ((D * E) ^ 2, (D * E) ^ 3) := by
  simp only [Ops.raise, ringOps, mul_pow, mul_assoc]

variable (h2 : (2 : K) ≠ 0) (S : Spaced T t)
include h2 S

theorem Pool.adds (hF : F ≠ 0) (h : Pool F T t pool l) {ps} (ap : Signed.apart pool ps) (more) :
    let r := (ringOps K).adds true ((ringOps K).picked l ps) more
    r.2.2 ≠ 0 ∧ r.2.1 = more.map ((ringOps K).raise · (r.2.2 ^ 2, r.2.2 ^ 3)) ∧ Pool (F * r.2.2) T t (Signed.both pool ps) r.1 := by
  simp only [Signed.apart, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at ap
  obtain ⟨e, len, H⟩ := adds_spec (a := a) (b := b) h2 true (ps := (ringOps K).picked l ps) (by simpa [Ops.picked] using ap.1) more
  have n : ((ringOps K).picked l ps).length = ps.length := by simp [Ops.picked]
  have m (i) (hi : i < ps.length) := ap.2 _ (List.getElem_mem hi)
  rw [n] at len H
  obtain ⟨k1, k2⟩ := H F (fun i => (pool.getD (ps.getD i (0, 0)).1 (0, 0)).val T t) (fun i => (pool.getD (ps.getD i (0, 0)).2 (0, 0)).val T t) hF
    ⟨by simp [n], fun i hi => by have hi : i < ps.length := by simpa [n] using hi
                                 simpa [Ops.picked, hi] using (h.nth (m i hi).1.1).2⟩
    ⟨by simp [n], fun i hi => by have hi : i < ps.length := by simpa [n] using hi
                                 simpa [Ops.picked, hi] using (h.nth (m i hi).1.2).2⟩
  have D := k1.2 fun i hi => by rw [List.getD_eq_getElem ps _ hi]; exact S _ _ (h.nth (m i hi).1.1).1 (m i hi).2
  refine ⟨D, e, List.forall₂_of_length_eq_of_get (by simp [len, Signed.both, two_mul]) fun i hi hi' => ?_⟩
  have o := (k2 D).2 i hi'
  have s (i) (hi : i < ps.length) := Signed.both_spec T (m i hi).2 (h.nth (m i hi).1.1).1 (h.nth (m i hi).1.2).1
  simp only [Signed.both, List.get_eq_getElem, List.getElem_append, List.length_map, List.getElem_map, List.length_append] at hi o ⊢
  split <;> rename_i c
  · rw [if_pos c, List.getD_eq_getElem ps _ c, ← (s i c).1.2] at o; exact ⟨(s i c).1.1, o⟩
  · have c' : i - ps.length < ps.length := by omega
    rw [if_neg c, List.getD_eq_getElem ps _ c', ← (s _ c').2.2] at o; exact ⟨(s _ c').2.1, o⟩

theorem Pool.levels : ∀ (L : List Level) {F pool l}, F ≠ 0 → Pool F T t pool l → Signed.sound pool L → ∀ more,
    ∃ D, D ≠ 0 ∧ (L.foldl (ringOps K).next (l, more)).2 = more.map ((ringOps K).raise · (D ^ 2, D ^ 3)) ∧ Pool (F * D) T t (L.foldl Signed.next pool) (L.foldl (ringOps K).next (l, more)).1
  | [], _, _, _, _, h, _, _ => ⟨1, one_ne_zero, by simp [Ops.raise, ringOps], by simpa using h⟩
  | x :: L, F, pool, l, hF, h, s, more => by
    simp only [Signed.sound, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at s
    obtain ⟨D0, e, p⟩ := h.adds h2 S hF s.1.1 (x.pass.map ((ringOps K).nth l) ++ more)
    simp only [List.foldl_cons, Ops.next, e, List.map_append]
    generalize (ringOps K).adds _ _ _ = r at D0 p
    rw [List.take_left' (by simp), List.drop_left' (by simp)]
    obtain ⟨E, E0, e', q⟩ := Pool.levels L (pool := Signed.next pool x) (mul_ne_zero hF D0) (List.rel_append p (show List.Forall₂ _ _ ((x.pass.map ((ringOps K).nth l)).map ((ringOps K).raise · (r.2.2 ^ 2, r.2.2 ^ 3))) by
      rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      exact fun i hi => (h.nth (s.1.2 i hi)).imp_right (·.raise))) s.2 (more.map ((ringOps K).raise · (r.2.2 ^ 2, r.2.2 ^ 3)))
    exact ⟨_, mul_ne_zero D0 E0, by rw [e', List.map_map]; exact List.map_congr_left fun q _ => raise_raise .., mul_assoc F .. ▸ q⟩
end NistP.SmallBase

namespace NistP.SmallBase
variable {K : Type} [Field K] [DecidableEq K] {a b F : K} {T : ℕ → Pt a b} {k : ℕ}

theorem Plan.ok.fine {P : Plan} {order} (h : P.ok order) : P.fine order := (Bool.and_eq_true_iff.1 h).1

/-- STATUS: a plan that passes its check makes, from the teeth at scale F, the entries that it names; what is carried along is rescaled by the same factor. -/
theorem made_spec (h2 : (2 : K) ≠ 0) (S : Spaced T (k + 1)) (hF : F ≠ 0) {P : Plan} {order} (len : order.length = k + 1) (ok : P.fine order) {teeth}
    (h : List.Forall₂ (fun v q => Over F (T v) q) order teeth) (more) :
    List.Forall₂ (fun es x => ∃ D, D ≠ 0 ∧ x.2 = more.map ((ringOps K).raise · (D ^ 2, D ^ 3)) ∧ List.Forall₂ (fun e q => Over (F * D) (tableF T (T k) k e) q) es x.1)
      (P.entries order) ((ringOps K).made P teeth more) := by
  simp only [Plan.fine, len, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.add_sub_cancel] at ok
  obtain ⟨⟨o1, o2⟩, o3⟩ := ok
  have p : Pool F T (k + 1) (Signed.teeth order) teeth := by
    rw [Pool, Signed.teeth, List.forall₂_map_left_iff]
    refine (List.forall₂_and_left (p := (· < k + 1)) _ _).2 ⟨o1, h⟩ |>.imp fun v q ⟨hv, o⟩ => ⟨⟨fun _ => id, v, hv, by simp⟩, ?_⟩
    rwa [Signed.val, Finset.sum_eq_single_of_mem v (Finset.mem_range.2 hv) fun w _ c => by simp [Signed.coef, c.symm], show Signed.coef (2 ^ v, 2 ^ v) v = 1 by simp [Signed.coef, sg], one_smul]
  obtain ⟨D, D0, e, q⟩ := p.levels h2 S P.levels hF o2 more
  simp only [Plan.entries, Ops.made, len, Nat.add_sub_cancel, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same, e]
  intro l hl
  obtain ⟨E0, e', r⟩ := q.adds h2 S (mul_ne_zero hF D0) (o3 l hl).1 (more.map ((ringOps K).raise · (D ^ 2, D ^ 3)))
  refine ⟨_, mul_ne_zero D0 E0, by rw [e', List.map_map]; exact List.map_congr_left fun q _ => raise_raise .., ?_⟩
  exact ((List.forall₂_and_left _ _).2 ⟨(o3 l hl).2, r⟩).imp fun x q ⟨c, o⟩ => by rw [← Signed.val_full T c.1 c.2, ← mul_assoc]; exact o.2

end NistP.SmallBase
