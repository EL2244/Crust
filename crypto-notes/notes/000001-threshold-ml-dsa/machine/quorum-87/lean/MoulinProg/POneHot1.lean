import Model.LC.Coin
import MoulinProg.PRegs1
/-! The packed batch: the forms of indicators and of round 11, as sums. -/
namespace Threshold.JPf.Pk
open MM Threshold.JCode
open MM.Index (pop oh wU mU wA mA nU nA live evalC Ref CF evalC_cst evalC_ref evalC_add evalC_smul evalC_sum final seg r10 u10 a10 oA oR mR)
open Lighter (row87p)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
attribute [local irreducible] pcut pbase pmon pcoin oh nU nA Index.r10 u10 a10 Index.cut Index.base
variable {F : Type} [Lean.Grind.Field F] (ev : Ref → F)

theorem pop_step : ∀ B, B < 256 → pop 8 (B / 2) % 2 ^^^ B % 2 = pop 8 B % 2 := by decide +kernel
theorem pop_eq : ∀ n, n < 9 → ∀ B, B < 256 → B < 2 ^ n → pop n B = pop 8 B := by decide +kernel
def sg8 (B j : Nat) : F := if pop 8 B % 2 = pop 8 j % 2 then 1 else -1
theorem oh_eq {n j : Nat} (m : Nat → CF) (hn : n ≤ 8) (hj : j < 2 ^ n) :
    evalC ev (oh n m j) = lsum (List.range (2 ^ n)) fun B => if B &&& j = j then sg8 B j * evalC ev (m B) else 0 := by
  have h8 : 2 ^ n ≤ 256 := Nat.pow_le_pow_right (by decide) hn
  unfold oh
  rw [evalC_sum, lsum_filter]
  refine lsum_congr fun B hB => ?_
  have hB := List.mem_range.1 hB
  by_cases c : B &&& j = j
  · rw [if_pos (decide_eq_true c), if_pos c, evalC_smul, pop_eq n (by omega) B (by omega) hB, pop_eq n (by omega) j (by omega) hj, sg8]
    by_cases d : pop 8 B % 2 = pop 8 j % 2
    · rw [if_pos d, if_pos (by omega), Lean.Grind.Ring.intCast_one]
    · rw [if_neg d, if_neg (by omega), Lean.Grind.Ring.intCast_neg, Lean.Grind.Ring.intCast_one]
  · rw [if_neg (by simpa using c), if_neg c]
theorem mon_val {x : Nat} {φ : CF} (h : monOk x φ = true) (g : Nat → F) (g1 : g 1642 = 1) (g0 : g 1643 = 0)
    (gr : ∀ r : Ref, r.before 11 = true → g (regOf r) = ev r) : g x = evalC ev φ := by
  obtain ⟨l, c⟩ := φ
  match l, h with
  | [], h =>
    simp only [monOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [g1]; exact ((evalC_cst ev 1).trans Lean.Grind.Ring.intCast_one).symm
    · rw [g0]; exact ((evalC_cst ev 0).trans Lean.Grind.Ring.intCast_zero).symm
  | [t], h =>
    simp only [monOk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨a, rfl⟩, rfl⟩, b⟩ := h
    rw [gr _ b]
    simp only [evalC, lsum_cons, lsum_nil, a, Lean.Grind.Ring.intCast_one, Lean.Grind.Ring.intCast_zero]; grind
theorem mons_at {o n B : Nat} {m : Nat → CF} (h : monsOk o n m = true) (hB : B < n) : o + n ≤ 1248 ∧ monOk (pmon.getD (o + B) 0) (m B) = true := by
  simp only [monsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have l := pmon_len.1
  refine ⟨h.1, h.2 (pmon.getD (o + B) 0, B) ?_⟩
  rw [List.mem_zipIdx_iff_getElem?, List.getElem?_take, if_pos hB, List.getElem?_drop, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega)]
  rfl

theorem tabs : (∀ s, s < 2 → ∀ b, b < 256 → pcut.getD (256 * s + b) 0 = Index.cut row87p.F 42 (Index.flip s 256 b) ∧
      pbase.getD (256 * s + b) 0 = Index.base row87p.F 42 (Index.flip s 256 b) ∧
      pbase.getD (528 + 256 * s + b) 0 = if Index.flip s 256 b < 152 then 1 else 0) ∧
    ∀ b, b < 16 → pcut.getD (512 + b) 0 = Index.cut row87p.A 46 b ∧ pbase.getD (512 + b) 0 = Index.base row87p.A 46 b := by
  have g : ∀ (n : Nat) (f : Nat → Nat) (l : List Nat) (b : Nat), (b < n → ((List.range n).map f ++ l).getD b 0 = f b) ∧
      ((List.range n).map f ++ l).getD (n + b) 0 = l.getD b 0 := fun n f l b => by
    simp only [List.getD_eq_getElem?_getD]
    refine ⟨fun h => ?_, ?_⟩
    · rw [List.getElem?_append_left (by simpa using h), List.getElem?_map, List.getElem?_range h]; rfl
    · rw [List.getElem?_append_right (by simp), List.length_map, List.length_range, Nat.add_sub_cancel_left]
  rw [pcut_eq, pbase_eq, ← List.append_nil (List.map (Index.cut row87p.A 46) _), ← List.append_nil (List.map (fun β => if Index.flip 1 256 β < 152 then 1 else 0) _)]
  simp only [List.append_assoc]
  refine ⟨fun s hs b hb => ?_, fun b hb => ?_⟩
  · obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
    · rw [show 256 * 0 + b = b by omega, show 528 + 256 * 0 + b = 256 + (256 + (16 + b)) by omega, (g ..).1 hb, (g ..).1 hb, (g ..).2, (g ..).2, (g ..).2, (g ..).1 hb]
      exact ⟨rfl, rfl, rfl⟩
    · rw [show 256 * 1 + b = 256 + b by omega, show 528 + 256 * 1 + b = 256 + (256 + (16 + (256 + b))) by omega, (g ..).2, (g ..).2, (g ..).2,
        (g ..).2, (g ..).2, (g ..).2, (g ..).1 hb, (g ..).1 hb, (g ..).1 hb]
      exact ⟨rfl, rfl, rfl⟩
  · rw [show 512 + b = 256 + (256 + b) by omega, (g ..).2, (g ..).2, (g ..).2, (g ..).2, (g ..).1 hb, (g ..).1 hb]
    exact ⟨rfl, rfl⟩
theorem wU_eq' {s k : Nat} (hs : s < 2) (v : Nat) : evalC ev (wU s k v) =
    lsum ((List.range 256).filter fun b => pcut.getD (256 * s + b) 0 / 2 ^ (6 * k) % 2 ^ 6 = v) fun b => evalC ev (oh 8 mU b) := by
  rw [wU, evalC_sum]
  exact congrArg (lsum · _) (List.filter_congr fun b hb => by rw [(tabs.1 s hs b (List.mem_range.1 hb)).1, Nat.pow_mul])
theorem wA_eq' (s k v : Nat) : evalC ev (wA s k v) =
    lsum ((List.range 16).filter fun b => pcut.getD (512 + b) 0 / 2 ^ (3 * k) % 2 ^ 3 = v) fun b => evalC ev (oh 4 (mA s) b) := by
  rw [wA, evalC_sum]
  exact congrArg (lsum · _) (List.filter_congr fun b hb => by rw [(tabs.2 b (List.mem_range.1 hb)).1, Nat.pow_mul])
theorem nU_eq' {s : Nat} (hs : s < 2) : evalC ev (nU s) =
    lsum (List.range 256) fun b => ((pbase.getD (256 * s + b) 0 : Nat) : F) * evalC ev (oh 8 mU b) := by
  unfold nU
  rw [evalC_sum]
  exact lsum_congr fun b hb => by rw [evalC_smul, (tabs.1 s hs b (List.mem_range.1 hb)).2.1, Lean.Grind.Ring.intCast_natCast]
theorem nA_eq' (s : Nat) : evalC ev (nA s) =
    lsum (List.range 16) fun b => ((pbase.getD (512 + b) 0 : Nat) : F) * evalC ev (oh 4 (mA s) b) := by
  unfold nA
  rw [evalC_sum]
  exact lsum_congr fun b hb => by rw [evalC_smul, (tabs.2 b (List.mem_range.1 hb)).2, Lean.Grind.Ring.intCast_natCast]
theorem live_eq' {s : Nat} (hs : s < 2) : evalC ev (live s) =
    lsum (List.range 256) fun b => ((pbase.getD (528 + 256 * s + b) 0 : Nat) : F) * evalC ev (oh 8 mU b) := by
  rw [live, evalC_sum, lsum_filter]
  refine lsum_congr fun b hb => ?_
  rw [(tabs.1 s hs b (List.mem_range.1 hb)).2.2]
  by_cases c : Index.flip s 256 b < 152
  · rw [if_pos (decide_eq_true c), if_pos c, Lean.Grind.Semiring.natCast_one, Lean.Grind.Semiring.one_mul]
  · rw [if_neg (by simpa using c), if_neg c, Lean.Grind.Semiring.natCast_zero, Lean.Grind.Semiring.zero_mul]

theorem cast_two (k : Nat) : (((2 : Int) ^ k : Int) : F) = 2 ^ k := by rw [Lean.Grind.Ring.intCast_pow, Lean.Grind.Ring.intCast_ofNat]
theorem range_mul (U c : Nat) (f : Nat → F) :
    lsum (List.range (c * U)) f = lsum (List.range U) fun u => lsum (List.range c) fun r => f (c * u + r) := by
  induction U with
  | zero => rfl
  | succ U ih => rw [Nat.mul_succ, List.range_add, lsum_append, lsum_map, ih, lsum_range_succ]
/-- The form number i of side s in the table. -/
def endAt (s i : Nat) : CF := (ends s).getD i (CF.cst 0)
/-- The values of round 11 from the seven forms. -/
theorem final_bit (s : Nat) : (final s 0).2 = endAt s 0 := by rw [final, if_pos rfl]; rfl
theorem final_keep (s : Nat) : (final s 1).1 = [(CF.smul (2 ^ 27) (endAt s 1), endAt s 2), (CF.smul (-2 ^ 23) (endAt s 4), endAt s 5)] ∧
    evalC ev (final s 1).2 = 2 ^ 27 * (evalC ev (nU s) + evalC ev (endAt s 3) - 1) - 2 ^ 23 * (evalC ev (nA s) + evalC ev (endAt s 6) - 15) +
      lsum (List.range 3) (fun t => lsum (List.range 23) fun k => 2 ^ k * ev ⟨4, 100 + 153 * s + 23 * t + k⟩) +
      lsum (List.range 34) fun k => 2 ^ k * ev ⟨4, 169 + 153 * s + k⟩ := by
  refine ⟨by rw [final, if_neg (by decide), if_pos rfl]; rfl, ?_⟩
  have a : evalC ev (CF.sum (List.range 69) fun t => CF.smul (2 ^ (t % 23)) (Index.bit (oA s + 50 + t))) =
      lsum (List.range 3) fun t => lsum (List.range 23) fun k => 2 ^ k * ev ⟨4, 100 + 153 * s + 23 * t + k⟩ := by
    rw [evalC_sum, show 69 = 23 * 3 from rfl, range_mul]
    exact lsum_congr fun t _ => lsum_congr fun k hk => by
      have := List.mem_range.1 hk
      rw [evalC_smul, cast_two, Index.bit, evalC_ref, show (23 * t + k) % 23 = k by omega,
        show oA s + 50 + (23 * t + k) = 100 + 153 * s + 23 * t + k by unfold oA; omega]
  have b : evalC ev (CF.sum (List.range 34) fun t => CF.smul (2 ^ t) (Index.bit (oR s + t))) =
      lsum (List.range 34) fun k => 2 ^ k * ev ⟨4, 169 + 153 * s + k⟩ := by
    rw [evalC_sum]
    exact lsum_congr fun k _ => by
      rw [evalC_smul, cast_two, Index.bit, evalC_ref, show oR s + k = 169 + 153 * s + k by unfold oR oA; omega]
  rw [final, if_neg (by decide), if_pos rfl, show endAt s 3 = (seg (u10 s).2 0).1 from rfl, show endAt s 6 = (seg (a10 s).2 0).1 from rfl]
  dsimp only
  rw [evalC_add, evalC_add, evalC_add, a, b, evalC_smul, evalC_smul, evalC_add, evalC_add, evalC_add, evalC_add, evalC_cst, evalC_cst,
    Lean.Grind.Ring.intCast_neg, Lean.Grind.Ring.intCast_neg, Lean.Grind.Ring.intCast_neg, cast_two, cast_two, Lean.Grind.Ring.intCast_one, Lean.Grind.Ring.intCast_ofNat]
  generalize (2 : F) ^ 27 = x, (2 : F) ^ 23 = y
  grind
theorem final_cell (s k : Nat) : final s (k + 2) = ([(live s, oh 7 (mR s) k), (CF.cst 0, CF.cst 0)], CF.cst 0) := by
  rw [final, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]
theorem smul_neg (φ : CF) : evalC ev (CF.smul (-2 ^ 23) φ) = 0 - 2 ^ 23 * evalC ev φ := by
  rw [evalC_smul, Lean.Grind.Ring.intCast_neg, cast_two]; grind
end Threshold.JPf.Pk
