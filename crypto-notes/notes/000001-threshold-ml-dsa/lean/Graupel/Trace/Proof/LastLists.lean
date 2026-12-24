import Graupel.Trace.Statement.Last
/-! # The lists have pairs that follow them, and these pairs give the last stage -/
noncomputable section
namespace Graupel.Trace.Last
open Graupel.Proof.Rows hiding Name Near
open Graupel.Proof.Noise hiding Const
open Graupel.Proof.Noise.Name
open Function

/-! ## Pairs that follow a list -/
def early : ℕ → List Line → Bool
  | _, [] => true
  | n, c :: l => c.reads.all (· < n) && early (n + 1) l
theorem Line.value_congr {sw ins} {v w : ℕ → RingSk × RingSk} (c : Line) (h : ∀ i ∈ c.reads, v i = w i) :
    c.value sw ins v = c.value sw ins w := by
  cases c <;> simp_all [Line.value, Line.reads]
theorem exists_obeys (sw ins) : ∀ (l : List Line) n (u : ℕ → RingSk × RingSk), early n l →
    ∃ v, (∀ i < n, v i = u i) ∧ Obeys sw ins v n l
  | [], _, u, _ => ⟨u, fun _ _ => rfl, trivial⟩
  | c :: l, n, u, h => by
    simp only [early, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨v, a, b⟩ := exists_obeys sw ins l (n + 1) (update u n (c.value sw ins u)) h.2
    have below : ∀ i < n, v i = u i := fun i hi => (a i (by omega)).trans (update_of_ne hi.ne ..)
    exact ⟨v, below, ((a n (by omega)).trans (update_self ..)).trans (c.value_congr fun i hi => (below i (h.1 i hi)).symm), b⟩
theorem solved : Solved := fun l hl => ⟨(by decide +kernel : ∀ l ∈ lists, ∀ i : Fin l.length, ∀ j ∈ l[i].reads, j < i) l hl,
  fun sw ins => (exists_obeys sw ins l 0 0 ((by decide : ∀ l ∈ lists, early 0 l = true) l hl)).imp fun _ h => h.2⟩

/-! ## The lists -/
theorem five_even : five ![-1, -2, 1, -3] = 1 - RingSk.zeta5 ^ 2 - 2 * RingSk.zeta5 ^ 3 + 2 * RingSk.zeta5 ^ 4 := by
  simp only [five_eq, Matrix.cons_val]; push_cast; linear_combination -phi5
theorem five_odd : five ![1, -3, -1, -2] = 1 - (RingSk.zeta5 ^ 4) ^ 2 - 2 * (RingSk.zeta5 ^ 4) ^ 3 + 2 * (RingSk.zeta5 ^ 4) ^ 4 := by
  simp only [five_eq, Matrix.cons_val]; push_cast
  linear_combination -phi5 + (RingSk.zeta5 ^ 3 + 2 * RingSk.zeta5 ^ 2 * (RingSk.zeta5 ^ 5 + 1) - 2 * RingSk.zeta5 * (RingSk.zeta5 ^ 10 + RingSk.zeta5 ^ 5 + 1)) *
    zeta5_prim.pow_eq_one
variable {sw : Switch} {v : ℕ → RingSk × RingSk}
theorem split_lines {ct} (h : Obeys sw (fun _ => ct) v 0 splitLines) (j) :
    split sw ct j = fold (strand j).2 (v (strand j).1) := by
  simp only [Obeys, splitLines, Line.value, Nat.reduceAdd, and_true, pow_one] at h
  fin_cases j <;>
  simp only [split, strand, fold, sweep, plus, layer, back, five_even, five_odd, h, List.foldl, List.map, List.sum_cons,
    List.sum_nil, add_zero, ← add_assoc, List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reducePow, Nat.zero_div, Nat.zero_mod,
    if_true, if_false, one_ne_zero, mul_zero, zero_mul, zero_add, pow_one]
theorem head_tail {ins} {f : Fin 7 → RingSk × RingSk} (e : v 1 = f 0 ∧ v 3 = f 1 ∧ v 5 = f 2 ∧ v 7 = f 3 ∧ v 9 = f 4 ∧ v 11 = f 5 ∧ v 13 = f 6)
    (h : Obeys sw ins v 14 (headLines.drop 14)) : heads sw f = fold (-1) (v 70) := by
  simp only [Obeys, headLines, List.drop_succ_cons, List.drop_zero, Line.value, Nat.reduceAdd, and_true] at h
  simp only [heads, merge, fold, sweep, plus, five_neg_one, h, e, List.foldl, List.map, List.sum_cons, List.sum_nil, add_zero,
    ← add_assoc, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, smul_zero, sub_zero, zero_add, lt_self_iff_false,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
theorem head_pair {hs : Fin 7 → RingSk × RingSk} {n l} (k : Fin 7) (h : Obeys sw (fun i => if h : i < 7 then hs ⟨i, h⟩ else 0) v n
    (.input k :: .dual n (.head k) 128 :: l)) : v (n + 1) = scaled (headWeights k) 128 (hs k) :=
  h.2.1.trans (congrArg (scaled (headWeights k) 128) (h.1.trans (dif_pos k.2)))
theorem head_lines {hs : Fin 7 → RingSk × RingSk} (h : Obeys sw (fun i => if h : i < 7 then hs ⟨i, h⟩ else 0) v 0 headLines) :
    heads sw (fun k => scaled (headWeights k) 128 (hs k)) = fold (-1) (v 70) :=
  have h1 := h.2.2; have h2 := h1.2.2; have h3 := h2.2.2; have h4 := h3.2.2; have h5 := h4.2.2; have h6 := h5.2.2
  head_tail ⟨head_pair 0 h, head_pair 1 h1, head_pair 2 h2, head_pair 3 h3, head_pair 4 h4, head_pair 5 h5, head_pair 6 h6⟩ h6.2.2
theorem hot_lines {ct} (h : Obeys sw (fun _ => ct) v 0 hotLines) :
    ∑ k : Fin 7, RingSk.ofOk RingOk.X ^ (32 * k.val) • scaled (hotWeights k) 80 ct = v 19 := by
  simp only [Obeys, hotLines, Line.value, Read.weights, Nat.reduceAdd, and_true] at h
  simp only [Fin.sum_univ_seven, h, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceMul, Nat.zero_mod, mul_zero, pow_zero,
    one_smul]
theorem listed : Listed := ⟨fun _ _ _ => split_lines, fun _ _ _ => head_lines, fun _ _ => ⟨fun _ => hot_lines,
  fun _ h => (h.2.1.trans (congrArg (scaled 1 80) h.1)).symm, fun _ h => (h.2.1.trans (congrArg (scaled rowZero 80) h.1)).symm⟩⟩
end Graupel.Trace.Last
