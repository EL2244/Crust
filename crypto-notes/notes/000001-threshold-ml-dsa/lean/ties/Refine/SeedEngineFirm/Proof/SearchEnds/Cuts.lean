import Refine.SeedEngineFirm.Proof.SearchEnds.Descent
import Refine.SeedEngineFirm.Proof.Dispute.Shared
import Refine.SeedEngineFirm.Proof.Dispute.Pairs
import Refine.SeedEngineFirm.Proof.Dispute.Scans
/-! # A cut goes on with a part -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute.Ends
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {v : View R} {len A n : ℕ} {log : ℕ → ℕ → Bytes} {W : Walk R}
variable {before : List R} {y : List Bytes}

namespace Cuts
theorem cut_at {a z k : ℕ} (hk : k ≤ min 81 (z - a)) : (cuts a z)[k]! = a + (z - a) * k / min 81 (z - a) := by
  rw [getElem!_pos _ _ (by simp [cuts]; omega)]
  simp [cuts]
theorem cut_count (a z : ℕ) : (cuts a z).length - 1 = min 81 (z - a) := by simp [cuts]
theorem cut_step {a z k m : ℕ} (h : a < z) (hk : k < (cuts a z).length - 1) (hm : z - a ≤ 81 ^ (m + 1)) :
    (cuts a z)[k]! < (cuts a z)[k + 1]! ∧ (cuts a z)[k + 1]! ≤ z ∧ (cuts a z)[k + 1]! - (cuts a z)[k]! ≤ 81 ^ m := by
  rw [cut_count] at hk
  have n0 : 0 < min 81 (z - a) := by omega
  refine ⟨?_, ?_, ?_⟩
  · have := List.pairwise_iff_getElem.1 (cuts_facts h).1 k (k + 1) (by simp [cuts]; omega) (by simp [cuts]; omega) (by omega)
    rwa [← getElem!_pos, ← getElem!_pos] at this
  · have := Nat.div_le_div_right (c := min 81 (z - a)) (Nat.mul_le_mul_left (z - a) (show k + 1 ≤ _ from hk))
    rw [Nat.mul_div_cancel _ n0] at this
    rw [cut_at (k := k + 1) hk]; omega
  · rw [cut_at (k := k + 1) hk, cut_at hk.le]
    by_cases c : z - a ≤ 81
    · have := Nat.one_le_pow m 81 (by omega)
      rw [min_eq_right c, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]; omega
    · have := Nat.div_le_div_right (c := 81) (show (z - a) * (k + 1) ≤ (z - a) * k + 81 * 81 ^ m by rw [mul_add, mul_one, pow_succ'] at *; omega)
      rw [Nat.add_mul_div_left _ _ (by omega)] at this
      rw [min_eq_left (by omega)]; omega
theorem more {a m : ℕ} (h : ¬ a ≤ 81) (hm : a ≤ 81 ^ (m + 1)) : ∃ k, m = k + 1 := ⟨m - 1, by rcases m with _ | m <;> simp at hm ⊢; omega⟩
theorem dot_eq : ∀ a b : List R, dot a b = ∑ k ∈ range a.length, a.getD k 0 * b.getD k 0
  | [], _ => by simp [dot]
  | _ :: _, [] => by simp [dot]
  | x :: a, z :: b => by
    have := dot_eq a b
    simp only [dot] at this
    simp only [dot, List.zipWith_cons_cons, List.sum_cons, this, List.length_cons, sum_range_succ', List.getD_cons_succ, List.getD_cons_zero, add_comm]
theorem dot_ones (m : ℕ) (b : List R) : dot (.replicate m 1) b = ∑ k ∈ range m, b.getD k 0 := by
  rw [dot_eq, List.length_replicate]
  exact sum_congr rfl fun k hk => by simp [mem_range.1 hk]
theorem fits_sum (h : Setting C I v len log A) {m : ℕ} {z : ℕ → List R} {x : List R} (hz : ∀ k < m, Fits C v (z k))
    (e : ∀ j ∈ members (preparers v.P), fn v.P x j = ∑ k ∈ range m, fn v.P (z k) j) : Fits C v x :=
  (fits_of h.alg h.staffed ((Batch.OnCurve.sum (range m) fun k hk => fits_on h.alg h.staffed (hz k (mem_range.1 hk)) 0).congr
    (fun j hj => (e j hj).symm) rfl)).1

theorem rows_step (h : Setting C I v len log A) (inv : Inv C v n W) (hw : W.wait = .sum before) (k3 : W.ask.kind = 3)
    (hy : y.length = (members W.asked).card) : Good C v n (onParts C v W before y) := by
  simp only [Inv, hw, if_pos k3] at inv
  obtain ⟨all, w, hb, ne, lt, le, m, hm, hn⟩ := inv
  simp only [onParts, k3, if_true, ne_eq, not_true, and_false, if_false]
  refine good_reading hy fun c hc _ => good_names fun b => ?_
  rw [all] at hy b
  have rc : ByRank v.P c := hc.trans hy
  cases e : firstOf _ fun k => ¬ (column c k).sum = 0 with
  | some k =>
    obtain ⟨k1, k2, -⟩ := firstOf_some.1 e
    obtain ⟨a1, a2, a3⟩ := cut_step lt k1 hm
    exact good_rows h w (byRank_column rc k) k2 a1 (a2.trans le) a3 hn
  | none =>
    refine (ne ?_).elim
    rw [list_sum, hb, sum_congr rfl fun j hj => ((not_not.1 (b j (mem_range.1 hj))).symm.trans (dot_ones ..)), sum_comm]
    refine sum_eq_zero fun k hk => ?_
    refine Eq.trans ?_ (not_not.1 (firstOf_none.1 e k (mem_range.1 hk)))
    rw [column_eq, range_sum', rc]
    rfl
theorem pack_ne (h : Setting C I v len log A) (hF : C.whole = .F) {a b : R} (ha : Small C a) (hb : Small C b) (ne : a ≠ b) :
    pack 23 (C.coords a) ≠ pack 23 (C.coords b) := fun e => by
  obtain ⟨l, hl⟩ := ha
  obtain ⟨m, hm⟩ := hb
  have lt {l x} (k : C.Coords l x) : ∀ c ∈ l, c < 2 ^ 23 := fun c hc => (k.2.1 c hc).trans (by rw [top_q h.laws hF]; decide)
  rw [h.alg.coords _ _ hl, h.alg.coords _ _ hm] at e
  have := Codes.unpack_pack (lt hl)
  rw [e, hl.1, ← hm.1, Codes.unpack_pack (lt hm)] at this
  exact ne (by rw [← hl.2.2, ← hm.2.2, Option.some.inj this])
theorem pair_step (h : Setting C I v len log A) (inv : Inv C v n W) (hw : W.wait = .sum before) (k7 : W.ask.kind = 7)
    (hy : y.length = (members W.asked).card) (h0 : W.asked ≠ 0) (hU : W.asked < 2 ^ v.P.terms.n.val) : Good C v n (onParts C v W before y) := by
  simp only [Inv, hw, k7, show ¬ 7 = 3 by omega, if_false, if_true] at inv
  obtain ⟨hF, asked, two, ne, lt, le, m, hm, hn⟩ := inv
  simp only [onParts, k7, show ¬ 7 = 3 by omega, if_true, ne_eq, not_false_eq_true, and_true, if_false]
  refine good_reading hy fun c hc read => good_names fun b => ?_
  rw [asked, two] at hy
  rw [asked, two] at b
  cases e : firstOf _ fun k => ¬ cell c 0 k = cell c 1 k with
  | none =>
    refine (ne ?_).elim
    rw [← not_not.1 (b 0 (by omega)), ← not_not.1 (b 1 (by omega)), dot_eq, dot_eq]
    refine sum_congr rfl fun k hk => congrArg _ (not_not.1 (firstOf_none.1 e k ((mem_range.1 hk).trans_le ?_)))
    rw [cut_count]
    split
    · rw [List.length_map, range'_length _ le]; omega
    · rw [List.length_replicate]
  | some k =>
    obtain ⟨k1, k2, -⟩ := firstOf_some.1 e
    obtain ⟨a1, a2, a3⟩ := cut_step lt k1 hm
    dsimp only [Option.elim]
    split
    · next raw =>
      have small (j) (hj : j < 2) : Small C (cell c j k) := by
        have := read j (hy ▸ hj)
        rw [if_pos raw] at this
        exact (takeAll_facts this).2 k (by simpa using k1) (by simp)
      have mem := mem_range' (bang_mem (l := range' (shared v.P W.ask.n[0]!) W.ask.n[1]! W.ask.n[2]!) (i := k) (by
        rw [range'_length _ le]; rw [cut_count] at k1; omega))
      obtain ⟨a, ha, mem⟩ := List.mem_flatMap.1 mem
      obtain ⟨s, mem⟩ := List.mem_ite_nil_right.1 mem
      obtain ⟨i, hi, ei⟩ := List.mem_map.1 mem
      obtain ⟨l1, l2⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 ha)
      have am : a.1 ∈ summed v.P := List.fst_mem_of_mem_zipIdx ha
      obtain ⟨-, p1, p2, -⟩ := h.facts.sums.2 _ am
      obtain ⟨u, eu, -⟩ := sum_carrier h.facts am
      simp only [← ei, getElem!_pos (summed v.P) a.2 l1, l2]
      exact good_key ⟨p1, List.mem_range.1 hi, .inr (.inr p2)⟩ eu (fun _ => ⟨two, by rw [(carrier_facts h.facts p1 eu).2.2.2.1, Nat.and_comm, s]⟩)
        h0 hU (by omega) (pack_ne h hF (small 0 (by omega)) (small 1 (by omega)) k2)
    · next raw =>
      obtain ⟨m, rfl⟩ := more raw hm
      exact good_put h0 hU (by omega) (inv_pair rfl rfl ⟨hF, asked, two, fun e => k2 ((column_at k).symm.trans (e.trans (column_at k))), a1, a2.trans le,
        m, a3, by omega⟩)
theorem sum_step (h : Setting C I v len log A) (inv : Inv C v n W) (hw : W.wait = .sum before) (k3 : W.ask.kind ≠ 3) (k7 : W.ask.kind ≠ 7)
    (hy : y.length = (members W.asked).card) : Good C v n (onParts C v W before y) := by
  simp only [Inv, hw, if_neg k3, if_neg k7] at inv
  obtain ⟨all, hb, no, lt, S, eS, le, m, d, hm, hn, leaf⟩ := inv
  simp only [onParts, k3, k7, if_false, ne_eq, not_false_eq_true, and_true, Option.mem_def.1 eS, Option.elim_some]
  refine good_reading hy fun c hc _ => good_names fun b => ?_
  rw [all] at hy b
  have rc : ByRank v.P c := hc.trans hy
  split
  · next raw =>
    simp only [if_pos raw] at b
    generalize el : range' S.terms W.ask.n[3]! W.ask.n[4]! = l at b ⊢
    have sub : ∀ t ∈ l, Leaf C v d t := fun t m => leaf t (mem_range' (el ▸ m))
    cases e : l.zipIdx.find? fun a => ¬ FitsAt C v a.1.1 (column c a.2) with
    | some a =>
      obtain ⟨a1, -, a3⟩ := sub _ (List.fst_mem_of_mem_zipIdx (List.mem_of_find?_eq_some e))
      exact good_descend (n := n) h a1 (byRank_column rc _) (by simpa using List.find?_some e) (by omega)
    | none =>
      refine (no (fits_sum h (m := l.length) (z := fun k => (column c k).map ((l.map (·.2)).getD k 0 * ·)) (fun k hk => ?_) fun j hj => ?_)).elim
      · have := (sub _ (List.getElem_mem hk)).2.1 _ (byRank_column rc k) (by
          simpa using List.find?_eq_none.1 e (l[k], k) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hk)))
        simpa [List.getD_eq_getElem?_getD, hk] using this
      · rw [fn, ← not_not.1 (b _ (rank_lt hj)), dot_eq, List.length_map]
        exact sum_congr rfl fun k _ => by rw [fn_map (byRank_column rc k) _ hj, fn_column]; rfl
  · next raw =>
    simp only [if_neg raw] at b
    obtain ⟨m, rfl⟩ := more raw hm
    cases e : firstOf _ fun k => ¬ Fits C v (column c k) with
    | some k =>
      obtain ⟨k1, k2, -⟩ := firstOf_some.1 e
      obtain ⟨a1, a2, a3⟩ := cut_step lt k1 hm
      rw [all]
      exact good_all h (by omega) (inv_cut rfl rfl ⟨rfl, byRank_column rc k, k2, a1, S, eS, a2.trans le, m, d, a3, by omega, leaf⟩)
    | none =>
      refine (no (fits_sum h (fun k hk => not_not.1 (firstOf_none.1 e k hk)) fun j hj => ?_)).elim
      rw [fn, ← not_not.1 (b _ (rank_lt hj)), dot_ones]
      exact sum_congr rfl fun k _ => (fn_column ..).symm
end Cuts

theorem good_parts (h : Setting C I v len log A) (inv : Inv C v n W) (hw : W.wait = .sum before) (hy : y.length = (members W.asked).card)
    (h0 : W.asked ≠ 0) (hU : W.asked < 2 ^ v.P.terms.n.val) : Good C v n (onParts C v W before y) := by
  by_cases k3 : W.ask.kind = 3
  · exact Cuts.rows_step h inv hw k3 hy
  by_cases k7 : W.ask.kind = 7
  exacts [Cuts.pair_step h inv hw k7 hy h0 hU, Cuts.sum_step h inv hw k3 k7 hy]

end Refine.SeedEngineFirm.Dispute.Ends
