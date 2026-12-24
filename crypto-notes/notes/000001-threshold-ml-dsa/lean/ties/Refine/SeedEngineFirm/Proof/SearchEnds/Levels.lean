import Refine.SeedEngineFirm.Proof.SearchEnds.Start
/-! # Step 2 -/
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
variable {U : ℕ} {y : List Bytes} {c : List (List R)}

theorem fresh_weighs (h : Setting C I v len log A) (fr : Fresh C v W) (l : v.t.levels.val ≠ []) : Weighs C v W := by
  refine ⟨fun j hj => (fresh_cell (s := 0) fr hj (by have := h.staffed.2.2.1; omega)).1, 1, fun d g γ hd k => ?_⟩
  rw [sum_comm, one_mul]
  refine sum_congr rfl fun s hs => ?_
  rw [if_neg l] at hd
  rw [← interp h.alg h.staffed (Subset.refl _) (k s (mem_range.1 hs)).1 hd]
  exact sum_congr rfl fun j hj => by rw [(fresh_cell fr hj (mem_range.1 hs)).2]
theorem Setting.among_zero (h : Setting C I v len log A) {s g γ} (k : On C v.P s v.P.terms.f.val g γ) (z : ∀ j ∈ members A, g j = 0) : γ = 0 := by
  rw [← interp h.alg h.staffed (sub_of_and h.among.1) k h.among.2]
  exact sum_eq_zero fun j hj => by rw [z j hj, mul_zero]
theorem Setting.whole (h : Setting C I v len log A) : IsWhole C.whole ∧ C.shift C.whole = 1 := ⟨h.alg.shape.2.2.2.2.2.2.2.1, h.laws.unshifted.2⟩
/-- Terms at a place of whole values that is not packed. -/
theorem off_whole (h : Setting C I v len log A) {p i t} (r : (step v.P p).ring = C.whole) (pk : (step v.P p).packed = none)
    (ne : ∑ j ∈ members (step v.P p).senders.val, t j ≠ (C.values (Check.shownAt v.P v.x p)).getD i 0) : Off C v p i t := by
  simp only [Off, r, pk, h.whole.1, h.whole.2, one_mul, lane_whole h.whole.1]
  exact ⟨nofun, ne⟩
theorem nodeAt_ge (l m : ℕ) : v.t.lasts.val.length + v.P.terms.slots.val < nodeAt v l m := by unfold nodeAt; omega
/-- If the masks fit and the terms at the nodes give the replies, then γ stays the sum of the values of Z. -/
theorem chain_sum (h : Setting C I v len log A) (fr : Fresh C v W) (rc : ByRank v.P c)
    (fz : ∀ s < v.P.terms.slots.val, Fits C v (column c (v.t.lasts.val.length + s)))
    (idle : ∀ s < v.P.terms.slots.val, Idle v s → ∀ j ∈ members A, cell c (rank v.P j) (v.t.lasts.val.length + s) = 0)
    (z : (column c (v.t.lasts.val.length + v.P.terms.slots.val)).sum = 0)
    (nodes : ∀ l < v.t.levels.val.length, ∀ m < 2 * Slots.blocks v.t l - 2, Fits C v (column c (nodeAt v l m)) ∧
      (column c (nodeAt v l m + 1)).sum = valueAt C v (column c (nodeAt v l m)) 0 + (replyTo C v (nats v.t.levels.val)[l]!).getD m 0) :
    ∀ l ≤ v.t.levels.val.length, let u (j : ℕ) := chain C v (W.factors.getD (rank v.P j) []) (c.getD (rank v.P j) []) l
      ∃ ζ : ℕ → R, (∀ s < v.P.terms.slots.val, On C v.P s v.P.terms.f.val (fun j => (u j).2 s) (ζ s) ∧ (s ≠ 0 → Idle v s → ζ s = 0)) ∧
        ∑ j ∈ members (preparers v.P), (u j).1 = ∑ s ∈ range v.P.terms.slots.val, ζ s
  | 0, _ => by
    have on (s) (hs : s < v.P.terms.slots.val) := (fits_on h.alg h.staffed (fz s hs) s).congr (fun j _ => fn_column c _ j) rfl
    refine ⟨_, fun s hs => ⟨on s hs, fun _ id => h.among_zero (on s hs) (idle s hs id)⟩, ?_⟩
    simp only [chain, sum_add_distrib]
    rw [column_sum rc] at z
    rw [show ∑ j ∈ members (preparers v.P), (c.getD (rank v.P j) []).getD _ 0 = 0 from z, zero_add, sum_comm]
    refine sum_congr rfl fun s hs => ?_
    rw [← interp' h.alg h.staffed (on s (mem_range.1 hs)) (by omega)]
    exact sum_congr rfl fun j hj => by rw [← (fresh_cell fr hj (mem_range.1 hs)).2]; rfl
  | l + 1, hl => by
    obtain ⟨ζ, k1, k2⟩ := chain_sum h fr rc fz idle z nodes l (by omega)
    let b := Slots.blocks v.t l
    let far (m : ℕ) := lag C.nodes (2 * b - 1) m (v.z l)
    let G (m : ℕ) := valueAt C v (column c (nodeAt v l m)) 0 + (replyTo C v (nats v.t.levels.val)[l]!).getD m 0
    have pos : 0 < v.P.terms.slots.val := by have := h.staffed.2.2.1; omega
    have on (m) (hm : m < 2 * b - 2) : On C v.P 0 v.P.terms.f.val (fun j => (c.getD (rank v.P j) []).getD (nodeAt v l m) 0 +
        (replyTo C v (nats v.t.levels.val)[l]!).getD m 0) (G m) :=
      ((fits_on h.alg h.staffed (nodes l hl m hm).1 0).congr (fun j _ => fn_column c _ j) rfl).add (.const ..)
    have sum (m) (hm : m < 2 * b - 2) : ∑ j ∈ members (preparers v.P), (c.getD (rank v.P j) []).getD (nodeAt v l m + 1) 0 = G m :=
      (column_sum rc _).symm.trans (nodes l hl m hm).2
    refine ⟨fun s => if s = 0 then far 0 * (ζ 0 - ∑ m ∈ range (b - 1), G m) + ∑ m ∈ range (2 * b - 2), far (m + 1) * G m else far 0 * ζ s,
      fun s hs => ?_, ?_⟩
    · simp only [chain]
      split
      · subst s
        exact ⟨(((k1 0 pos).1.sub (.sum _ fun m hm => on m (by have := mem_range.1 hm; omega))).mul_left _).add
          (.sum _ fun m hm => (on m (mem_range.1 hm)).mul_left _), fun e => absurd rfl e⟩
      · exact ⟨(k1 s hs).1.mul_left _, fun e id => by rw [(k1 s hs).2 e id, mul_zero]⟩
    · obtain ⟨k, ek⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
      simp only [chain, sum_add_distrib, ← mul_sum, sum_sub_distrib]
      rw [k2, sum_comm, sum_congr rfl fun m hm => sum m (by have := mem_range.1 hm; omega), sum_comm, ek, sum_range_succ', sum_range_succ']
      simp only [← mul_sum, Nat.succ_ne_zero, if_false, if_true]
      rw [sum_congr rfl fun m hm => congrArg _ (sum m (mem_range.1 hm))]
      ring

theorem good_levels (h : Setting C I v len log A) (inv : Inv C v n W) {left sums} (hw : W.wait = .levels left sums) (hy : ByRank v.P y)
    (s : Sound C v A W U (y.map some)) : Good C v n (onLevelsOf C v W left sums y) := by
  simp only [Inv, hw] at inv
  simp only [Sound, hw] at s
  obtain ⟨rfl, all, fr, l, lr, idle, no⟩ := inv
  refine good_reading (all ▸ hy) fun c lc hc => good_names fun ok => ?_
  have rc : ByRank v.P c := lc.trans hy
  have lt {a} (m : a ∈ v.t.lasts.val.zipIdx) : a.2 < v.t.lasts.val.length ∧ a.1 ∈ v.t.lasts.val :=
    let ⟨x, e⟩ := List.mem_zipIdx' m; ⟨x, e ▸ List.getElem_mem x⟩
  simp only [not_not] at ok
  dsimp only
  split
  · next a e =>
    have no : ¬ Fits C v a.2.2 := by simpa using List.find?_some e
    have m := List.mem_of_find?_eq_some e
    simp only [List.mem_append, List.mem_map, List.mem_range] at m
    rcases m with (⟨b, m, rfl⟩ | ⟨b, m, rfl⟩) | ⟨b, m, rfl⟩
    exacts [good_side h l (.inl ⟨by simp, _, (lt m).2, rfl⟩) (lr _ (lt m).1) no, good_side h l (.inl ⟨by simp, _, (lt m).2, rfl⟩) (byRank_column rc _) no,
      good_side h l (.inr ⟨rfl, m⟩) (byRank_column rc _) no]
  next e1 =>
  simp only [List.find?_eq_none, List.mem_append, List.mem_map, List.mem_range, decide_eq_true_eq, not_not] at e1
  have fx (a) (m : a ∈ v.t.lasts.val.zipIdx) := fits_on h.alg h.staffed (e1 _ (.inl (.inl ⟨a, m, rfl⟩))) a.1.slot.val
  have fy (a) (m : a ∈ v.t.lasts.val.zipIdx) := fits_on h.alg h.staffed (e1 _ (.inl (.inr ⟨a, m, rfl⟩))) a.1.slot.val
  obtain ⟨k, mk, mt, T⟩ := h.testIn
  split
  · next a e =>
    have m := List.mem_of_find?_eq_some e
    obtain ⟨pl, pk⟩ := h.test.places.2 _ (lt m).2
    have sd : (step v.P a.1.place.val).senders = v.P.parties.narrow := (T.lasts _ (lt m).2).1.2.1
    have sub := fun j => Honest.Round.sender_mem h.framed pl.1 (j := j)
    refine good_pads h (by omega) ⟨pl.1, by rw [pl.2.2.2]; decide, .inr (.inl pl.2.1)⟩ (by rw [pl.2.2.1]; rfl) (off_whole h pl.2.2.1 pk ?_)
    rw [sum_congr rfl fun j hj => fn_listed _ (sub j hj)]
    refine (interp h.alg h.staffed sub (fx a m) (by
      rw [sd, ← listed_length, h.batch.narrow, List.length_take, listed_length]; have := h.staffed.2.2.2.2; have := h.valid.1; omega)).trans_ne ?_
    simpa [Slots.opened] using List.find?_some e
  next e2 =>
  simp only [List.find?_eq_none, decide_eq_true_eq, not_not] at e2
  have node {a} : a ∈ (v.t.levels.val.zipIdx.flatMap fun p => (List.range (2 * Slots.blocks v.t p.2 - 2)).map fun m => (p.1.val, m, nodeAt v p.2 m)) ↔
      ∃ l < v.t.levels.val.length, ∃ m < 2 * Slots.blocks v.t l - 2, a = ((nats v.t.levels.val)[l]!, m, nodeAt v l m) := by
    simp only [List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨fun ⟨p, m, x, hx, e⟩ => let ⟨u, r⟩ := List.mem_zipIdx' m; ⟨_, u, x, hx, by rw [← e, nats_get u, r]⟩,
      fun ⟨l, hl, x, hx, e⟩ => ⟨(_, l), List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hl), x, hx, by rw [e, nats_get hl]⟩⟩
  split
  swap
  · next a e =>
    have bad := List.find?_some e
    obtain ⟨l, hl, m, hm, rfl⟩ := node.1 (List.mem_of_find?_eq_some e)
    obtain ⟨pl, sd, pk, ⟨w, ew, hw⟩, -⟩ := h.test.places.1 l hl
    split
    · next fit =>
      refine good_pads h (by omega) ⟨pl.1, pl.2.2.2 ▸ hm, .inl pl.2.1⟩ (by rw [pl.2.2.1]; rfl) (off_whole h pl.2.2.1 pk fun e => ?_)
      simp only [fit, not_true, false_or, decide_eq_true_eq] at bad
      refine bad ?_
      rw [replyTo, ← e, sd, ← interp' h.alg h.staffed (fits_on h.alg h.staffed fit 0) (by omega), column_sum rc, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have : rank v.P j < c.length := rc ▸ rank_lt hj
      rw [← (fresh_cell fr hj (by have := h.staffed.2.2.1; omega)).2, fn_column]
      simp [fn, cell, List.getD_eq_getElem?_getD, this]
    · next fit =>
      simp only [show (step v.P _).mask = _ from ew, Option.elim_some]
      refine good_descend h ⟨hw.1, hw.2.2 ▸ hm, by rw [hw.2.1]; rfl⟩ (byRank_column rc _) (fun k => fit ?_) (by have := cost_le v.P (.lane w.val m); omega)
      have := h.whole.1
      simp only [FitsAt, hw.2.1] at k
      split at k
      · simp_all [IsWhole]
      · exact k
  next e3 =>
  simp only [List.find?_eq_none, decide_eq_true_eq, not_or, not_not] at e3
  obtain ⟨r1, r2⟩ := h.rows_facts (h.test.parts.2.1 l)
  refine good_rows h (k := 6) (fresh_weighs h fr l) (byRank_column rc _) (fun z => no ⟨?_, fun a m => e2 a m ▸ fx a m⟩) r1 le_rfl r2 (by omega)
  have claim {k j} (hk : k < v.t.lasts.val.length + v.P.terms.slots.val) (hj : j ∈ members A) :=
    claimAt_eq hy hc (hk.trans (nodeAt_ge _ 0)) (sub_of_and h.among.1 hj)
  obtain ⟨ζ, k1, k2⟩ := chain_sum h fr rc (fun s hs => e1 _ (.inr ⟨s, hs, rfl⟩))
    (fun u hu id j hj => (fn_column ..).symm.trans ((claim (by omega) hj).symm.trans (s u hu id j hj).1)) z
    (fun l hl m hm => e3 _ (node.2 ⟨l, hl, m, hm, rfl⟩)) _ le_rfl
  let Y (a : Last × ℕ) := Slots.opened C.toField v.P v.x a.1 * valueAt C v (column c a.2) a.1.slot.val
  refine ⟨fun u => ((v.t.lasts.val.zipIdx.filter (·.1.slot.val = u)).map Y).sum - ζ u, fun u hu => ?_, ?_⟩
  · by_cases id : Idle v u
    · have ne : u ≠ 0 := by
        rintro rfl
        have len : 0 < v.t.rows.val.length := List.length_pos_iff.2 (h.test.parts.2.1 l)
        obtain ⟨i, mi⟩ := List.exists_mem_of_ne_nil _ (h.test.parts.1 (h.test.parts.2.1 l))
        have := (T.blinds.1.2 0 len).1.2 ⟨i, mi, .inr ⟨rfl, fun e => l (List.eq_nil_of_length_eq_zero (by rw [h.ht.levels.1, e]; rfl))⟩⟩
        rw [Idle, List.getD_eq_getElem _ _ len] at id
        simp [id] at this
      refine (Batch.OnCurve.zero ..).congr (fun j _ => (idle u hu id j).symm) ?_
      dsimp only
      rw [(k1 u hu).2 ne id, sub_zero, List.sum_eq_zero fun x m => ?_]
      obtain ⟨a, ma, rfl⟩ := List.mem_map.1 m
      obtain ⟨m, e⟩ := List.mem_filter.1 ma
      exact mul_eq_zero_of_right _ (h.among_zero (fy a m) fun j hj =>
        (claim (by have := (lt m).1; omega) hj).symm.trans ((s u hu id j hj).2 a m (of_decide_eq_true e)))
    · refine ((Batch.OnCurve.list_sum _ fun a m => ?_).sub (k1 u hu).1).congr (fun j hj => (((ok _ (rank_lt hj)).2 u hu).resolve_left id).symm) rfl
      obtain ⟨m, e⟩ := List.mem_filter.1 m
      exact of_decide_eq_true e ▸ ((fy a m).congr (fun j _ => fn_column c _ j) rfl).mul_left _
  · rw [sum_sub_distrib, sum_slots _ (fun a : Last × ℕ => a.1.slot.val) _ fun a m => (h.ht.lasts.2.2.2 _ (lt m).2).1, ← k2,
      sum_congr rfl fun j hj => (ok _ (rank_lt hj)).1, sum_list, sub_eq_zero]
    refine congrArg _ (List.map_congr_left fun a m => ?_)
    simp only [Y]
    rw [← e2 a m, ← interp' h.alg h.staffed ((fx a m).mul (fy a m)) (by omega)]
    refine sum_congr rfl fun j hj => ?_
    rw [← (fresh_cell fr hj (h.ht.lasts.2.2.2 _ (lt m).2).1).2, fn_column, mul_assoc]; rfl

end Refine.SeedEngineFirm.Dispute.Ends
