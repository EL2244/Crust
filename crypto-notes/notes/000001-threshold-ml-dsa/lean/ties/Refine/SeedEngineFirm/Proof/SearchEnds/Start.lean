import Refine.SeedEngineFirm.Proof.SearchEnds.Sides
import Refine.SeedEngineFirm.Proof.SearchEnds.Entry
import Refine.SeedEngineFirm.Proof.HonestSearch.Start
import Refine.SeedEngineFirm.Proof.HonestSearch.LevelsKeeps
/-! # Step 1 -/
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
variable {U i : ℕ} {y : List Bytes} {c : List (List R)}

theorem take_sum (l : List R) (m : ℕ) : (l.take m).sum = ∑ k ∈ range m, l.getD k 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ← ih, List.take_add_one, List.sum_append]; cases e : l[m]? <;> simp [e]
theorem column_sum (hc : ByRank v.P c) (k : ℕ) : (column c k).sum = ∑ j ∈ members (preparers v.P), cell c (rank v.P j) k := by
  rw [sum_rank (byRank_column hc k)]; simp only [fn_column]
theorem sum_list {α β : Type} (s : Finset α) (l : List β) (f : α → β → R) : ∑ j ∈ s, (l.map (f j)).sum = (l.map fun b => ∑ j ∈ s, f j b).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]
theorem Setting.testIn (h : Setting C I v len log A) : ∃ k, k ∈ tallies v.P ∧ v.t ∈ k.tests.val ∧ TestIn v.P k v.t := by
  obtain ⟨k, e, -⟩ := h.batch.tally
  have lt : v.test < k.tests.val.length := by simpa [e] using h.tested.1
  have m : v.t ∈ k.tests.val := by rw [View.t, e, List.getElem!_cons_zero, getElem!_pos k.tests.val _ lt]; exact List.getElem_mem _
  exact ⟨k, by simp [e], m, (h.firm.tallies.2 k (by simp [e])).tests _ m⟩
theorem Setting.rows_facts (h : Setting C I v len log A) (h0 : v.t.rows.val ≠ []) : 0 < (rows v).length ∧ (rows v).length ≤ 81 ^ 6 := by
  obtain ⟨i, t, e⟩ := List.exists_cons_of_ne_nil (h.test.parts.1 h0)
  have := (h.ht.lines i (by simp [e])).1
  refine ⟨by simp [rows, e]; omega, ?_⟩
  have : ((Slots.order v.t).map fun i => (line v.P i).count.val).sum < cap := lt_of_le_of_lt (List.sum_le_sum fun i _ => by nlinarith) h.ht.size
  rw [rows_length, rowsTo, List.take_length]
  exact this.le.trans (by rw [cap_eq]; norm_num)
theorem Setting.on_zero (h : Setting C I v len log A) {s g γ} (k : On C v.P s v.P.terms.f.val g γ) (z : ∀ j ∈ members (preparers v.P), g j = 0) : γ = 0 := by
  rw [← interp' h.alg h.staffed k (by omega)]
  exact sum_eq_zero fun j hj => by rw [z j hj, mul_zero]
/-- The blind of tested wire i in slot s. -/
abbrev blindIn (v : View R) (i s : ℕ) : Option Blind := (blinds v.t).find? fun b => b.tested = i ∧ b.slot = s
theorem blind_in {b} (m : b ∈ blinds v.t) : blindIn v b.tested b.slot = some b := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem m
  have := find_fresh v.t hk
  have e : blinds v.t = (blinds v.t).take k ++ (blinds v.t)[k] :: (blinds v.t).drop (k + 1) := by simp
  generalize (blinds v.t)[k] = b at *
  rw [blindIn, e, List.find?_append, this, Option.none_or, List.find?_cons_of_pos (by simp)]
theorem blind_some {i s b} (e : blindIn v i s = some b) : b ∈ blinds v.t ∧ b.tested = i ∧ b.slot = s :=
  ⟨List.mem_of_find?_eq_some e, by simpa using List.find?_some e⟩
theorem bySlot_at {s} (hs : s < v.P.terms.slots.val) : (bySlot v c i).getD s [] = ((blindIn v i s).bind (·.part)).elim (c.map fun _ => 0) (column c) := by
  rw [bySlot, getD_range_map', if_pos hs]
theorem fn_zero (j : ℕ) : fn v.P (c.map fun _ => (0 : R)) j = 0 := by
  simp only [fn, List.getD_eq_getElem?_getD, List.getElem?_map]
  generalize getElem? c (rank v.P j) = o
  cases o <;> rfl
theorem blind_filter (i s : ℕ) (g : Blind → R) : ((((blinds v.t).filter (·.tested = i)).filter (·.slot = s)).map g).sum = (blindIn v i s).elim 0 g := by
  have all : ∀ b ∈ ((blinds v.t).filter (·.tested = i)).filter (·.slot = s), blindIn v i s = some b := fun b m => by
    simp only [List.mem_filter, decide_eq_true_eq] at m
    rw [← m.1.2, ← m.2, blind_in m.1.1]
  have nd : (((blinds v.t).filter (·.tested = i)).filter (·.slot = s)).Nodup :=
    (((blinds_apart v.t).imp fun k e => k (by simp [e])).filter _).filter _
  cases e : blindIn v i s with
  | none => exact List.sum_eq_zero fun x m => by obtain ⟨b, m, -⟩ := List.mem_map.1 m; simpa [e] using all b m
  | some b =>
    have := List.find?_some e
    rw [List.perm_singleton.1 ((List.perm_ext_iff_of_nodup nd (List.nodup_singleton b)).2 fun x => ⟨fun m => by simpa [e, eq_comm] using all x m, fun m => by
      simpa [List.mem_singleton.1 m, List.mem_of_find?_eq_some e, and_comm] using this⟩)]
    simp
theorem idle_iff (hr : v.t.rows.val ≠ []) {s} : blindIn v v.t.lasts.val.length s = none ↔ Idle v s := by
  refine ⟨fun e => by_contra fun k => ?_, fun k => List.find?_eq_none.2 fun b m e => ?_⟩
  · obtain ⟨w, ew⟩ := Option.ne_none_iff_exists'.1 k
    obtain ⟨b, m, e1, e2⟩ := on_mem (i := v.t.lasts.val.length) (first := rowsFrom v.t) (parts := v.t.levels.val ≠ []) (mem_cells_iff.2 ⟨w, ew, rfl⟩)
    exact List.find?_eq_none.1 e b (by rw [blinds_eq]; simp [m]) (by simp [e1, e2])
  · obtain ⟨e1, e2⟩ := of_decide_eq_true e
    rcases blind_of m with ⟨lt, -⟩ | ⟨-, -, a, -⟩ | ⟨g, a, -⟩
    · omega
    · obtain ⟨w, ew, -⟩ := mem_cells_iff.1 a
      rw [e2, show _ = none from k] at ew; cases ew
    · simp [tested, hr, g] at a; omega

section
variable (h : Setting C I v len log A) (fr : Fresh C v W) (hc : ByRank v.P c) {β : R}
  (hβ : ∀ b ∈ blinds v.t, b.tested = i → On C v.P b.slot v.P.terms.f.val (fn v.P (column c b.place)) β)
  (ht : ∀ j < (members (preparers v.P)).card, termOf C v (W.factors.getD j []) (c.getD j []) i = cell c j (1 + i))
include h fr hc hβ ht
/-- The terms on a tested wire add up to β times the values of its parts. -/
theorem term_sum {γ : ℕ → R} (hγ : ∀ b ∈ blinds v.t, b.tested = i → ∀ k ∈ b.part, On C v.P b.slot v.P.terms.f.val (fn v.P (column c k)) (γ b.slot)) :
    (column c (1 + i)).sum = β * ∑ s ∈ range v.P.terms.slots.val, ((blindIn v i s).bind (·.part)).elim 0 fun _ =>
      γ s - v.t.lasts.val[i]?.elim 0 (Slots.opened C.toField v.P v.x) := by
  rw [column_sum hc, sum_congr rfl fun j hj => (ht _ (rank_lt hj)).symm]
  simp only [termOf]
  rw [sum_list, ← sum_slots _ (·.slot) _ fun b m => (blinds_ok h.ht (List.mem_of_mem_filter m)).2.2.2.1, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [blind_filter]
  cases e : blindIn v i s with
  | none => simp
  | some b =>
    obtain ⟨m, e1, rfl⟩ := blind_some e
    cases p : b.part with
    | none => simp [p]
    | some k =>
      simp only [p, Option.elim_some, Option.bind_some]
      rw [← interp' h.alg h.staffed ((hβ b m e1).mul ((hγ b m e1 k p).sub (.const _ _ _ _ _))) (by omega)]
      refine sum_congr rfl fun j hj => ?_
      rw [← (fresh_cell fr hj (mem_range.1 hs)).2, fn_column, fn_column, mul_assoc]; rfl
theorem term_cancels (hi : v.t.lasts.val.length ≤ i) (k : Cancels C v (bySlot v c i)) : (column c (1 + i)).sum = 0 := by
  obtain ⟨γ, k1, k2⟩ := k
  rw [term_sum h fr hc hβ ht (γ := γ) fun b m e k p => by
    have := k1 _ (blinds_ok h.ht m).2.2.2.1
    rwa [bySlot_at (blinds_ok h.ht m).2.2.2.1, ← e, blind_in m, Option.bind_some, show b.part = _ from p] at this,
    List.getElem?_eq_none hi, sum_congr rfl (g := γ) fun s hs => ?_, k2, mul_zero]
  have := k1 s (mem_range.1 hs)
  rw [bySlot_at (mem_range.1 hs)] at this
  cases e : (blindIn v i s).bind (·.part) with
  | none => exact (h.on_zero this fun j hj => by rw [e]; exact fn_zero j).symm
  | some k => exact sub_zero _
end

theorem good_start (h : Setting C I v len log A) (hf : failed v.P log = some v.test) (inv : Inv C v n W) (hw : W.wait = .start) (hy : ByRank v.P y)
    (s : Sound C v A W U (y.map some)) : Good C v n (start C v W (revealed C v log) y) := by
  simp only [Inv, hw] at inv
  simp only [Sound, hw] at s
  obtain ⟨rfl, all, fr⟩ := inv
  have no : v.t.levels.val = [] → v.t.lasts.val = [] := fun c => h.ht.lasts.2.1 (List.eq_nil_of_length_eq_zero (by rw [← h.ht.levels.1, c]; rfl))
  refine good_reading (all ▸ hy) fun c lc hc => good_names fun ok => ?_
  have rc : ByRank v.P c := lc.trans hy
  simp only [not_not] at ok
  split
  · exact good_accounts ‹_›
  next z =>
  cases e : firstOf (tested v.t) fun i => (column c (1 + i)).sum ≠ 0 with
  | none =>
    refine (entries_sum h hf (fun j hj => (ok j hj).1) ?_).elim
    simp only [take_sum]
    rw [sum_ranks (P := v.P) fun j => ∑ k ∈ range (1 + tested v.t), (c.getD j []).getD k 0, sum_comm, add_comm, sum_range_succ']
    exact (congrArg₂ _ (sum_eq_zero fun k hk => (column_sum rc _).symm.trans (add_comm 1 k ▸ not_not.1 (firstOf_none.1 e k (mem_range.1 hk))))
      ((column_sum rc 0).symm.trans (not_not.1 z))).trans (add_zero _)
  | some i =>
  obtain ⟨hi, ne, -⟩ := firstOf_some.1 e
  simp only [Option.elim_some]
  split
  · next b eb =>
    obtain ⟨w1, w2, w3⟩ := (blinds_ok h.ht (List.mem_of_find?_eq_some eb)).2.2.2.2
    refine good_descend h ⟨w1, by rw [w3]; decide, by rw [w2]; rfl⟩ (byRank_column rc _) (fun k => (show _ ∧ ¬ Fits C v (column c b.place) by simpa using List.find?_some eb).2 ?_)
      (by have := cost_le v.P (.lane b.wire 0); omega)
    have := h.alg.shape.2.2.2.2.2.2.2.1
    simp only [FitsAt, w2] at k
    split at k
    · simp_all [IsWhole]
    · exact k
  next eb =>
  obtain ⟨β, sh⟩ := s i
  have hβ (b) (m : b ∈ blinds v.t) (e : b.tested = i) : On C v.P b.slot v.P.terms.f.val (fn v.P (column c b.place)) β := by
    have on := fits_on h.alg h.staffed (y := column c b.place) (by simpa [e] using List.find?_eq_none.1 eb b m) b.slot
    have := share_value h.alg h.staffed h.among.1 h.among.2 (sh b m e) on fun j hj =>
      congrArg _ (claimAt_eq hy hc (blinds_ok h.ht m).1 (sub_of_and h.among.1 hj))
    rwa [show valueAt C v _ _ = β by simpa using this] at on
  have tst : tested v.t = v.t.lasts.val.length + (if v.t.rows.val = [] then 0 else 1) + if v.t.gap.val = [] then 0 else 1 := rfl
  split
  · next g =>
    refine good_all h (by omega) ⟨rfl, rfl, g.1, by simp [bySlot], fun k => ne (term_cancels h fr rc hβ (fun j hj => ((ok j hj).2 i hi).resolve_left ?_) ?_ k)⟩
    · rintro ⟨-, a, b⟩; simp [a, g.1] at tst; omega
    · simp only [g.1, if_false] at tst; omega
  next g =>
  split
  · next l =>
    have hr := h.test.parts.2.1 l
    have ht := fun j hj => ((ok j hj).2 i hi).resolve_left fun k => l k.1
    refine good_all h (by omega) ⟨rfl, rfl, fr, l, fun k hk => ?_, fun s hs id j => ?_, fun ⟨k1, k2⟩ => ne ?_⟩
    · rw [getD_range_map', if_pos hk]; exact byRank_column rc _
    · rw [bySlot_at hs, (idle_iff hr).2 id]; exact fn_zero j
    by_cases lt : i < v.t.lasts.val.length
    · rw [term_sum h fr rc hβ ht (γ := fun _ => Slots.opened C.toField v.P v.x v.t.lasts.val[i]) fun b m e k p => ?_, List.getElem?_eq_getElem lt]
      · exact mul_eq_zero_of_right _ (sum_eq_zero fun s _ => by cases (blindIn v i s).bind (·.part) <;> simp)
      have := k2 (v.t.lasts.val[i], i) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem lt))
      rw [getD_range_map', if_pos lt] at this
      rw [blinds_eq, List.mem_append, List.mem_append] at m
      rcases m with (m | m) | m
      · obtain ⟨u, hu, rfl⟩ := mem_last m
        obtain rfl : u = i := e
        obtain rfl := Option.some.inj p
        exact this
      · obtain ⟨_, -, _, -, -, e2, -⟩ := mem_on m; omega
      · obtain ⟨_, -, _, -, -, e2, -⟩ := mem_on m; simp only [hr, if_false] at tst; omega
    · obtain rfl : i = v.t.lasts.val.length := by by_cases q : v.t.gap.val = [] <;> simp [hr, q] at tst g <;> omega
      exact term_cancels h fr rc hβ ht le_rfl k1
  next l =>
  have l := not_not.1 l
  have hr : v.t.rows.val ≠ [] := fun q => by by_cases p : v.t.gap.val = [] <;> simp [q, p, no l] at tst g <;> omega
  obtain rfl : i = v.t.lasts.val.length := by by_cases p : v.t.gap.val = [] <;> simp [hr, p, no l] at tst g ⊢ <;> omega
  obtain ⟨r1, r2⟩ := h.rows_facts hr
  have row (j) (hj : j ∈ members (preparers v.P)) {α : Type} (F : ℕ → List R → α) (d : α) :
      (W.factors.mapIdx F).getD (rank v.P j) d = F (rank v.P j) (W.factors.getD (rank v.P j) []) := by
    have : rank v.P j < W.factors.length := by rw [fr, List.length_map]; exact (rank_facts hj).1
    simp [List.getD_eq_getElem?_getD, this]
  refine good_rows h (k := 6) ⟨fun j hj => by rw [row j hj, List.length_mapIdx, (fresh_cell (s := 0) fr hj (by have := h.staffed.2.2.1; omega)).1],
    β, fun d g γ hd k => ?_⟩ (byRank_column rc _) ne r1 le_rfl r2 (by omega)
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hs := mem_range.1 hs
  have each (j) (hj : j ∈ members (preparers v.P)) : cell (W.factors.mapIdx fun j f => f.mapIdx fun s a =>
      (blindIn v v.t.lasts.val.length s).elim 0 fun b => a * cell c j b.place) (rank v.P j) s = (blindIn v v.t.lasts.val.length s).elim 0 fun b =>
        C.weight v.P.terms (preparers v.P) j s * fn v.P (column c b.place) j := by
    obtain ⟨a, b⟩ := fresh_cell fr hj hs
    rw [cell, row j hj, List.getD_eq_getElem _ _ (by simpa [-List.getD_eq_getElem?_getD, a] using hs), List.getElem_mapIdx, ← b, cell,
      List.getD_eq_getElem _ 0 (a ▸ hs)]
    simp only [fn_column]
  rw [sum_congr rfl fun j hj => congrArg (· * g s j) (each j hj)]
  cases e : blindIn v v.t.lasts.val.length s with
  | none => simp [(k s hs).2 l ((idle_iff hr).1 e)]
  | some b =>
    obtain ⟨m, e1, rfl⟩ := blind_some e
    rw [if_pos l] at hd
    simp only [Option.elim_some, mul_assoc]
    exact interp h.alg h.staffed (Subset.refl _) ((hβ b m e1).mul (k _ hs).1) (by omega)

end Refine.SeedEngineFirm.Dispute.Ends
