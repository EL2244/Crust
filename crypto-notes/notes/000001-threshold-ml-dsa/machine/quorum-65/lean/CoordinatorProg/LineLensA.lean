import CoordinatorProg.LineKitB
/-! The lengths in the form of a message. -/
namespace Threshold.JPf.Ln
open E2E hiding Vec Head PartySlot
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.Moulin.Out.L Threshold.Num Threshold.JCode Threshold.Code Classical
variable {c : Lot} {i : Place}
open MM.Packed (corrSet)
open MM.Packed.Lay (nD a0 a1)
open Pk

theorem fc_count {α : Type} (L : List α) (q : α → Nat → Bool) (op : Nat) (h : ∀ d, (L.filter (q · d)).length = op) (N : Nat) :
    (L.map fun j => ((List.range N).filter (q j)).length).sum = N * op := by
  induction N with
  | zero => exact Nat.le_antisymm (count_le L q op (fun d => Nat.le_of_eq (h d)) 0) (by omega)
  | succ N ih =>
    rw [List.map_congr_left (g := fun j => ((List.range N).filter (q j)).length + if q j N then 1 else 0) fun j _ => by
      rw [List.range_succ, List.filter_append, List.length_append]; cases h : q j N <;> simp [h], sum_bits L _ (q · N), Nat.succ_mul, ih, h N]
theorem fc_corr {G : List Place} {dg wd cnt : Nat} (hG : G.Nodup) (hd : dg + 2 ≤ G.length) :
    (E2E.Hon.corrIx G dg wd cnt i).length + (if i ∈ G then Index.cdiv cnt wd else 0) = Index.cdiv cnt wd * (G.length - dg - 1) := by
  unfold E2E.Hon.corrIx
  rw [List.length_flatMap]
  simp only [List.length_map]
  rw [fc_count G (fun j ι => decide (j ∈ corrSet G (openSet G dg ι) i)) (if i ∈ G then G.length - dg - 2 else G.length - dg - 1) (fun ι => ?_) _]
  · split
    · rw [← Nat.mul_succ]; congr 1; omega
    · rfl
  have hm : ∃ me, ((i ∈ G ∧ me = G.idxOf i) ∨ (i ∉ G ∧ G.length ≤ me)) ∧ (i ∈ G ↔ me < G.length) := by
    by_cases c : i ∈ G
    · exact ⟨_, .inl ⟨c, rfl⟩, iff_of_true c (List.idxOf_lt_length_of_mem c)⟩
    · exact ⟨_, .inr ⟨c, Nat.le_refl _⟩, iff_of_false c (Nat.lt_irrefl _)⟩
  obtain ⟨me, hm, lt⟩ := hm
  have l := Index.corrected_length (op := G.length - dg - 1) (ι % G.length) me (m' := G.length) (by omega)
  have c := Index.length_filter_compl (Index.corrected_nodup (op := G.length - dg - 1) (ι % G.length) me (m' := G.length) (by omega))
    fun x hx => corrected_lt (by omega) hx
  have s := (List.filter_append_perm (fun x => decide (x ∈ Index.corrected G.length (G.length - dg - 1) (ι % G.length) me))
    (List.range G.length)).length_eq
  rw [List.length_append, List.length_range, List.filter_congr (p := fun x => !decide (x ∈ Index.corrected G.length (G.length - dg - 1) (ι % G.length) me))
    (q := fun x => decide (x ∉ Index.corrected G.length (G.length - dg - 1) (ι % G.length) me)) fun x _ => by simp] at s
  rw [filter_pos, List.length_map, List.filter_congr (q := fun x => decide (x ∈ Index.corrected G.length (G.length - dg - 1) (ι % G.length) me))
    fun x hx => by simp only [mem_corr hG (List.mem_range.1 hx) hm]]
  simp only [lt]
  split at l <;> split <;> omega
theorem fc_deal (f : Fine c) (hi : i ∈ c.R.places) : let T := c.R.task
    E2E.Hon.len0 c.R i + E2E.Hon.len1 c.R i + nD T * (c.R.kap - 1) + a0 T + (if i ∈ c.R.S then a1 T else 0) = nF T ∧
      (E2E.Hon.corrIx c.R.S c.R.f T.wd T.n2 i).length + (if i ∈ c.R.S then a2 T else 0) = nG T := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, -, -, nd, -⟩ := task_eq f.ok.2.1 f.ok.1
  have L := (Pk.task_le c.R.task e6).1
  have nS : c.R.S.Nodup := e8 ▸ nd.sublist (List.take_sublist ..)
  have a := fc_corr (i := i) (dg := c.R.task.fb) (wd := c.R.task.wd) (cnt := c.R.task.n0) nd (by omega)
  have b := fc_corr (i := i) (dg := c.R.f) (wd := c.R.task.wd) (cnt := c.R.task.n1) nS (by omega)
  have d := fc_corr (i := i) (dg := c.R.f) (wd := c.R.task.wd) (cnt := c.R.task.n2) nS (by omega)
  rw [if_pos hi] at a
  unfold E2E.Hon.len0 E2E.Hon.len1 nF nG a0 a1 a2
  dsimp only
  rw [e1, e2, e3, e5]
  omega
theorem fc_holders (f : Fine c) (hi : i ∈ c.R.places) : (c.R.S.filter (· ≠ i)).length + (if i ∈ c.R.S then 1 else 0) = c.R.S.length := by
  have l : c.R.places.length = c.R.S.length + c.R.N.length := List.length_append
  have := span_count f.sorted hi (a := 0) (n := c.R.S.length) (by omega)
  have m := me_span f.sorted hi (a := 0) (n := c.R.S.length)
  rw [span_S] at this m
  rw [← bit_congr m] at this
  exact this
theorem fc_groups (f n : Nat) : Share.groups f n ≤ n := by
  unfold Share.groups
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [Nat.succ_mul, Nat.mul_succ]; omega))
theorem fc_form (f : Fine c) (hi : i ∈ c.R.places) {n : Nat} (h2 : 2 ≤ n) (h20 : n ≤ 20) (hs : 18 < n → i ∈ c.R.S) : let F := c.form n i; let T := c.R.task
    F.sum = (if n = 7 ∧ i ∉ c.R.D then 0 else (c.bare n).sum.1, 0) ∧ (c.bare n).sum.1 ≤ 160000 ∧
    F.ent = (if n = 19 then (2816, 49152) else (c.bare n).ent i) ∧ F.ent.1 ≤ 2816 ∧ F.ent.2 ≤ 49152 ∧
    F.tell = (if n = 4 ∧ i ∈ c.R.S then 40 else 0, if n = 3 ∧ i ∈ c.R.D then 112640 else if n = 4 ∧ i ∈ c.R.S then 40 else 0) ∧
    F.give = (if n = 2 then nF T - a0 T - (if i ∈ c.R.S then a1 T else 0) else if n ≤ 11 then T.cnt n else 0,
      if n = 2 then nG T - (if i ∈ c.R.S then a2 T else 0) else 0) ∧
    F.keys = (if n = 4 ∧ i ∈ c.R.D then 8 else 0) ∧
    F.to.length = if (n = 3 ∨ n = 11) ∨ 17 ≤ n then c.R.S.length - (if i ∈ c.R.S then 1 else 0) else 0 := by
  have pk := f.ok.2.1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, -, -, -, -, -, -, -, -, kb⟩ := task_eq pk f.ok.1
  have L := (Pk.task_le c.R.task e6).1
  have K := (f.ok.1.K_ok kb).1
  have Ka : c.R.task.Ka = 8 := by unfold Index.Task.Ka; omega
  have Kc : c.R.task.Kc = 40 := by omega
  obtain ⟨d1, d2⟩ := fc_deal f hi
  have ho := fc_holders f hi
  have g1 := fc_groups c.R.f 2816
  have g2 := fc_groups c.R.f 49152
  have M1 : c.R.task.M1 = 972 := rfl
  have M2 : c.R.task.M2 ≤ 5011 := by omega
  clear L
  by_cases s : i ∈ c.R.S <;> by_cases d : i ∈ c.R.D <;>
  rcases (by omega : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨
    n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
    | exact absurd (hs (by decide)) s
    | (simp only [s, if_true, if_false] at d1 d2 ho
       simp [Lot.form, Lot.bare, Lot.lens, Hon.runForm, Hon.postForm, Hon.post, runPlan, Par.lst, Par.lstP, Par.sumLen, on, pk, kb, hi, s, d, Ka, Kc, K, e4, M1]
       try simp only [ne_eq, decide_not] at ho
       try first | omega | exact fun a h e => s (e ▸ h))
end Threshold.JPf.Ln
