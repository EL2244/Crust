import Refine.SeedEngine.Statement.CheckLater
import Refine.SeedEngine.Proof.CheckWide
import Refine.SeedEngine.Proof.Later.Forms
/-! # First claims with dots and parts -/
noncomputable section
namespace Refine.SeedEngine.Batch.Check.Proof
open Aeneas Aeneas.Std Rust seed_engine Classical Finset Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
variable {R : Type} [CommRing R] {C : Checks R} {pt slot : ℕ → R} {S d : ℕ} {P : Plan} {f : Folds} {x : ℕ → Mem} {v : Mem}

theorem laneOf_lt {e : Dot} {g r c o : ℕ} (hr : r < (asRead e g).rows.val) (hc : c < (asRead e g).cols.val) (ho : o < e.outer.val) :
    laneOf e g r c o < e.rows.val * e.cols.val * e.outer.val := by
  have key {a b : ℕ} (ha : a < e.rows.val) (hb : b < e.cols.val) : (a * e.cols.val + b) * e.outer.val + o < e.rows.val * e.cols.val * e.outer.val := by
    have h1 : a * e.cols.val + b + 1 ≤ e.rows.val * e.cols.val := by nlinarith
    nlinarith [Nat.mul_le_mul_right e.outer.val h1]
  unfold laneOf asRead at *
  split at hr <;> rename_i c' <;> simp only [c', if_true, if_false] at hc ⊢
  exacts [key hc hr, key hr hc]
theorem entry_on {L : Line} {s a : ℕ} (h : WireOn C pt slot S d x v L s a) (i : ℕ) :
    OnCurve pt (slot s) S d (fun j => entry C L ((x j).points a) i) (entry C L (v.points a) i) := h.2 i
theorem plain_on {L : Line} {s : ℕ} (hw : ∀ a ∈ L.form.linear.toList ++ L.wire.toList, WireOn C pt slot S d x v L s a.val)
    (hu : ∀ u ∈ L.public, ∀ j ∈ members S, (x j).publics u.val = v.publics u.val) (i : ℕ) :
    OnCurve pt (slot s) S d (fun j => plain C (x j) L i) (plain C v L i) := by
  refine OnCurve.sub (OnCurve.sub ?_ ?_) ?_
  · cases c : L.form.linear with
    | none => exact .zero ..
    | some u => exact entry_on (hw u (by simp [c])) i
  · cases c : L.wire with
    | none => exact .zero ..
    | some u => exact entry_on (hw u (by simp [c])) i
  · cases c : L.public with
    | none => exact .zero ..
    | some u => exact (OnCurve.const _ _ _ _ _).congr (fun j hj => by simp only [Option.elim, hu u c j hj]) rfl

theorem first_in (rg : Rings C) (np : C.small ≠ .P ∧ C.small ≠ .Large) (hP : Framed P) (ok : FoldsOk C P f) (h1 : P.parties.folds = true → P.terms.slots.val = 1)
    (hw : WeighsIn C P f v) : FirstIn C pt slot P f S d x v := fun h hl w => by
  have lines {l} (m : l ∈ smalls C P f w ++ wholes C P f w) : ((∀ e ∈ l.1.dot, l.1.ring = C.small ∧ DotFits P l.1.ring e ∧
      SideOk P l.1.ring e e.right ∧ l.1.count.val = e.rows.val * e.cols.val * e.outer.val ∧ l.1.form.products.val = [] ∧ l.1.form.star = none ∧
      l.1.parts.val = [] ∧ (l.1.wire = none ∨ l.1.public = none)) ∧ (∀ a ∈ l.1.parts.val, l.1.ring = C.small ∧ LaneRing l.1.ring ∧
      IsWire P a.val l.1.ring l.1.count.val) ∧ RowOk C P l.1) ∧ TrueLine C pt slot P S d x v l.1 := by
    obtain ⟨k, hk, e⟩ : ∃ k < (order f).length, l.1 = line P (order f)[k]! := by
      rw [order_length]
      rcases List.mem_append.1 m with m | m
      · obtain ⟨k, hk, e⟩ := mem_smalls m
        exact ⟨k, by omega, e⟩
      · rw [wholes_eq] at m
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 m
        exact ⟨_, by have := List.mem_range.1 hk; omega, rfl⟩
    exact e ▸ ⟨ok.lines _ (order_mem hk), h _ (order_mem hk)⟩
  have small {l} (m : l ∈ smalls C P f w) : l.1.ring = C.small := by
    obtain ⟨k, hk, e⟩ := mem_smalls m
    have : (order f)[k]! ∈ nats f.small.val := by
      have hk : k < (nats f.small.val).length := by simpa using hk
      rw [order, List.getElem!_append_left _ _ _ hk, getElem!_pos _ k hk]; exact List.getElem_mem hk
    exact e ▸ of_decide_eq_true (List.mem_filter.1 (ok.small.subset this)).2
  have sited {l s} (m : l ∈ smalls C P f w ++ wholes C P f w) (c : inSlot s l) (ne : l.1.slot ≠ none) :
      (∀ a ∈ formWires l.1.form ++ nats (l.1.wire.toList ++ l.1.dot.toList.flatMap fun e => [e.left.wire, e.right.wire]),
        WireOn C pt slot S d x v l.1 s a) ∧ ∀ u ∈ l.1.public, ∀ j ∈ members S, (x j).publics u.val = v.publics u.val := by
    obtain ⟨a, e⟩ := Option.ne_none_iff_exists'.1 ne
    have t := (lines m).2
    simp only [TrueLine, e] at t
    obtain rfl : a.val = s := by simpa [inSlot, e] using c
    exact ⟨t.1, t.2.2.1⟩
  have placed {l} (m : l ∈ smalls C P f w) : l.1.slot ≠ none := fun e => by
    have := (lines (List.mem_append_left _ m)).1.2.2
    simp only [RowOk, e] at this
    exact rg.ne ((small m).symm.trans this.1)
  have starless {l} (m : l ∈ smalls C P f w) : l.1.form.star = none := by
    obtain ⟨a, e⟩ := Option.ne_none_iff_exists'.1 (placed m)
    have := (lines (List.mem_append_left _ m)).1.2.2
    simp only [RowOk, e] at this
    exact no_star this.2.2.1 (fun n c => (rg.narrow n).1 ((small m).symm.trans c)) (fun c => np.1 ((small m).symm.trans c))
      fun c => np.2 ((small m).symm.trans c)
  have linear {l} (m : l ∈ smalls C P f w ++ wholes C P f w) (s) (hs : s < P.terms.slots.val) :
      OnCurve pt (slot s) S d (fun j => linearIn C (x j) s l) (linearIn C v s l) := by
    have t := (lines m).2
    have r := (lines m).1.2.2
    unfold linearIn
    cases e : l.1.slot with
    | some a =>
      simp only [TrueLine, e] at t ⊢
      split
      · subst s
        exact OnCurve.sum _ fun i _ => (plain_on (fun b hb => t.1 _ (by
          rcases List.mem_append.1 hb with c | c
          · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem c))
          · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_left _ c)))) t.2.2.1 i).mul_left _
      · exact .zero ..
    | none =>
      simp only [TrueLine, RowOk, e] at t r ⊢
      obtain ⟨-, -, -, -, e1, e2, a, e3, -⟩ := r
      simp only [plain, e1, e2, Option.mem_def.1 e3, Option.elim, sub_zero]
      exact (t.1 a e3 s hs).mul_left _
  refine ⟨fun s hs => ?_, ?_⟩
  · have prods {l} (m : l ∈ smalls C P f w ++ wholes C P f w) (c : inSlot s l) {p} (hp : p ∈ l.1.form.products.val) :
        WireOn C pt slot S d x v l.1 s p.1.val ∧ WireOn C pt slot S d x v l.1 s p.2.val := by
      have ne : l.1.slot ≠ none := fun e => by
        have := (lines m).1.2.2
        simp only [RowOk, e] at this
        simp [this.2.2.1] at hp
      exact ⟨(sited m c ne).1 _ (List.mem_append_left _ (formWires_mem hp).1), (sited m c ne).1 _ (List.mem_append_left _ (formWires_mem hp).2)⟩
    have sub {l} (m : l ∈ (smalls C P f w).filter (inSlot s)) := List.mem_append_left (wholes C P f w) (List.mem_filter.1 m).1
    have sup {l} (m : l ∈ (wholes C P f w).filter (inSlot s)) := List.mem_append_right (smalls C P f w) (List.mem_filter.1 m).1
    have side {l} (m : l ∈ (smalls C P f w).filter (inSlot s)) {e} (he : e ∈ l.1.dot.toList) {a : Wire} (ha : a = e.left.wire ∨ a = e.right.wire) :
        Later.Along pt (slot s) S d (fun j => C.lanes ((x j).points a.val)) (C.lanes (v.points a.val)) := by
      have := (sited (sub m) (List.mem_filter.1 m).2 (placed (List.mem_filter.1 m).1)).1 a.val (List.mem_append_right _ (List.mem_map_of_mem
        (List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he, by simpa using ha⟩))))
      simp only [WireOn, if_pos (small (List.mem_filter.1 m).1)] at this
      exact this
    have sides (e : Dot) : ((asRead e C.pack).left.wire = e.left.wire ∨ (asRead e C.pack).left.wire = e.right.wire) ∧
        ((asRead e C.pack).right.wire = e.left.wire ∨ (asRead e C.pack).right.wire = e.right.wire) := by
      unfold asRead; split <;> simp [swapped]
    have last {a} (ha : a ∈ f.last.toList) : s = 0 := by
      have := ok.last
      rw [show f.last = some a by simpa using ha] at this
      have c := ok.counts.2
      by_cases b : P.parties.folds = true
      · have := h1 b; omega
      · rw [if_neg (fun c => b c.1)] at c
        exact (this.1 c).elim
    refine ⟨on_flatMap _ fun l m => on_flatMap _ fun p hp => on_map _ fun i _ => (entry_on (prods (sub m) (List.mem_filter.1 m).2 hp).1 i).mul_left _,
      on_flatMap _ fun l m => on_flatMap _ fun p hp => on_map _ fun i _ => entry_on (prods (sub m) (List.mem_filter.1 m).2 hp).2 i,
      on_append (on_flatMap _ fun l m => ?_) (on_append (on_flatMap _ fun l m => on_flatMap _ fun p hp => on_map _ fun i _ =>
        (entry_on (prods (sup m) (List.mem_filter.1 m).2 hp).1 i).mul_left _) (on_append (on_flatMap _ fun l m => on_flatMap _ fun e he =>
          on_map _ fun n _ => OnCurve.sum _ fun r _ => (Later.side_curve (side m he (sides e).1) ..).mul_left _)
          (on_map _ fun a ha => last ha ▸ (hl a (by simpa using ha)).2 0))),
      on_append (on_flatMap _ fun l m => ?_) (on_append (on_flatMap _ fun l m => on_flatMap _ fun p hp => on_map _ fun i _ =>
        entry_on (prods (sup m) (List.mem_filter.1 m).2 hp).2 i) (on_append (on_flatMap _ fun l m => on_flatMap _ fun e he =>
          on_map _ fun n _ => OnCurve.sum _ fun r _ => (Later.side_curve (side m he (sides e).2) ..).mul_left _)
          (on_map _ fun _ _ => OnCurve.zero ..))), ?_⟩
    · simp only [starLefts, starless (List.mem_filter.1 m).1]; exact on_nil
    · simp only [starRights, starless (List.mem_filter.1 m).1]; exact on_nil
    · simp only [claimIn, List.sum_append]
      refine ((OnCurve.list_sum _ fun l m => OnCurve.add (OnCurve.list_sum _ fun a ha => ?_) ?_).add
        (OnCurve.list_sum _ fun l m => linear (List.mem_append_right _ m) s hs)).neg
      · obtain ⟨b, e⟩ := Option.ne_none_iff_exists'.1 (placed m)
        have t := (lines (List.mem_append_left _ m)).2
        simp only [TrueLine, e] at t
        split
        · subst s; exact OnCurve.sum _ fun i _ => (entry_on (t.2.1 a ha) i).mul_left _
        · exact .zero ..
      · cases e : l.1.dot with
        | none => exact linear (List.mem_append_left _ m) s hs
        | some u =>
          simp only [Option.elim_some]
          split
          · rename_i c
            have t := sited (List.mem_append_left _ m) c (placed m)
            exact OnCurve.sum _ fun r _ => OnCurve.sum _ fun o _ => (OnCurve.sum _ fun c _ => (plain_on (fun b hb => t.1 _ (by
              rcases List.mem_append.1 hb with c | c
              · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem c))
              · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_left _ c)))) t.2 _).mul_left _).mul_left _
          · exact .zero ..
  · simp only [hw w, Later.sum_lists]
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨l, m, rfl⟩ := List.mem_map.1 hy
    obtain ⟨⟨dt, pt', r⟩, t⟩ := lines m
    have parts : ∑ s ∈ range P.terms.slots.val, partsIn C P v s l =
        ∑ i ∈ range l.1.count.val, rowWeight C l i * (l.1.parts.val.map fun a => entry C l.1 (v.points a.val) i).sum := by
      simp only [partsIn, Later.sum_lists, ← sum_swap]
      refine congrArg _ (List.map_congr_left fun a ha => ?_)
      rw [sum_ite_eq, if_pos (mem_range.2 (hP.nodes _ (pt' a ha).2.2.1).2.2.2.1)]
    rw [sum_add_distrib, parts]
    cases e : l.1.slot with
    | none =>
      simp only [TrueLine, RowOk, e] at t r ⊢
      have nil : l.1.parts.val = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha => rg.ne ((pt' a ha).1.symm.trans r.1)
      simp [nil, ← mul_sum, t.2]
    | some a =>
      simp only [TrueLine, RowOk, e] at t r ⊢
      cases c : l.1.dot with
      | none =>
        simp only [sum_ite_eq, if_pos (mem_range.2 r.1), ← sum_add_distrib]
        refine sum_eq_zero fun i hi => ?_
        have := t.2.2.2 i (mem_range.1 hi)
        rw [c, Option.elim_none, add_zero] at this
        rw [← mul_add, add_comm, this, mul_zero]
      | some u =>
        obtain ⟨-, -, -, cnt, e1, e2, e3, -⟩ := dt u c
        simp only [sum_ite_eq, if_pos (mem_range.2 r.1), e3, List.map_nil, List.sum_nil, mul_zero, sum_const_zero, zero_add, overLanes]
        refine sum_eq_zero fun r hr => sum_eq_zero fun o ho => mul_eq_zero_of_right _ (sum_eq_zero fun b hb => mul_eq_zero_of_right _ ?_)
        have := t.2.2.2 _ (cnt ▸ laneOf_lt (mem_range.1 hr) (mem_range.1 hb) (mem_range.1 ho))
        simpa [row, c, e1, e2, e3, add_comm] using this

theorem checksLater_holds : ChecksLater := ⟨fun _ hP c _ hf _ _ _ _ _ hs ht =>
  ⟨fun e => first_in ringsK ⟨nofun, nofun⟩ hP (okK c hf e) c.1 (weighs_in (by decide) ringsK hP (okK c hf e) c.1 hs ht lanesK),
    fun e => first_in ringsF ⟨nofun, nofun⟩ hP (okF c hf e) c.1 (weighs_in (by decide) ringsF hP (okF c hf e) c.1 hs ht lanesF),
    fun e => first_in ringsP ⟨nofun, nofun⟩ hP (okP c hf e) c.1 (weighs_in (by decide) ringsP hP (okP c hf e) c.1 hs ht lanesP)⟩,
  fun _ => steps_in nodes_K (by decide), steps_in nodes_F (by decide), steps_in fieldP_holds.2.2.1 (by decide)⟩

end Refine.SeedEngine.Batch.Check.Proof
