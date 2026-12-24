import Refine.SeedEngine.Proof.Check.BatchLoops
import Refine.SeedEngine.Proof.Check.Tested
/-! # The claim from the rows -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Checks R} {good : T → Prop} {el : T → R} {al : Bool}
variable {P : Plan} {f : Folds} {x : Mem} {w : List R} {B : check.Big T} {s : store.Store}

theorem mem_smalls {l} (h : l ∈ smalls C P f w) : ∃ k < f.small.val.length, l.1 = line P (order f)[k]! := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
  exact ⟨k, List.mem_range.1 hk, rfl⟩
theorem whole_slot (hf : All.FitsAs C P f al) (ne : C.small ≠ C.whole) (ht : RowsThere P f x) {l} (h : l ∈ wholes C P f w) : slotOf l.1 = 0 := by
  rw [wholes_eq] at h
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
  rcases (whole_facts hf ne ht (List.mem_range.1 hk)).slot with e | ⟨a, e, e'⟩
  · simp only [slotOf, weighed, e.1]; rfl
  · simp only [slotOf, weighed, e]; exact e'
/-- Stars lie in slot 0. -/
theorem stars_slot (hf : All.FitsAs C P f al) (rg : Rings C) (ht : RowsThere P f x) (g : Line × List R → List R)
    (hg : ∀ l, l.1.form.star = none → g l = []) (a : ℕ) :
    ((smalls C P f w).filter (inSlot a)).flatMap g = if a = 0 then (smalls C P f w).flatMap g else [] := by
  have : ∀ l ∈ smalls C P f w, g l = [] ∨ slotOf l.1 = 0 := fun l hl => by
    obtain ⟨k, hk, e⟩ := mem_smalls hl
    exact (em _).imp (hg l) fun c => e ▸ (small_facts hf rg ht hk).2.2.2.2 (e ▸ c)
  generalize smalls C P f w = ls at this
  induction ls with
  | nil => simp
  | cons l ls ih =>
    have ih := ih fun m hm => this m (List.mem_cons_of_mem _ hm)
    have k := inSlot_iff (R := R) a l
    rcases this l List.mem_cons_self with c | c <;> by_cases i : inSlot a l = true <;> by_cases z : a = 0 <;> simp_all
theorem entries_ok (hf : All.FitsAs C P f al) (p0 : 0 < C.pack) (ne : Rings C) (ht : RowsThere P f x) {e : check.Entry}
    (h : view e ∈ entriesTo C P f f.small.val.length) : (HasGroup C P e.left.val e.group.val ∧ HasGroup C P e.right.val e.group.val ∧
      e.weight.val < every C P f) ∧ Factor P f e.left.val ∧ Factor P f e.right.val := by
  obtain ⟨k, hk, h⟩ := List.mem_flatMap.1 h
  obtain ⟨p, hp, h⟩ := List.mem_flatMap.1 h
  obtain ⟨g, hg, h⟩ := List.mem_map.1 h
  have hk := List.mem_range.1 hk
  have hg := List.mem_range.1 hg
  simp only [view, Prod.mk.injEq] at h
  obtain ⟨e1, e2, e3, e4⟩ := h
  have sm := (small_facts hf ne ht hk).1
  have s1 := start_succ (C := C) (P := P) (f := f) (k := k) (by rw [order_length]; omega)
  have s2 := start_le (C := C) (P := P) (f := f) (k + 1)
  have m := formWires_mem hp
  have a := sm.form.1.2.2 _ m.1
  have b := sm.form.1.2.2 _ m.2
  have c : C.pack * g < (line P (order f)[k]!).count.val := by
    have := mul_upto_lt (line P (order f)[k]!).count.val p0
    have := Nat.mul_le_mul_left C.pack (show g + 1 ≤ _ from hg)
    rw [Nat.mul_succ] at this; omega
  have i : (order f)[k]! ∈ nats f.small.val := small_map (f := f) ▸ List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩
  have tk : takes C P (order f)[k]! = upto (line P (order f)[k]!).count.val C.pack := by
    cases c : (line P (order f)[k]!).dot with
    | none => rw [takes, c, Option.elim_none, if_pos sm.ring]
    | some d => rw [((small_facts hf ne ht hk).2.1.dot d c).1.alone.1] at hp; cases hp
  rw [← e1, ← e2, ← e3, ← e4]
  exact ⟨⟨⟨a.1, a.2.1, a.2.2 ▸ c⟩, ⟨b.1, b.2.1, b.2.2 ▸ c⟩, by omega⟩, ⟨_, i, p, hp, .inl rfl⟩, ⟨_, i, p, hp, .inr rfl⟩⟩
theorem folds_of (hf : FoldsOk C P f) (h : f.blocks.val ≠ []) : P.parties.folds = true := by
  have c := hf.counts.2
  by_contra k
  rw [if_neg fun a => k a.1] at c
  exact h c

theorem line_fits (rg : Rings C) {i n : ℕ} (lo : LineOk C P i) (two : (line P i).ring = C.small ∨ (line P i).ring = C.whole)
    (slot : ∀ s ∈ (line P i).slot, s.val < n) (parts : ∀ a ∈ (line P i).parts.val, (node P a.val).slot.val < n)
    (none : (line P i).slot = none → n ≤ P.terms.slots.val) : All.LineFits C P n (line P i) := by
  obtain ⟨d, p, o⟩ := lo
  refine ⟨fun c e => ?_, fun a e => ⟨(p a e).1, (p a e).2.2, parts a e⟩, ?_⟩
  · obtain ⟨r, ⟨k1, k2, k3, k4, k5⟩, k6, k7, k8⟩ := d c e
    refine ⟨r, k1, ⟨k2, ?_, k7⟩, k4, k8, fun a ha => ?_⟩
    · rcases k1 with z | z <;> rw [z] at k3
      exacts [rg.pack.1 (r ▸ z) ▸ (by simpa using k3), rg.pack.2 (r ▸ z) ▸ (by simpa using k3)]
    · rcases List.mem_pair.1 ha with rfl | rfl
      exacts [⟨_, ⟨k5.1, k5.2.1, rfl⟩, k5.2.2⟩, ⟨_, ⟨k6.1, k6.2.1, rfl⟩, k6.2.2⟩]
  · unfold RowOk at o
    split <;> rename_i e <;> rw [e] at o
    · obtain ⟨o1, o0, o2, o3⟩ := o
      refine ⟨slot _ e, fun k => o0 (k.imp_right fun k => ?_), o2, o3⟩
      by_contra c
      exact k (no_star o2 (fun n z => two.elim (fun r => (rg.narrow n).1 (r.symm.trans z)) fun r => (rg.narrow n).2 (r.symm.trans z))
        (fun z => c (.inl z)) fun z => c (.inr z))
    · obtain ⟨o1, o2, o3, o4, o5, o6, a, ha, w⟩ := o
      exact ⟨o1, o2, o3, o4, o5, o6, a, ha, _, w, none e⟩
theorem _root_.Refine.SeedEngine.Batch.Check.FoldsOk.fits' (hf : FoldsOk C P f) (hP : Regular P) (rg : Rings C)
    (h1 : f.blocks.val ≠ [] → f.further.val = []) : All.Fits C P f where
  small _ := small_mem hf
  whole _ := whole_mem hf
  lines i m := by
    have n1 := hf.further.1
    have n2 : C.whole ≠ .Six → C.whole ≠ .Large6 → f.further.val.length + 1 = P.terms.slots.val := hf.further.2 (List.ne_nil_of_mem m)
    have two : (line P i).ring = C.small ∨ (line P i).ring = C.whole :=
      (List.mem_append.1 m).imp (fun k => (small_mem hf k).2) fun k => (whole_mem hf k).2
    refine line_fits (n := 1 + f.further.val.length) rg (hf.lines i m) two (fun s e => ?_) (fun a e => ?_) fun _ => by omega
    · have o := (hf.lines i m).2.2
      rw [RowOk, show (line P i).slot = some s from e] at o
      obtain ⟨o1, o0, -⟩ := o
      by_cases six : C.whole = .Six
      · have := o0 (two.symm.imp_right fun r => .inl (r.trans (rg.six six))); omega
      by_cases big : C.whole = .Large6
      · have := o0 (two.symm.imp_right fun r => .inr (r.trans (rg.large.2 big))); omega
      · have := n2 six big; omega
    · obtain ⟨r, l, w⟩ := (hf.lines i m).2.1 a e
      have := (hP.nodes _ w.1).2.2.2.1
      have := n2 (fun z => by rcases l with l | l | l <;> cases l.symm.trans (r.trans (rg.six z)))
        fun z => by rcases l with l | l | l <;> cases l.symm.trans (r.trans (rg.large.2 z))
      omega
  size := hf.size
  places := hf.places hP
  bare := nofun
  one b _ := h1 b
theorem _root_.Refine.SeedEngine.Batch.Check.FoldsOk.fits (hf : FoldsOk C P f) (hP : Regular P) (rg : Rings C)
    (h1 : P.parties.folds = true → P.terms.slots.val = 1) : All.Fits C P f := hf.fits' hP rg fun b => by
  have := h1 (folds_of hf b)
  have := hf.further.1
  exact List.eq_nil_of_length_eq_zero (by omega)
theorem small_all (rg : Rings C) (ln : Lanes C) (hf : All.FitsAs C P f al) (hs : Stands P s x) (ht : RowsThere P f x) :
    ∀ l ∈ smalls C P f w, l.1.slot ≠ none ∧ l.1.ring = C.small ∧
      (∀ p ∈ l.1.form.products.val, (C.lanes (x.points p.1.val)).length ≤ l.1.count.val) ∧ (l.1.dot ≠ none → l.1.form.products.val = []) := by
  intro l hl
  obtain ⟨k, hk, e⟩ := mem_smalls hl
  obtain ⟨a, c, b, -⟩ := small_facts hf rg ht hk
  rw [← e] at a b c
  refine ⟨b, a.ring, fun p hp => ?_, fun d => ?_⟩
  · have i := a.form.1.2.2 _ (formWires_mem hp).1
    have v := hs.point i.1
    rw [i.2.1, i.2.2] at v
    exact (ln _ _ _ _ _ v).1
  · obtain ⟨d, e⟩ := Option.ne_none_iff_exists'.1 d
    exact (c.dot d e).1.alone.1

/-- What the cells hold before the dots that wait. -/
def cells (C : Checks R) (P : Plan) (f : Folds) (x : Mem) (w : List R) (folded alone : Bool) (s : ℕ) : R :=
  ((smalls C P f w).map fun l => (if cellOf alone l.1 = s then own C x folded l else 0) + partsIn C P x s l).sum +
    ((wholes C P f w).map (linearIn C x s)).sum
/-- What batch builds. -/
structure Raw (C : Checks R) (good : T → Prop) (el : T → R) (P : Plan) (f : Folds) (x : Mem) (alone : Bool) (c : check.Side T) (w : List R) : Prop where
  wl : w.length = every C P f
  hw : Are good el c.groups.weights.val w
  he : c.groups.entries.val.map view = if f.blocks.val ≠ [] then entriesTo C P f f.small.val.length else []
  hz : c.groups.size.val = upto c.groups.entries.val.length 8
  h0 : c.first.val = []
  hx : Are good el c.x.val ((smalls C P f w).flatMap (starLefts C x.points) ++ (wholes C P f w).flatMap (lefts C x.points) ++
    (if f.blocks.val ≠ [] then smalls C P f w else []).flatMap (dotLefts C x.points) ++
    f.last.toList.map fun a => (C.values (x.points a.1.val)).getD 0 0)
  hy : Are good el c.y.val ((smalls C P f w).flatMap (starRights C x.points) ++ (wholes C P f w).flatMap (rights C x.points) ++
    (if f.blocks.val ≠ [] then smalls C P f w else []).flatMap (dotRights C x.points) ++ f.last.toList.map fun _ => 0)
  lx : c.x.val.length ≤ singles C P f + 1
  ly : c.x.val.length = c.y.val.length
  ez : Is good el c.z (-(cells C P f x w (decide (f.blocks.val ≠ [])) alone 0 +
    ((if f.blocks.val ≠ [] then smalls C P f w else []).map (dotPlain C x)).sum))
  eo : Are good el c.others.val ((List.range' 1 f.further.val.length).map (cells C P f x w (decide (f.blocks.val ≠ [])) alone))

/-- The state that batch builds holds the claims of the slots. -/
theorem sides_of (h : BigLaws C good el B) (hf : All.Fits C P f) (hs : Stands P s x) (ht : RowsThere P f x) {c : check.Side T}
    (raw : Raw C good el P f x false c w) :
    Sides C P f good el 0 c ⟨fun now => claimIn C P f x w 0 (if f.blocks.val = [] then x.points else now),
      (List.range' 1 f.further.val.length).map fun s => claimIn C P f x w s x.points⟩ := by
  obtain ⟨wl, hw, he, hz, h0, hx, hy, lx, ly, ez, eo⟩ := raw
  rw [show ∀ b, cells C P f x w b false = summed C P f x w b from fun _ => rfl] at ez eo
  obtain ⟨-, p0, p1, ne⟩ := h.pack
  have cs := costs_lt hf p0
  have hc := cap_eq
  have sl := stars_slot (w := w) hf h.rings ht (starLefts C x.points) fun l e => by simp [starLefts, e]
  have sr := stars_slot (w := w) hf h.rings ht (starRights C x.points) fun l e => by simp [starRights, e]
  have all := small_all (w := w) h.rings h.lanes hf hs ht
  have w0 : (wholes C P f w).filter (inSlot 0) = wholes C P f w :=
    List.filter_eq_self.2 fun l hl => (inSlot_iff _ _).2 (whole_slot hf ne ht hl)
  have le : c.groups.entries.val.length = if f.blocks.val = [] then 0 else groups C P f := by
    have := congrArg List.length he
    rw [List.length_map] at this
    rw [this]
    by_cases b : f.blocks.val = []
    · simp [b]
    · rw [if_pos b, if_neg b, entriesTo_length hf le_rfl, groups_eq h.grouping]
  have le' : c.groups.entries.val.length ≤ groups C P f := by rw [le]; split <;> omega
  have ok : ∀ e ∈ c.groups.entries.val, view e ∈ entriesTo C P f f.small.val.length := fun e m => by
    have := List.mem_map_of_mem (f := view) m
    rw [he] at this
    split at this
    · exact this
    · simp at this
  refine ⟨?_, ⟨ly, ?_⟩, ⟨⟨hw.1, ⟨hz, by omega⟩, fun e m => ?_⟩, ?_, fun e m => (entries_ok hf p0 h.rings ht (ok e m)).2⟩, by simp [h0], ?_, fun now => ?_⟩
  · simp only [List.cons_append, List.mem_cons, List.mem_append, h0, List.not_mem_nil, or_false]
    rintro a (rfl | (m | m) | m)
    exacts [ez.1, hx.1 a m, hy.1 a m, eo.1 a m]
  · have := Nat.mul_le_mul p1 le'
    omega
  · rw [hw.length, wl]; exact (entries_ok hf p0 h.rings ht (ok e m)).1
  · rw [le]; by_cases b : f.blocks.val = [] <;> simp [Waits, b]
  · refine ⟨?_, by simp⟩
    rw [eo.2, List.map_map]
    by_cases b : f.blocks.val = []
    · refine List.map_congr_left fun a ha => ?_
      have n : (wholes C P f w).filter (inSlot a) = [] := List.filter_eq_nil_iff.2 fun l hl m => by
        have := (inSlot_iff _ _).1 m
        rw [whole_slot hf ne ht hl] at this
        have := (List.mem_range'_1.1 ha).1
        omega
      rw [Function.comp, claim_error p0 all]
      simp [n, dot, b, sl, show a ≠ 0 by have := (List.mem_range'_1.1 ha).1; omega]
    · rw [hf.one b rfl]; rfl
  · have l := hf.places.last
    by_cases b : f.blocks.val = []
    · have e : f.last = none := by
        cases m : f.last with
        | none => rfl
        | some _ => rw [m] at l; exact absurd b l.1
      simp only [b, if_true, ne_eq, not_true, decide_false, if_false, e, Option.toList_none, List.map_nil, List.flatMap_nil, List.append_nil,
        List.sum_nil, add_zero] at ez hx hy ⊢
      rw [claim_error p0 all, ez.2, hx.2, hy.2]
      simp only [w0, sub_neg_eq_add, sl, sr, if_true]
    · have z0 : ∀ l ∈ smalls C P f w, slotOf l.1 = 0 := fun l hl => by
        obtain ⟨k, hk, e⟩ := mem_smalls hl
        have := (small_facts hf h.rings ht hk).2.2.2.1
        rw [hf.one b rfl] at this
        rw [e]; simpa [cellOf] using this
      have s0 : (smalls C P f w).filter (inSlot 0) = smalls C P f w := List.filter_eq_self.2 fun l hl => (inSlot_iff _ _).2 (z0 l hl)
      have ll := lanes_eq hf p0 (by rw [he, if_pos b]) hw.2 now
      simp only [b, if_false, ne_eq, not_false_eq_true, decide_true, h0, if_true] at ez hx hy ⊢
      refine ⟨fun e => ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have a := hx.length
        cases m : f.last with
        | none => rw [m] at l; exact b l
        | some m' => rw [e, m] at a; simp at a
      · rw [hx.2]; simp only [claimIn, w0, s0, List.append_assoc]
      · rw [hy.2]; simp only [claimIn, w0, s0, List.append_assoc]
      · rw [claim_z fun l hl => ⟨(all l hl).1, z0 l hl⟩, ez.2]
      · rw [ll.1]; simp only [claimIn, s0]
      · rw [ll.2]; simp only [claimIn, s0]

/-- The state that batch builds for the lines of one slot holds the claim of this slot. -/
theorem sides_alone (h : BigLaws C good el B) (hf : All.FitsAs C P f true) (hs : Stands P s x) (ht : RowsThere P f x)
    (b : f.blocks.val ≠ []) (f1 : f.further.val.length = 1) {a : ℕ} (here : ∀ i ∈ order f, slotOf (line P i) = a) {c : check.Side T}
    (raw : Raw C good el P f x true c w) : Sides C P f good el 0 c ⟨fun now => claimIn C P f x w a now, [⟨[], [], [], [], 0⟩]⟩ := by
  obtain ⟨wl, hw, he, hz, h0, hx, hy, lx, ly, ez, eo⟩ := raw
  obtain ⟨-, p0, p1, ne⟩ := h.pack
  have cs := costs_lt hf p0
  have hc := cap_eq
  have all := small_all (w := w) h.rings h.lanes hf hs ht
  have sm : ∀ l ∈ smalls C P f w, slotOf l.1 = a ∧ l.1.parts.val = [] := fun l hl => by
    obtain ⟨k, hk, e⟩ := mem_smalls hl
    have m := order_mem (f := f) (k := k) (by rw [order_length]; omega)
    exact e ▸ ⟨here _ m, (hf.bare rfl _ m).1⟩
  have wh : ∀ l ∈ wholes C P f w, slotOf l.1 = a ∧ slotOf l.1 = 0 ∧ l.1.slot ≠ none := fun l hl => by
    have z := whole_slot hf ne ht hl
    rw [wholes_eq] at hl
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
    have m := order_mem (f := f) (k := f.small.val.length + k) (by rw [order_length]; have := List.mem_range.1 hk; omega)
    exact ⟨here _ m, z, (hf.bare rfl _ m).2⟩
  have s0 : (smalls C P f w).filter (inSlot a) = smalls C P f w := List.filter_eq_self.2 fun l hl => (inSlot_iff _ _).2 (sm l hl).1
  have w0 : (wholes C P f w).filter (inSlot a) = wholes C P f w := List.filter_eq_self.2 fun l hl => (inSlot_iff _ _).2 (wh l hl).1
  simp only [b, ne_eq, not_false_eq_true, decide_true, if_true] at he ez hx hy eo
  have le : c.groups.entries.val.length = groups C P f := by
    have := congrArg List.length he
    rwa [List.length_map, entriesTo_length hf le_rfl, ← groups_eq h.grouping] at this
  have ok : ∀ e ∈ c.groups.entries.val, view e ∈ entriesTo C P f f.small.val.length := fun e m => he ▸ List.mem_map_of_mem (f := view) m
  refine ⟨?_, ⟨ly, ?_⟩, ⟨⟨hw.1, ⟨hz, by omega⟩, fun e m => ?_⟩, by simp [le, Waits, b], fun e m => (entries_ok hf p0 h.rings ht (ok e m)).2⟩,
    by simp [h0], ⟨?_, by simp [f1]⟩, fun now => ?_⟩
  · simp only [List.cons_append, List.mem_cons, List.mem_append, h0, List.not_mem_nil, or_false]
    rintro a (rfl | (m | m) | m)
    exacts [ez.1, hx.1 a m, hy.1 a m, eo.1 a m]
  · have := Nat.mul_le_mul p1 le.le
    omega
  · rw [hw.length, wl]; exact (entries_ok hf p0 h.rings ht (ok e m)).1
  · have z : cells C P f x w true true 1 = 0 := by
      rw [cells, List.sum_eq_zero, List.sum_eq_zero, add_zero] <;> intro y hy <;> obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hy
      · obtain ⟨u, eu⟩ := Option.ne_none_iff_exists'.1 (wh l hl).2.2
        have := (wh l hl).2.1
        simp only [slotOf, eu, Option.elim_some] at this
        simp [linearIn, eu, this]
      · simp [cellOf, partsIn, (sm l hl).2]
    rw [eo.2, f1]
    simp [z, Parts.error, Parts.size, Parts.near, Parts.far, upto, Triple.error, SeedEngine.inner, Parts.laid]
  · have l := hf.places.last
    have ll := lanes_eq hf p0 he hw.2 now
    simp only [b, if_false, h0, if_true]
    refine ⟨fun e => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have a := hx.length
      cases m : f.last with
      | none => rw [m] at l; exact b l
      | some m' => rw [e, m] at a; simp at a
    · rw [hx.2]; simp only [claimIn, w0, s0, List.append_assoc]
    · rw [hy.2]; simp only [claimIn, w0, s0, List.append_assoc]
    · rw [ez.2]
      simp only [claimIn, cells, List.sum_append]
      rw [List.map_congr_left (l := smalls C P f w) (f := smallIn C P x a) (g := fun l => own C x true l + dotPlain C x l) fun l hl => by
          rw [small_linear (all l hl).1 a]; simp [(sm l hl).1, partsIn, (sm l hl).2],
        List.map_congr_left (l := wholes C P f w) (f := linearIn C x a) (g := linearIn C x 0) fun l hl => by rw [← (wh l hl).1, (wh l hl).2.1],
        List.map_congr_left (l := smalls C P f w) (f := fun l => (if cellOf true l.1 = 0 then own C x true l else 0) + partsIn C P x 0 l)
          (g := own C x true) fun l hl => by simp [cellOf, partsIn, (sm l hl).2], List.sum_map_add]
      ring
    · rw [ll.1]; simp only [claimIn, s0]
    · rw [ll.2]; simp only [claimIn, s0]

theorem batch_raw (W : Words64) (h : BigLaws C good el B) (hP : All.Base P) (hf : All.FitsAs C P f al) (ha : f.alone = al) (hs : Stands P s x)
    (ht : RowsThere P f x) {st t i j} (g : Gives st t i) (ew : C.draw t ((order f).map (takes C P)).sum i = some (w, j)) (without : U64) :
    check.Side.batch B P f s st without ⦃ c st' => Raw C good el P f x al c w ∧ Gives st' t j ⦄ := by
  have um := umax W
  have hc := cap_eq
  have cs := costs_lt hf h.pack.2.1
  have fl := hf.places.lengths
  obtain ⟨z, ez, hz⟩ := h.whole.zero
  unfold check.Side.batch
  refine spec_bind (weights_spec W h hf g ew without) ?_
  rintro ⟨⟨ws, ss⟩, st'⟩ ⟨wl, hw, hss, g'⟩
  have hd : Drawn C good el P f w ws ss := ⟨wl, hw, hss⟩
  simp only [uncurry_apply_pair, ez, bind_tc_ok]
  step as ⟨b, eb⟩
  have eb' : (decide ¬ b = true) = decide (f.blocks.val ≠ []) := by rw [eb]; cases f.blocks.val <;> simp
  step as ⟨n, en⟩
  have en' : n.val = 1 + f.further.val.length := by simpa using en
  step with fromElem_spec _ z (h.whole.clone z) n as ⟨s0, e0⟩
  have a0 : Tally good el s0.val (1 + f.further.val.length) fun _ => 0 := by
    have a := are_replicate hz n.val
    rw [← e0] at a
    exact ⟨by rw [e0, List.length_replicate, en'], a.1, fun k hk => by rw [a.2]; simp [List.getD_eq_getElem?_getD, en', hk]⟩
  rw [ha]
  refine spec_bind (loop0_spec W h hP hf hs ht hd _ s0 a0) ?_
  rintro ⟨P1, es, s1, wh⟩ ⟨e1, he, a1, ewh⟩
  obtain rfl : P = P1 := e1.symm
  refine spec_bind (loop1_spec W h hf wh ewh) ?_
  rintro ⟨P2, wh'⟩ e2
  obtain rfl : P = P2 := e2.symm
  refine spec_bind (loop2_spec h hP hf hs ht hd _ _ rfl rfl) ?_
  rintro ⟨P4, u0, v0⟩ ⟨e4, hu0, hv0, lu0, lv0⟩
  obtain rfl : P = P4 := e4.symm
  refine spec_bind (loop3_spec W h hf hs ht hd s1 u0 v0 a1 hu0 hv0 lu0 lv0) ?_
  rintro ⟨P3, s2, u, v⟩ ⟨e3, a2, hu, hv, lu, lv⟩
  obtain rfl : P = P3 := e3.symm
  refine spec_bind (loop4_spec h hP hf hs ht hd _ s2 u v a2 hu hv lu lv) ?_
  clear a2 hu hv lu lv
  rintro ⟨s2, u, v⟩ ⟨a2, hu, hv, lu, lv⟩
  dsimp only at he a2 hu hv lu lv
  rw [eb'] at a2 hu hv he
  simp only [decide_eq_true_eq] at a2 hu hv he
  simp only [uncurry_apply_pair]
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec T × alloc.vec.Vec T =>
    Are good el r.1.val ((smalls C P f w).flatMap (starLefts C x.points) ++ (wholes C P f w).flatMap (lefts C x.points) ++
      (if f.blocks.val ≠ [] then smalls C P f w else []).flatMap (dotLefts C x.points) ++ f.last.toList.map fun a => (C.values (x.points a.1.val)).getD 0 0) ∧
    Are good el r.2.val ((smalls C P f w).flatMap (starRights C x.points) ++ (wholes C P f w).flatMap (rights C x.points) ++
      (if f.blocks.val ≠ [] then smalls C P f w else []).flatMap (dotRights C x.points) ++ f.last.toList.map fun _ => 0) ∧
    r.1.val.length ≤ singles C P f + 1 ∧ r.1.val.length = r.2.val.length) ?_ ?_
  · have l := hf.places.last
    have t := ht.2.1
    cases m : f.last with
    | none => exact (spec_ok _).2 ⟨by simpa using hu, by simpa using hv, by dsimp only; omega, lv⟩
    | some a =>
      obtain ⟨a, p⟩ := a
      rw [m] at l t
      simp only [uncurry_apply_pair]
      step with last_mask
      step as ⟨o, eo⟩
      simp only [eo, Bool.false_eq_true, if_false]
      step with point_is hs a l.2.1.1 as ⟨d, ed⟩
      rw [l.2.1.2.1, l.2.1.2.2] at ed
      step with h.whole.of _ _ _ _ _ ed (t _ rfl) as ⟨q, q1, q2⟩
      step with slice_is q1 0#usize (by simp [q2]) as ⟨y, hy⟩
      step as ⟨u', eu⟩
      step as ⟨v', ev⟩
      rw [eu, ev]
      exact ⟨hu.push hy, hv.push hz, by simpa using lu, by simp [lv]⟩
  rintro ⟨u', v'⟩ ⟨hu', hv', lu', lv'⟩
  have l2 := a2.1
  simp only [uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
  step with vec_is (are_self (el := el) a2.2.1) 0#usize (by simp [l2]) as ⟨y, hy⟩
  step with h.whole.minus' hz hy as ⟨z', hz'⟩
  step as ⟨o, eo, _⟩
  step with toVec_spec _ h.whole.clone o as ⟨o', eo'⟩
  step with h.whole.wipe_vec s2
  step as ⟨k, ek⟩
  refine ⟨⟨wl, hw, he, by simpa [upto] using ek, rfl, hu', hv', lu', lv', ?_, ?_⟩, g'⟩
  · have e := a2.2.2 0 (by omega)
    exact ⟨hz'.1, hz'.2.trans (by rw [zero_sub, e]; rfl)⟩
  · have a := (are_self (el := el) a2.2.1).drop 1
    rw [eo', eo]
    refine ⟨a.1, a.2.trans (ext_getD (by simp [l2]) fun k hk => ?_)⟩
    have hk : k < f.further.val.length := by simp [l2] at hk; omega
    rw [getD_drop, a2.2.2 _ (by omega), List.range'_eq_map_range, List.map_map, getD_range_map, if_pos hk]
    exact (congrArg _ (if_neg (show ¬ 0 = 1 + k by omega))).trans (add_zero _)
theorem batch_of (W : Words64) (h : BigLaws C good el B) (hP : All.Base P) (hf : All.Fits C P f) (ha : f.alone = false) (hs : Stands P s x)
    (ht : RowsThere P f x) {st t i σ j} (g : Gives st t i) (e : Side.batch C P f x t i = some (σ, j)) (without : U64) :
    check.Side.batch B P f s st without ⦃ c st' => Sides C P f good el 0 c σ ∧ Gives st' t j ⦄ := by
  obtain ⟨⟨w, j'⟩, ew, e⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  exact spec_mono (batch_raw W h hP hf ha hs ht g ew without) fun _ k => ⟨sides_of h hf hs ht k.1, k.2⟩
theorem batch_spec (W : Words64) {B : check.Big T} (h : BigLaws C good el B) {P : Plan} (hP : Plain P) {f : Folds} (hf : FoldsOk C P f)
    (h1 : P.parties.folds = true → P.terms.slots.val = 1) (ha : f.alone = false) {s x} (hs : Stands P s x) (ht : RowsThere P f x) {st t i σ j} (g : Gives st t i)
    (e : Side.batch C P f x t i = some (σ, j)) (without : U64) :
    check.Side.batch B P f s st without ⦃ c st' => Sides C P f good el 0 c σ ∧ Gives st' t j ⦄ :=
  batch_of W h hP.base (hf.fits hP h.rings h1) ha hs ht g e without

end Refine.SeedEngine.Batch.Check.Proof
