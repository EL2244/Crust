import Refine.SeedEngineFirm.Proof.Dispute.Sums
import Refine.SeedEngine.Proof.Digits
/-! # The lanes that a sum of bits has still to read -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}

open alloc.collections.btree.set (BTreeSet)
/-- A set of lanes as the code holds it. -/
abbrev Open := BTreeSet (Usize × Usize) Global
def pr2 (a : Usize × Usize) : ℕ × ℕ := (a.1.val, a.2.val)
def openLanes (s : Open) : List (ℕ × ℕ) := s.items.map pr2
def Below (a c : ℕ × ℕ) : Prop := a.1 < c.1 ∨ a.1 = c.1 ∧ a.2 < c.2
def Rising (s : Open) : Prop := (openLanes s).Pairwise Below
theorem Below.trans {a c e} (h : Below a c) (h' : Below c e) : Below a e := by unfold Below at *; omega
/-- s' is s with the lanes m put in or taken out, one after another. -/
def Toggles (s : Open) (m : List (ℕ × ℕ)) (s' : Open) : Prop := Rising s' ∧ (∀ a ∈ openLanes s', a ∈ openLanes s ∨ a ∈ m) ∧
  ∀ F : ℕ × ℕ → ZMod 2, ((openLanes s').map F).sum = ((openLanes s).map F).sum + (m.map F).sum
theorem Toggles.nil {s} (h : Rising s) : Toggles s [] s := ⟨h, fun _ h => .inl h, by simp⟩
theorem Toggles.trans {s m s' m' s''} (h : Toggles s m s') (h' : Toggles s' m' s'') : Toggles s (m ++ m') s'' :=
  ⟨h'.1, fun a ha => by have := h.2.1 a; have := h'.2.1 a ha; simp only [List.mem_append]; tauto,
    fun F => by rw [h'.2.2, h.2.2, List.map_append, List.sum_append, add_assoc]⟩

theorem cmp_eq (x y : Usize × Usize) : (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize).cmp x y =
    ok (if Below (pr2 x) (pr2 y) then .lt else if x = y then .eq else .gt) := by
  obtain ⟨a, c⟩ := x
  obtain ⟨e, f⟩ := y
  simp only [Pair.Insts.CoreCmpOrd.cmp, liftFun2, bind_tc_ok, Below, pr2, Prod.mk.injEq, UScalar.eq_equiv, Nat.compare_eq_ite_lt]
  by_cases h1 : a.val < e.val
  · simp [h1]
  by_cases h2 : e.val < a.val
  · simp [h1, h2, h2.ne']
  have h3 : a.val = e.val := by omega
  by_cases h4 : c.val < f.val
  · simp [h3, h4]
  by_cases h5 : f.val < c.val
  · simp [h3, h4, h5, h5.ne']
  · simp [h3, show c.val = f.val by omega]
theorem split_spec (x : Usize × Usize) (cmp) (hc : ∀ y, cmp y = ok (if Below (pr2 x) (pr2 y) then .lt else if x = y then .eq else .gt)) :
    ∀ l : List (Usize × Usize), (l.map pr2).Pairwise Below → ∃ a y c, alloc.collections.btree.set.split cmp l = ok (a, y, c) ∧
      l = a ++ y.toList ++ c ∧ (y = none ∨ y = some x) ∧ (∀ e ∈ a, Below (pr2 e) (pr2 x)) ∧ ∀ e ∈ c, Below (pr2 x) (pr2 e)
  | [], _ => ⟨[], none, [], rfl, rfl, .inl rfl, by simp, by simp⟩
  | e :: l, h => by
    rw [List.map_cons, List.pairwise_cons] at h
    unfold alloc.collections.btree.set.split
    rw [hc, bind_tc_ok]
    by_cases h1 : Below (pr2 x) (pr2 e)
    · refine ⟨[], none, e :: l, by simp [h1], rfl, .inl rfl, by simp, fun f hf => ?_⟩
      rcases List.mem_cons.1 hf with rfl | hf
      exacts [h1, h1.trans (h.1 _ (List.mem_map_of_mem hf))]
    by_cases h2 : x = e
    · subst h2
      exact ⟨[], some x, l, by simp [h1], rfl, .inr rfl, by simp, fun f hf => h.1 _ (List.mem_map_of_mem hf)⟩
    obtain ⟨a, y, c, e1, e2, e3, e4, e5⟩ := split_spec x cmp hc l h.2
    refine ⟨e :: a, y, c, by simp [h1, h2, e1], by simp [e2], e3, fun f hf => ?_, e5⟩
    rcases List.mem_cons.1 hf with rfl | hf
    · have : pr2 x ≠ pr2 f := fun k => h2 (Prod.ext (UScalar.eq_of_val_eq (congrArg Prod.fst k)) (UScalar.eq_of_val_eq (congrArg Prod.snd k)))
      have : ¬ ((pr2 x).1 = (pr2 f).1 ∧ (pr2 x).2 = (pr2 f).2) := fun k => this (Prod.ext k.1 k.2)
      unfold Below at *; omega
    · exact e4 f hf
theorem two_zero (x : ZMod 2) : x + x = 0 := CharTwo.add_self_eq_zero x
theorem toggle_spec {s : Open} (h : Rising s) (w : Wire) (i : Usize) : sums.toggle s w i ⦃ r => Toggles s [(w.val, i.val)] r ⦄ := by
  obtain ⟨a, y, c, e1, e2, e3, e4, e5⟩ := split_spec (w, i) (fun x => do
    let x ← (core.borrow.Borrow.Blanket (Usize × Usize)).borrow x
    (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize).cmp (w, i) x)
    (fun y => by simp only [core.borrow.Borrow.Blanket.borrow, bind_tc_ok]; exact cmp_eq _ _) s.items h
  have r0 : Rising ⟨a ++ c⟩ := h.sublist (by rw [openLanes, openLanes, e2]; exact ((List.sublist_append_left ..).append_right _).map _)
  unfold sums.toggle BTreeSet.remove BTreeSet.at
  simp only [e1, bind_tc_ok, uncurry_apply_pair]
  rcases e3 with rfl | rfl
  · obtain ⟨a', y', c', f1, f2, f3, f4, f5⟩ := split_spec (w, i) _ (cmp_eq _) (a ++ c) r0
    have y0 : y' = none := f3.resolve_right fun k => by
      subst k
      rcases List.mem_append.1 (show (w, i) ∈ a ++ c by simp [f2]) with k | k
      exacts [by simpa [Below] using e4 _ k, by simpa [Below] using e5 _ k]
    subst y0
    have e : s.items = a' ++ c' := by simpa [f2] using e2
    simp only [BTreeSet.insert, f1, bind_tc_ok, uncurry_apply_pair, Option.isSome_none, Bool.false_eq_true, if_false]
    refine (spec_ok _).2 ⟨?_, by simp +contextual [openLanes, e, pr2, or_imp], fun F => by simp [openLanes, e, pr2]; ring⟩
    simp only [Rising, openLanes, e, List.map_append, List.pairwise_append, List.map_cons, List.pairwise_cons, List.mem_cons, List.mem_map,
      Option.getD_none] at h ⊢
    refine ⟨h.1, ⟨?_, h.2.1⟩, ?_⟩
    · rintro _ ⟨f, hf, rfl⟩; exact f5 f hf
    · rintro _ ⟨f, hf, rfl⟩ _ (rfl | hg)
      exacts [f4 f hf, h.2.2 _ ⟨f, hf, rfl⟩ _ hg]
  · simp only [Option.isSome_some, if_true]
    refine (spec_ok _).2 ⟨r0, by simp +contextual [openLanes, e2, or_imp], fun F => ?_⟩
    simp only [openLanes, e2, List.map_append, List.sum_append, Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pr2]
    linear_combination (-1) * two_zero (F (w.val, i.val))
theorem toggle_all_spec {s : Open} (h : Rising s) (l : Slice Wire) (i : Usize) :
    sums.toggle_all s l i ⦃ r => Toggles s (l.val.map (·.val, i.val)) r ⦄ := by
  unfold sums.toggle_all sums.toggle_all_loop
  refine list_loop l.val _ (fun m x => Toggles s (m.map (·.val, i.val)) x) _ _ _ (by simp) (.nil h) ?_ ?_
  · intro k it it' x hk e hx _
    simp only [sums.toggle_all_loop.body, e, bind_tc_ok]
    refine spec_bind (Slice.index_usize_spec l k hk) fun w ew => spec_bind (toggle_spec hx.1 w i) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.map_append, ← ew]; exact hx.trans hr
  · intro it it' x e hx
    simp only [sums.toggle_all_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩
/-- The search for lane i in the lanes pre that have passed. -/
def Sought (s : Open) (i : ℕ) (pre : List (ℕ × ℕ)) (x : Open × Usize) : Prop :=
  Toggles s pre[i]?.toList x.1 ∧ x.2.val = if i < pre.length then Usize.max else i - pre.length
theorem max_val : core.num.Usize.MAX.val = Usize.max := by scalar_tac
theorem Sought.hit {s i pre x left x'} {w a n : ℕ} (h : Sought s i pre (x, left)) (hn : n < Usize.max) (c : left.val < n)
    (m : Toggles x [(w, a + left.val)] x') : Sought s i (pre ++ (List.range' a n).map (w, ·)) (x', core.num.Usize.MAX) := by
  obtain ⟨h1, h2⟩ := h
  dsimp only at h1 h2
  have k : ¬ i < pre.length := fun k => by rw [if_pos k] at h2; omega
  rw [if_neg k] at h2
  rw [List.getElem?_eq_none (by omega)] at h1
  refine ⟨?_, by rw [max_val, if_pos (by simp; omega)]⟩
  rw [List.getElem?_append_right (by omega), ← h2, List.getElem?_eq_getElem (by simpa using c)]
  simpa using h1.trans m
theorem Sought.past {s i pre x left} {w a n : ℕ} (h : Sought s i pre (x, left)) (hi : i < Usize.max) (c : left = core.num.Usize.MAX) :
    Sought s i (pre ++ (List.range' a n).map (w, ·)) (x, left) := by
  obtain ⟨h1, h2⟩ := h
  dsimp only at h1 h2
  rw [c, max_val] at h2
  have k : i < pre.length := by by_contra k; rw [if_neg k] at h2; omega
  exact ⟨by rwa [List.getElem?_append_left k], by rw [c, max_val, if_pos (by simp; omega)]⟩
theorem Sought.miss {s i pre x left left'} {w a n : ℕ} (h : Sought s i pre (x, left)) (c : n ≤ left.val) (c' : left ≠ core.num.Usize.MAX)
    (e : left'.val = left.val - n) : Sought s i (pre ++ (List.range' a n).map (w, ·)) (x, left') := by
  obtain ⟨h1, h2⟩ := h
  dsimp only at h1 h2
  have k : ¬ i < pre.length := fun k => c' (UScalar.eq_of_val_eq (by rw [h2, if_pos k, max_val]))
  rw [if_neg k] at h2
  rw [List.getElem?_eq_none (by omega)] at h1
  exact ⟨by rwa [List.getElem?_eq_none (by simp; omega)], by rw [e, if_neg (by simp; omega)]; simp; omega⟩
theorem toggle_part_spec {s : Open} (h : Rising s) (l : Slice (Wire × Usize × Usize)) (i : Usize) (hi : i.val < Usize.max)
    (hl : ∀ a ∈ l.val, a.2.1.val + a.2.2.val < Usize.max) : sums.toggle_part s l i ⦃ r =>
      Toggles s (l.val.flatMap fun a => (List.range' a.2.1.val a.2.2.val).map (a.1.val, ·))[i.val]?.toList r ⦄ := by
  unfold sums.toggle_part sums.toggle_part_loop
  refine list_loop l.val _ (fun m x => Sought s i.val (m.flatMap fun a => (List.range' a.2.1.val a.2.2.val).map (a.1.val, ·)) x) _ _ _ (by simp)
    ⟨.nil h, by simp⟩ ?_ ?_
  · rintro k it it' ⟨x, left⟩ hk e hx _
    have := hl _ (List.getElem_mem hk)
    obtain ⟨_, ek, rfl⟩ := spec_imp_exists (Slice.index_usize_spec l k hk)
    simp only [sums.toggle_part_loop.body, e, bind_tc_ok, uncurry_apply_pair, ek, List.flatMap_append, List.flatMap_singleton]
    generalize l.val[k.val] = a at this ⊢
    obtain ⟨w, a, n⟩ := a
    simp only [uncurry_apply_pair] at this ⊢
    split
    · next c =>
      have c : left.val < n.val := c
      exact spec_bind (Usize.add_spec (x := a) (y := left) (by omega)) fun j ej => spec_bind (toggle_spec hx.1.1 w j) fun r hr =>
        (spec_ok _).2 ⟨_, rfl, hx.hit (by omega) c (ej ▸ hr)⟩
    next c =>
    have c : n.val ≤ left.val := not_lt.1 c
    split
    · next c' => exact spec_bind (Usize.sub_spec (x := left) (y := n) c) fun j ej => (spec_ok _).2 ⟨_, rfl, hx.miss c (by simpa using c') ej.1⟩
    · next c' => exact (spec_ok _).2 ⟨_, rfl, hx.past hi (by simpa only [bne_iff_ne, ne_eq, not_not] using c')⟩
  · rintro it it' ⟨x, left⟩ e hx
    simp only [sums.toggle_part_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx.1⟩
theorem toggle_pick_spec {s : Open} (h : Rising s) (P : Plan) (l : Slice Wire) (i : Usize) (hi : i.val < Usize.max)
    (hl : ∀ a ∈ l.val, a.val < P.nodes.val.length ∧ (node P a.val).count.val < Usize.max) : sums.toggle_pick s P l i ⦃ r =>
      Toggles s (l.val.flatMap fun a => (List.range' 0 (node P a.val).count.val).map (a.val, ·))[i.val]?.toList r ⦄ := by
  unfold sums.toggle_pick sums.toggle_pick_loop
  refine list_loop l.val _ (fun m x => Sought s i.val (m.flatMap fun a => (List.range' 0 (node P a.val).count.val).map (a.val, ·)) x) _ _ _ (by simp)
    ⟨.nil h, by simp⟩ ?_ ?_
  · rintro k it it' ⟨x, left⟩ hk e hx _
    have := hl _ (List.getElem_mem hk)
    obtain ⟨_, ek, rfl⟩ := spec_imp_exists (Slice.index_usize_spec l k hk)
    obtain ⟨_, en, rfl⟩ := spec_imp_exists (count_spec P _ this.1)
    simp only [sums.toggle_pick_loop.body, e, bind_tc_ok, uncurry_apply_pair, ek, en, List.flatMap_append, List.flatMap_singleton]
    split
    · next c => exact spec_bind (toggle_spec hx.1.1 _ left) fun r hr => (spec_ok _).2 ⟨_, rfl, hx.hit this.2 c (by rwa [zero_add])⟩
    next c =>
    have c : _ ≤ left.val := not_lt.1 c
    split
    · next c' => exact spec_bind (Usize.sub_spec c) fun j ej => (spec_ok _).2 ⟨_, rfl, hx.miss c (by simpa using c') ej.1⟩
    · next c' => exact (spec_ok _).2 ⟨_, rfl, hx.past hi (by simpa only [bne_iff_ne, ne_eq, not_not] using c')⟩
  · rintro it it' ⟨x, left⟩ e hx
    simp only [sums.toggle_pick_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx.1⟩

theorem shown_any (hu : Sees u b) (p : Public) (hp : p.val < b.P.publics.val.length) :
    store.Store.public u.store p ⦃ r => Batch.IsPublic (deg b.P) (shown b.P p.val) r (b.x.publics p.val) ⦄ :=
  spec_mono (Batch.Proof.public_spec _ p (hu.2.2.2.1 ▸ hp)) fun _ hr => hr ▸ hu.2.2.2.2 _ _
theorem shown_is (hu : Sees u b) (p : Public) {ring count} (hp : IsShown b.P p.val ring count) :
    store.Store.public u.store p ⦃ r => IsVec (deg b.P) 1 ring count r (b.x.publics p.val) ⦄ :=
  spec_mono (shown_any hu p hp.1) fun _ hr => hp.2.1 ▸ hp.2.2.1 ▸ hr.resolve_right fun c => hp.2.2.2 c.1
theorem bit_spec (hu : Sees u b) (p : Public) {count} (hp : IsShown b.P p.val .Bit count) (t : (b.x.publics p.val).There) (i : Usize)
    (hi : i.val < count) : sums.bit u.store p i ⦃ r => r.val = (decide ((b.x.publics p.val).ks.getD i.val 0 = 1)).toNat ⦄ := by
  unfold sums.bit
  refine spec_bind (shown_is hu p hp) fun d hd => spec_bind (words_spec d) fun l el => ?_
  generalize b.x.publics p.val = x at hd t ⊢
  obtain ⟨l', y, rfl, rfl, hy⟩ : ∃ l' y, d = .Words l' ∧ x = .k y ∧ Planes (deg b.P) 1 count l'.val y := by
    cases d <;> cases x <;> simp_all [IsVec, Vec.There]
  have el : l.val = l'.val := el
  have := hy.1
  refine spec_bind (Usize.div_spec _ (by simp)) fun j ej => spec_bind (Slice.index_usize_spec l j (show _ < l.val.length by simp at ej; rw [el]; omega)) fun c ec => ?_
  refine spec_bind (Usize.rem_spec _ (by simp)) fun k ek => spec_bind (U64.ShiftRight_spec _ _ (by simp at ek; omega)) fun n en => ?_
  simp only [lift, bind_tc_ok, spec_ok]
  have e : bit l'.val i.val = c.val.testBit k.val := by
    rw [bit_eq, ← el, show i.val / 64 = j.val by simpa using ej.symm, show i.val % 64 = k.val by simpa using ek.symm,
      getElem!_pos l.val j.val (by simp at ej; rw [el]; omega), ← ec]
  rw [hy.bits, Vec.ks, getD_range_map, if_pos hi, e, UScalar.val_and, UScalar.cast_val_eq, en.1, show (1#u32).val = 1 from rfl, Nat.and_one_is_mod,
    Nat.mod_mod_of_dvd _ (by decide), Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (c.val / 2 ^ k.val) with k | k <;> simp [k, bitK]
/-- One step down from a lane of bits. -/
theorem down_spec (h : On C I u b) {s : Open} (hs : Rising s) (w i : Usize) (hw : w.val < b.P.nodes.val.length)
    (hi : i.val < (node b.P w.val).count.val) : sums.down u s w i ⦃ r s' => match down b.P b.x w.val i.val with
      | none => r = none ∧ s' = s
      | some d => r.map (·.val) = some d.2.toNat ∧ Toggles s d.1 s' ⦄ := by
  have um := umax h.words
  have := cap_eq
  obtain ⟨-, -, n3, -, n5⟩ := h.framed.nodes _ hw
  have cnt : ∀ a < w.val, (node b.P a).count.val < cap := fun a ha => (h.framed.nodes a (ha.trans hw)).2.2.1
  unfold sums.down down
  simp only [alloc.vec.Vec.index_slice_index, h.sees.1]
  refine spec_bind (node_at _ hw) fun n en => ?_
  subst en
  cases e : (node b.P w.val).op <;> simp only [e] at n5 ⊢
  case Xor a c => exact spec_bind (toggle_spec hs a i) fun _ h1 => spec_bind (toggle_spec h1.1 c i) fun _ h2 => (spec_ok _).2 ⟨rfl, h1.trans h2⟩
  case Not a => exact spec_bind (toggle_spec hs a i) fun _ h1 => (spec_ok _).2 ⟨rfl, h1⟩
  case And a p =>
    refine spec_bind (bit_spec h.sees p n5.2.2.1 (h.facts.shown _ n5.2.2.1.1) i hi) fun x ex => ?_
    by_cases c : (b.x.publics p.val).ks.getD i.val 0 = 1
    · rw [if_pos (UScalar.eq_of_val_eq (by simp only [ex, c]; rfl)), if_pos (by simpa only [decide_eq_true_eq])]
      exact spec_bind (toggle_spec hs a i) fun _ h1 => (spec_ok _).2 ⟨rfl, h1⟩
    · rw [if_neg (fun k => by rw [k, decide_eq_false c] at ex; cases ex), if_neg (by simpa only [decide_eq_true_eq])]
      exact (spec_ok _).2 ⟨rfl, .nil hs⟩
  case Flip a p =>
    exact spec_bind (toggle_spec hs a i) fun _ h1 => spec_bind (bit_spec h.sees p n5.2.2.1 (h.facts.shown _ n5.2.2.1.1) i hi) fun x ex =>
      (spec_ok _).2 ⟨congrArg some ex, h1⟩
  case Sum l one =>
    refine spec_bind (toggle_all_spec hs _ i) fun _ h1 => ?_
    simp only [lift, bind_tc_ok]
    exact (spec_ok _).2 ⟨by cases one <;> rfl, by simpa using h1⟩
  case Concat l =>
    refine spec_bind (toggle_part_spec hs _ i (by omega) fun a ha => ?_) fun _ h1 => (spec_ok _).2 ⟨rfl, by simpa using h1⟩
    have := n5.2.2 a (by simpa using ha)
    have := cnt _ this.1.1
    omega
  case Pick l p =>
    obtain ⟨-, -, p1, p2, p3, -, p5, -⟩ := n5
    refine spec_bind (shown_any h.sees p p1) fun d hd => spec_bind (residues_spec d) fun x ex => ?_
    obtain ⟨y, rfl, ly, ey⟩ : ∃ y, d = .Residues y ∧ y.val.length = (shown b.P p.val).count.val ∧ (b.x.publics p.val).ns = nats y.val := by
      have t := h.facts.shown _ p1
      rcases hd with hd | ⟨-, y, h1, h2, h3⟩
      · rw [p2.2] at hd
        generalize b.x.publics p.val = z at hd t ⊢
        cases d <;> cases z <;> simp only [IsVec, Vec.There, ne_eq, not_true, reduceCtorEq, false_and, true_and, exists_false] at hd t
        obtain ⟨h1, h2, rfl⟩ := hd
        exact ⟨_, rfl, h1, by rw [Vec.ns, List.map_map]; exact List.map_congr_left fun x hx => ZMod.val_natCast_of_lt (h2 x hx)⟩
      · exact ⟨y, h1, h2, by rw [h3]; rfl⟩
    have ex : x.val = y.val := ex
    have li : i.val < x.val.length := by rw [ex, ly, p3]; exact hi
    refine spec_bind (Slice.index_usize_spec x i li) fun j ej => ?_
    simp only [lift, bind_tc_ok]
    have e' : (UScalar.cast .Usize j).val = (b.x.publics p.val).ns.getD i.val 0 := by
      rw [ey, ← ex, List.getD_eq_getElem _ _ (by simpa using li), U32.cast_Usize_val_eq, ej]; simp [nats]
    refine spec_bind (toggle_pick_spec hs _ _ _ (by rw [U32.cast_Usize_val_eq]; scalar_tac) fun a ha => ?_) fun _ h1 =>
      (spec_ok _).2 ⟨rfl, by simpa only [e', deref_val] using h1⟩
    have := (p5 a (by simpa using ha)).1
    have := cnt _ this
    omega
  case Zero => exact (spec_ok _).2 ⟨rfl, .nil hs⟩
  all_goals exact (spec_ok _).2 ⟨rfl, rfl⟩

end Refine.SeedEngineFirm.Dispute
