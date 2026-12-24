import Refine.SeedEngine.Proof.Full.Base
/-! # The loops that draw wires -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Build (word set ruled vec snoc Makes card Within most need wire IsBits one addNode addShown bare addStep addLine knows Admits told head
  readyOf Panel countOf upto)
open Build.Code (eq_ok of_eq unc idx sidx idxMut push_eq len_eq slen_eq new_eq add_eq add_wide mul_wide sub_eq larger_eq last_eq ext' ext''
  need_need need_congr need_true need_eq nodeAt count_at ready_at readyPublic_at shown_eq' bits_eq knows_eq panel_eq plain_eq
  idxMut_last idx_last ceil_eq)
variable {c : Program} {n : ℕ}
open Build (word_val vec_val snoc_val vec_eq word_eq Binary)
open Build.Code (search_eq familyEq_eq cap_eq' loop3_eq binary_eq)

theorem snoc_vec {α : Type} (l : List α) (x : α) (h : l.length < 2 ^ 32) : snoc (vec l) x = vec (l ++ [x]) := by rw [snoc, vec_val h]
theorem one_add (k : ℕ) (h : k ≤ 32) : 1#usize + word k = ok (word (k + 1)) := by
  rw [add_eq _ _ (by rw [word_val (by omega)]; simp; omega), word_val (by omega), Nat.add_comm]; rfl
theorem copies_eq (l : List Region) (G : Region) (a : Usize) (F : List ℕ) (hF : F.length ≤ 32) (hl : l.length + 40 < 2 ^ 32)
    (h2 : G.apart = false) (h3 : G.len = 0#usize) (h4 : G.start = 0#usize) :
    Program.drawn_as_loop1 ⟨0#usize, (vec (F.map word)).len⟩ (vec l) G.«name» G.stream G.family G.unit G.also a (vec (F.map word)) =
      ok (vec (l ++ (F.map word).map fun s => ({ G with slot := s, copy := some a } : Region))) := by
  have hv : (vec (F.map word)).val = F.map word := vec_val (by simp; omega)
  have hn : (vec (F.map word)).len.val = F.length := by simp [hv]
  unfold Program.drawn_as_loop1
  refine range_eq _ (fun k => vec (l ++ ((F.map word).take k).map fun s => { G with slot := s, copy := some a })) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' _ hi e
    rw [hn] at hi
    have hl' : (l ++ ((F.map word).take i.val).map fun s => { G with slot := s, copy := some a }).length + 1 < 2 ^ 32 := by simp; omega
    simp only [Program.drawn_as_loop1.body, e, bind_tc_ok, uncurry_apply_pair, idx _ i (by rw [hv]; simpa using hi), hv]
    rw [push_eq _ _ (by rw [vec_val (by omega)]; exact hl'), bind_tc_ok, snoc_vec _ _ (by omega), List.take_add_one, List.map_append,
      List.getElem?_eq_getElem (by simpa using hi), getElem!_pos (F.map word) _ (by simpa using hi), List.append_assoc]
    simp [h2, h3, h4]
  · intro it it' e
    simp only [Program.drawn_as_loop1.body, e, bind_tc_ok, uncurry_apply_pair, hn]
    rw [List.take_of_length_le (by simp)]

/-- The regions after the first k of them from number r on have grown. -/
def longer (all : List Region) (r k len : ℕ) : List Region :=
  all.mapIdx fun i H => if r ≤ i ∧ i < r + k then { H with len := word (H.len.val + len) } else H
theorem longer_length (all r k len) : (longer all r k len).length = all.length := by simp [longer]
theorem longer_get {all : List Region} {i : ℕ} (h : i < all.length) (r k len) :
    (longer all r k len)[i]! = if r ≤ i ∧ i < r + k then { all[i]! with len := word (all[i]!.len.val + len) } else all[i]! := by
  rw [getElem!_pos _ _ (by rwa [longer_length]), getElem!_pos all _ h]; simp [longer]
theorem longer_zero (all r len) : longer all r 0 len = all := by
  refine List.ext_getElem (by simp [longer]) fun i h1 h2 => ?_
  simp only [longer, List.getElem_mapIdx]
  exact if_neg (by omega)
theorem mem_at {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) : l[i]! ∈ l := by
  rw [getElem!_pos l i h]; exact List.getElem_mem h
theorem longer_succ {all : List Region} {r k : ℕ} (h : r + k < all.length) (len) :
    (longer all r k len).set (r + k) { all[r + k]! with len := word (all[r + k]!.len.val + len) } = longer all r (k + 1) len := by
  refine List.ext_getElem (by simp [longer]) fun i h1 h2 => ?_
  rw [List.getElem_set]
  split
  · subst_vars; simp [longer, h]
  · simp only [longer, List.getElem_mapIdx]
    exact if_congr (by omega) rfl rfl
/-- The state of the loop that lengthens the regions and adds the wires. -/
def lengthened (d : Program) (x : ℕ → Node) (r len count k : ℕ) : Program × alloc.vec.Vec Wire :=
  (need { d with plan.regions := vec (longer d.plan.regions.val r k len), plan.nodes := vec (d.plan.nodes.val ++ (List.range k).map x) }
    (k = 0 ∨ 0 < count), vec ((List.range' d.plan.nodes.val.length k).map word))
theorem grow_eq [Mode] (d : Program) {ring : Ring} (hr : WireRing ring) (count : Usize) (len : ℕ) (known : U32) (r k : ℕ) (b : Usize) (hk : k ≤ 33)
    (h1 : d.plan.nodes.val.length + 40 < 2 ^ 32) (h2 : r + k ≤ d.plan.regions.val.length) (h3 : d.plan.regions.val.length < 2 ^ 32)
    (h4 : ∀ G ∈ d.plan.regions.val, G.len.val + len < 2 ^ 32) (h5 : len < 2 ^ 32) :
    Program.drawn_as_loop2 ⟨0#usize, word k⟩ d ring count (word len) known (word r) b (vec []) =
      ok (lengthened d (fun i => ⟨ring, count, 0#usize, known, false, slotOf d ring, false, .Drawn (word (r + i)) b⟩) r len count.val k) := by
  have hk' : (word k).val = k := word_val (by omega)
  unfold Program.drawn_as_loop2
  refine range_eq _ (lengthened d (fun i => ⟨ring, count, 0#usize, known, false, slotOf d ring, false, .Drawn (word (r + i)) b⟩) r len count.val) _ _ _ _ (by simp) ?_ ?_ ?_
  · refine Prod.ext (ext' ?_ rfl rfl rfl rfl rfl (by simp [lengthened])) (by simp [lengthened])
    simp [lengthened, longer_zero]
  · intro i it it' _ hi e
    rw [hk'] at hi
    have e1 : word r + i = ok (word (r + i.val)) := by rw [add_eq _ _ (by rw [word_val (by omega)]; omega), word_val (by omega)]
    have e2 : (word (r + i.val)).val = r + i.val := word_val (by omega)
    have e3 : (vec (longer d.plan.regions.val r i.val len)).val = _ := vec_val (by rw [longer_length]; omega)
    have e4 : (vec (d.plan.nodes.val ++ (List.range i.val).map fun i => (⟨ring, count, 0#usize, known, false, slotOf d ring, false,
      .Drawn (word (r + i)) b⟩ : Node))).val = _ := vec_val (by simp; omega)
    have e5 : (vec ((List.range' d.plan.nodes.val.length i.val).map word)).val = _ := vec_val (by simp; omega)
    have lt : r + i.val < d.plan.regions.val.length := by omega
    have e6 := h4 _ (mem_at lt)
    simp only [Program.drawn_as_loop2.body, e, bind_tc_ok, uncurry_apply_pair, lengthened, e1, Build.need_plan]
    rw [idxMut _ _ (by rw [e2, e3, longer_length]; omega)]
    simp only [bind_tc_ok, uncurry_apply_pair, e2, e3, longer_get lt, if_neg (show ¬ (r ≤ r + i.val ∧ r + i.val < r + i.val) by omega)]
    rw [add_eq _ _ (by rw [word_val h5]; omega), bind_tc_ok, word_val h5, longer_succ lt, node_eq hr (by simp only [e4]; simp; omega)]
    simp only [bind_tc_ok, uncurry_apply_pair, addNode, e4]
    rw [push_eq _ _ (by rw [e5]; simp; omega), bind_tc_ok, snoc_vec _ _ (by simp; omega), snoc_vec _ _ (by simp; omega)]
    refine congrArg (fun x => ok (ControlFlow.cont (it', x))) (Prod.ext (ext' ?_ rfl rfl rfl rfl rfl ?_) ?_)
    · simp only [List.range_succ, List.map_append, List.append_assoc]; rfl
    · simp; tauto
    · simp [List.range'_concat]
  · intro it it' e
    simp only [Program.drawn_as_loop2.body, e, bind_tc_ok, uncurry_apply_pair, hk']


/-- The loop that gives the new wires the slots of their regions. -/
theorem slots_eq (d : Program) (old : List Node) (x : ℕ → Node) (s : ℕ → Usize) (r k : ℕ) (hk : k ≤ 33) (h1 : old.length + 40 < 2 ^ 32)
    (hn : d.plan.nodes.val = old ++ (List.range k).map x) (h2 : r + k ≤ d.plan.regions.val.length) (h3 : d.plan.regions.val.length < 2 ^ 32)
    (hs : ∀ i < k, (d.plan.regions.val[r + i]!).slot = s i) :
    Program.drawn_in_loop ⟨0#usize, (vec ((List.range' old.length k).map word)).len⟩ d (vec ((List.range' old.length k).map word)) (word r) =
      ok { d with plan.nodes := vec (old ++ (List.range k).map fun i => { x i with slot := s i }) } := by
  have hv : (vec ((List.range' old.length k).map word)).val = _ := vec_val (by simp; omega)
  have hk' : (vec ((List.range' old.length k).map word)).len.val = k := by simp [hv]
  unfold Program.drawn_in_loop
  refine range_eq _ (fun j => { d with plan.nodes := vec (old ++ (List.range k).map fun i => if i < j then { x i with slot := s i } else x i) })
    _ _ _ _ (by simp) ?_ ?_ ?_
  · simp [← hn]
  · intro i it it' _ hi e
    rw [hk'] at hi
    have e1 : word r + i = ok (word (r + i.val)) := by rw [add_eq _ _ (by rw [word_val (by omega)]; omega), word_val (by omega)]
    have e2 : (word (r + i.val)).val = r + i.val := word_val (by omega)
    have e3 : (word (old.length + i.val)).val = old.length + i.val := word_val (by omega)
    have e4 : (vec (old ++ (List.range k).map fun j => if j < i.val then { x j with slot := s j } else x j)).val = _ := vec_val (by simp; omega)
    have e5 : ((List.range' old.length k).map word)[i.val]! = word (old.length + i.val) := by simp [hi]
    simp only [Program.drawn_in_loop.body, e, bind_tc_ok, uncurry_apply_pair, e1]
    rw [idx _ _ (by omega), bind_tc_ok, idx _ _ (by rw [hv]; simpa using hi), bind_tc_ok, hv, e5, idxMut _ _ (by rw [e3, e4]; simp; omega)]
    simp only [bind_tc_ok, uncurry_apply_pair, e2, e3, e4, hs _ hi]
    congr 6
    refine List.ext_getElem (by simp) fun j h h' => ?_
    simp only [List.getElem_set, List.getElem_append, List.getElem_map, List.getElem_range]
    split
    · subst_vars; simp [hi]
    · split
      · rfl
      · exact if_congr (by omega) rfl rfl
  · intro it it' e
    simp only [Program.drawn_in_loop.body, e, bind_tc_ok, uncurry_apply_pair, hk']
    congr 6
    exact List.map_congr_left fun i hi => if_pos (List.mem_range.1 hi)

/-- The region that a drawn wire would open, the number of the region that it reads, and all regions before they grow. -/
def opens (c : Program) (u : Use) (family : Family) (ring : Ring) (also : U32) : Region :=
  ⟨u, family, unitOf ring, slotOf c ring, also, c.«name», none, false, 0#usize, 0#usize⟩
def spot (c : Program) (u : Use) (family : Family) (ring : Ring) (also : U32) : ℕ :=
  (((List.range c.plan.regions.val.length).filter fun i =>
    { c.plan.regions.val[i]! with len := 0#usize, start := 0#usize } = opens c u family ring also).getLast?).getD c.plan.regions.val.length
def laid (c : Program) (u : Use) (family : Family) (ring : Ring) (also : U32) : List Region :=
  if spot c u family ring also < c.plan.regions.val.length then c.plan.regions.val else
    c.plan.regions.val ++ opens c u family ring also :: ((listed also.val).map word).map fun s =>
      { opens c u family ring also with slot := s, copy := some (word (spot c u family ring also)) }
theorem drawnIn_def (c : Program) (u : Use) (family : Family) (ring : Ring) (count : Usize) (also : U32) (sealed : Bool) :
    drawnIn u family ring count also sealed c = addNodes ((slotsOf c ring also).mapIdx fun i s => ⟨ring, count, 0#usize, knows c family, false, s,
      sealed, .Drawn (word (spot c u family ring also + i)) (laid c u family ring also)[spot c u family ring also]!.len⟩)
    (need { c with plan.regions := vec (longer (laid c u family ring also) (spot c u family ring also) (slotsOf c ring also).length
      (room ring count.val)) } (Build.Admits c family ∧ 0 < count.val)) := rfl
theorem spot_le (c : Program) (u family ring also) : spot c u family ring also ≤ c.plan.regions.val.length := by
  unfold spot
  cases e : ((List.range c.plan.regions.val.length).filter fun i =>
    { c.plan.regions.val[i]! with len := 0#usize, start := 0#usize } = opens c u family ring also).getLast? with
  | none => simp
  | some i => have := List.mem_range.1 (List.mem_filter.1 (List.mem_of_getLast? e)).1; simp; omega
theorem spot_spec (c : Program) (u family ring also) (h : spot c u family ring also < c.plan.regions.val.length) :
    { region c.plan (spot c u family ring also) with len := 0#usize, start := 0#usize } = opens c u family ring also := by
  unfold spot at h ⊢
  cases e : ((List.range c.plan.regions.val.length).filter fun i =>
    { c.plan.regions.val[i]! with len := 0#usize, start := 0#usize } = opens c u family ring also).getLast? with
  | none => rw [e] at h; simp at h
  | some i => simpa [region] using (List.mem_filter.1 (List.mem_of_getLast? e)).2
theorem slots_length (c : Program) (ring also) : (slotsOf c ring also).length = (listed also.val).length + 1 := by simp [slotsOf]
/-- What the calls that draw read of Firm. -/
structure Lite (c : Program) (n : ℕ) : Prop where
  small : n < 2 ^ 32 - 2 ^ 22
  terms : Valid c.plan.terms
  nodes : c.plan.nodes.val.length ≤ n
  regions_le : c.plan.regions.val.length ≤ n
  lens : (c.plan.regions.val.map fun G => G.len.val + 1).sum ≤ n
  copies : ∀ r < c.plan.regions.val.length, let G := region c.plan r
    G.copy = none → G.apart = false → ∀ k < (listed G.also.val).length,
      r + 1 + k < c.plan.regions.val.length ∧ (region c.plan (r + 1 + k)).slot = word (listed G.also.val)[k]!
theorem lite [Mode] (h : Firm c n) : Lite c n := ⟨h.small, h.terms, h.lengths.1, h.regions_le, h.sums.2.1, fun r hr => (h.regions r hr).2.2.2.2⟩
theorem Lite.step (h : Lite c n) (s : Step) : Lite (addStep s c).2 n := ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩
theorem Lite.need (h : Lite c n) (p : Prop) : Lite (need c p) n := ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩
theorem laid_facts (h : Lite c n) (u family ring also) : let r := spot c u family ring also
    r + (slotsOf c ring also).length ≤ (laid c u family ring also).length ∧ (laid c u family ring also).length ≤ n + 33 ∧
    (∀ G ∈ laid c u family ring also, G.len.val ≤ n) ∧
    ∀ i < (slotsOf c ring also).length, ((laid c u family ring also)[r + i]!).slot = (slotsOf c ring also)[i]! := by
  intro r
  have h1 := h.regions_le
  have h2 := listed_le also.val
  have h3 : r ≤ _ := spot_le c u family ring also
  have h4 : ∀ G ∈ c.plan.regions.val, G.len.val ≤ n := fun G hG => by
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun G : Region => G.len.val + 1) hG)
    have := h.lens
    omega
  rw [slots_length]
  unfold laid
  split
  · rename_i e
    have y := spot_spec c u family ring also e
    simp only [opens, Region.mk.injEq] at y
    obtain ⟨-, -, -, y4, y5, -, y7, y8, -⟩ := y
    have z := h.copies _ e y7 y8
    rw [y5] at z
    refine ⟨?_, by omega, h4, fun i hi => ?_⟩
    · cases e' : (listed also.val).length with
      | zero => omega
      | succ k => have := (z k (by omega)).1; omega
    · cases i with
      | zero => exact y4
      | succ k =>
        have := (z k (by omega)).2
        rw [show r + (k + 1) = r + 1 + k by omega]
        refine this.trans ?_
        simp [slotsOf, show k < (listed also.val).length by omega]
  · have e : r = c.plan.regions.val.length := by omega
    refine ⟨by simp; omega, by simp; omega, fun G hG => ?_, fun i hi => ?_⟩
    · simp only [List.mem_append, List.mem_cons, List.mem_map] at hG
      rcases hG with hG | rfl | ⟨_, -, rfl⟩
      · exact h4 G hG
      all_goals exact Nat.zero_le _
    · rw [e]
      cases i with
      | zero => simp [slotsOf, opens]
      | succ k => simp [slotsOf, show k < (listed also.val).length by omega]

theorem mapIdx_range {α β : Type} [Inhabited α] (l : List α) (f : ℕ → α → β) : l.mapIdx f = (List.range l.length).map fun i => f i l[i]! :=
  List.ext_getElem (by simp) fun i h _ => by simp [show i < l.length by simpa using h]
theorem need_of {p : Prop} (h : c.refused = false → p) : need c p = c :=
  ext'' rfl rfl rfl rfl rfl rfl (by rw [Build.need_refused]; exact and_iff_left_of_imp h)
variable [M : Mode]
theorem unit_large {ring : Ring} (hr : WireRing ring) :
    core.cmp.PartialEq.ne.trait_default program.Unit.Insts.CoreCmpPartialEqUnit (unitOf ring) .Large = ok true := by
  rcases unitOf_wire hr with e | e | e | ⟨-, -, _, e, -⟩ <;>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, Build.Code.unitEq_eq, e]
theorem drawnAs_eq (W : Words64) (h : Lite c n) (u : Use) (family : Family) {ring : Ring} (hr : WireRing ring) (count : Usize) (also : U32)
    (hc : n + room ring count.val < 2 ^ 32) (hz : c.refused = false → family = .All ∨ ¬ Binary ring) : let r := spot c u family ring also
    Program.drawn_as c u family (ring, count) (unitOf ring, word (room ring count.val)) (slotOf c ring, also) =
      ok (let a := lengthened (need { c with plan.regions := vec (laid c u family ring also) } (Build.Admits c family))
            (fun i => ⟨ring, count, 0#usize, knows c family, false, slotOf c ring, false, .Drawn (word (r + i)) (laid c u family ring also)[r]!.len⟩)
            r (room ring count.val) count.val ((listed also.val).length + 1)
          ((a.2, word r), a.1)) := by
  intro r
  have hs := h.small
  have h1 := h.regions_le
  have h2 := h.nodes
  have h3 : r ≤ _ := spot_le c u family ring also
  have h5 := listed_le also.val
  obtain ⟨f1, f2, f3, -⟩ := laid_facts h u family ring also
  rw [slots_length] at f1
  have search := search_eq c.plan.regions (opens c u family ring also) rfl rfl rfl rfl
  have hw : (word r).val = r := word_val (by omega)
  have hv : (vec (laid c u family ring also)).val = _ := vec_val (by omega)
  have hF : (vec ((listed also.val).map word)).len = word (listed also.val).length := by rw [len_eq, vec_val (by simp; omega)]; simp
  change Program.drawn_as_loop0 _ _ c.«name» u family (unitOf ring) (slotOf c ring) also _ = ok (word r) at search
  have fin := grow_eq (need { c with plan.regions := vec (laid c u family ring also) } (Build.Admits c family)) hr count (room ring count.val)
    (knows c family) r ((listed also.val).length + 1) (laid c u family ring also)[r]!.len (by omega) (by simp; omega)
    (by simp only [Build.need_plan, hv]; exact f1) (by simp only [Build.need_plan, hv]; omega)
    (by simp only [Build.need_plan, hv]; intro G hG; have := f3 G hG; omega) (by omega)
  unfold Program.drawn_as
  simp only [uncurry_apply_pair, familyEq_eq, binary_eq, unit_large hr, need_eq, bind_tc_ok, need_need]
  rw [need_of (by simpa using hz), knows_eq W h.terms]
  simp only [bind_tc_ok, uncurry_apply_pair, Build.need_plan, Build.need_name, search, members_eq, hF, one_add _ h5, cap_eq']
  by_cases e : r < c.plan.regions.val.length
  · have el : laid c u family ring also = c.plan.regions.val := if_pos e
    refine (if_neg (fun q => by have := congrArg UScalar.val q; rw [hw] at this; simp at this; omega)).trans ?_
    rw [idx _ _ (by omega), bind_tc_ok, loop3_eq, hw]
    rw [el, Build.vec_of_val] at fin
    rw [show need c (Build.Admits c family) = need { c with plan.regions := c.plan.regions } (Build.Admits c family) from rfl, fin, el, Build.vec_of_val,
      bind_tc_ok]
    rfl
  · have e' : r = c.plan.regions.val.length := by omega
    have hl : c.plan.regions.val.length + 1 < 2 ^ 32 := by omega
    have el : laid c u family ring also = (c.plan.regions.val ++ [opens c u family ring also]) ++ ((listed also.val).map word).map fun s =>
      { opens c u family ring also with slot := s, copy := some (word r) } := by rw [List.append_assoc]; exact if_neg e
    have cp := copies_eq (c.plan.regions.val ++ [opens c u family ring also]) (opens c u family ring also) (word r) _ h5 (by simp; omega) rfl rfl rfl
    rw [hF, ← el] at cp
    refine (if_pos (by rw [e', len_eq])).trans ?_
    rw [push_eq _ _ hl, bind_tc_ok]
    refine Eq.trans (congrArg (· >>= _) cp) ?_
    rw [bind_tc_ok, idx _ _ (by rw [hv, hw]; omega), bind_tc_ok, hv, hw]
    refine Eq.trans (congrArg (· >>= _) fin) ?_
    rw [bind_tc_ok]
    rfl

/-- Values modulo 2^n take all sets. -/
theorem drawnIn_need (W : Words64) (c : Program) (u : Use) (family : Family) {ring : Ring} (hr : WireRing ring) (count : Usize) (also : U32)
    (hc : count.val < 2 ^ 32) : Program.drawn_in c u family ring count also =
      Program.drawn_in (need c (family = .All ∨ ¬ Binary ring)) u family ring count also := by
  unfold Program.drawn_in Program.drawn_as
  simp only [pieces_eq W hr count hc, fun c => slotOf_eq c hr, bind_tc_ok, uncurry_apply_pair, familyEq_eq, binary_eq, unit_large hr, need_eq,
    need_need, need_slotOf]
  rw [need_congr c (q := family = .All ∨ ¬ Binary ring) (by simp), need_congr c (p := _ ∧ _) (q := family = .All ∨ ¬ Binary ring) (by simp)]
theorem Lite.drawnIn (W : Words64) (h : Lite c n) (u : Use) (family : Family) {ring : Ring} (hr : WireRing ring) (count : Usize) (also : U32)
    (hc : n + room ring count.val < 2 ^ 32 ∧ count.val < 2 ^ 32) (hz : c.refused = false → family = .All ∨ ¬ Binary ring) : Program.drawn_in c u family ring count also =
      ok (vec (drawnIn u family ring count also false c).1, (drawnIn u family ring count also false c).2) := by
  have hs := h.small
  have h2 := h.nodes
  have h5 := listed_le also.val
  obtain ⟨f1, f2, -, f4⟩ := laid_facts h u family ring also
  rw [slots_length] at f1 f4
  have hv : (vec (laid c u family ring also)).val = _ := vec_val (by omega)
  have hl : ∀ r k len, (vec (longer (laid c u family ring also) r k len)).val = _ := fun _ _ _ => vec_val (by rw [longer_length]; omega)
  unfold Program.drawn_in
  simp only [pieces_eq W hr count hc.2, slotOf_eq c hr, bind_tc_ok, drawnAs_eq W h u family hr count also hc.1 hz, uncurry_apply_pair, lengthened,
    Build.need_plan, hv]
  rw [slots_eq _ c.plan.nodes.val _ (fun i => (slotsOf c ring also)[i]!) _ _ (by omega) (by omega) (vec_val (by simp; omega))
    (by simp only [Build.need_plan, hl, longer_length]; exact f1) (by simp only [Build.need_plan, hl, longer_length]; omega)
    (fun i hi => by
      simp only [Build.need_plan, hl]
      rw [longer_get (by omega), if_pos (by omega)]
      exact f4 i hi), bind_tc_ok, drawnIn_def, mapIdx_range, slots_length]
  refine congrArg ok (Prod.ext (by simp [addNodes]) (ext' rfl rfl rfl rfl rfl rfl ?_))
  simp [addNodes]; tauto

end Refine.SeedEngine.Batch.Full.Code
