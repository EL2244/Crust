import Refine.SeedEngine.Statement.CheckShort
import Refine.SeedEngine.Proof.Check.ResiduesCross
import Refine.SeedEngine.Proof.Short
/-! # Groups of residues modulo p as elements of the check ring -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof.Short
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof.Residue
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)

theorem degP : fp.DEGREE.val = 26 := by unfold fp.DEGREE; rfl
theorem zeroP_val : fp.P.ZERO.val = List.replicate 26 0#u32 := by unfold fp.P.ZERO; exact Array.repeat_val _ _
theorem inP_res (x : U32) : inP (resS x) = (x.val : P26) := map_natCast _ _
theorem inP_zero : inP 0 = 0 := map_zero _
theorem inP_add (x y : Fs) : inP (x + y) = inP x + inP y := map_add _ _ _
theorem inP_sub (x y : Fs) : inP (x - y) = inP x - inP y := map_sub _ _ _
theorem inP_mul (x y : Fs) : inP (x * y) = inP x * inP y := map_mul _ _ _
theorem redS_get {l : List U32} (h : RedS l) (i : ℕ) : (l[i]!).val < 1021 := by
  by_cases c : i < l.length
  · rw [getElem!_pos l i c]; exact h _ (List.getElem_mem c)
  · rw [getElem!_neg l i c]; decide
theorem redS_of {l : List U32} (h : ∀ i < l.length, (l[i]!).val < 1021) : RedS l := fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := h i hi
  rwa [getElem!_pos l i hi] at this
theorem redPs_get {l : List fp.P} (h : RedPs l) {i : ℕ} (hi : i < l.length) : RedS (l[i]!).val := by
  rw [getElem!_pos l i hi]; exact h _ (List.getElem_mem hi)
theorem elsP_getD (l : List fp.P) {j : ℕ} (h : j < l.length) : (elsP l).getD j 0 = elP l[j]! := by
  simp [elsP, List.getD_eq_getElem?_getD, h]
/-- The words of an element lie under p. -/
abbrev fine : fp.P → Prop := fun a => RedS a.val
theorem self_are {l : List fp.P} (h : RedPs l) : Are fine elP l (elsP l) := ⟨h, rfl⟩

/-- The coefficients of r are the lanes of group g of y, with zeros past its end. -/
def Grp (r : fp.P) (y : List Fs) (g : ℕ) : Prop := RedS r.val ∧ ∀ a < 26, resS r.val[a]! = y.getD (26 * g + a) 0
theorem elP_res (r : fp.P) : elP r = ∑ a ∈ range 26, inP (resS r.val[a]!) * genP ^ a := by
  rw [elP_eq]; exact sum_congr rfl fun a _ => by rw [inP_res]
/-- The lanes of group g along the basis. -/
def along (c : ℕ → Fs) (g : ℕ) : P26 := ∑ a ∈ range 26, inP (c (26 * g + a)) * genP ^ a
theorem Grp.is {r : fp.P} {y : List Fs} {g : ℕ} (h : Grp r y g) : IsP26 r (along (fun i => y.getD i 0) g) :=
  ⟨h.1, by rw [elP_res]; exact sum_congr rfl fun a ha => by rw [h.2 a (mem_range.1 ha)]⟩
theorem resS_getD (l : List U32) (i : ℕ) : (l.map resS).getD i 0 = resS (l.getD i 0#u32) := by
  rw [show (0 : Fs) = resS 0#u32 from by simp [resS], List.getD_map]
theorem grp_of {r : fp.P} {v : List U32} {g : ℕ} (hv : RedS v)
    (h : r.val = (v.drop (26 * g)).take 26 ++ List.replicate (26 - (v.length - 26 * g)) 0#u32) : Grp r (v.map resS) g := by
  refine ⟨fun x hx => ?_, fun a ha => ?_⟩
  · rw [h] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hv x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
    · rw [List.eq_of_mem_replicate hx]; decide
  · rw [resS_getD, h]
    congr 1
    by_cases c : 26 * g + a < v.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, c, ha, show a < v.length - 26 * g by omega]
    · rw [List.getD_eq_default _ _ (by omega), List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by simp; omega),
        List.getElem?_replicate, if_pos (by simp; omega)]; rfl

theorem group_spec (W : Words64) (v : Slice U32) (g : Usize) (hv : RedS v.val) (hg : 26 * g.val ≤ v.val.length) (hl : v.val.length < 2 ^ 58) :
    check.short.group v g ⦃ r => Grp r (v.val.map resS) g.val ⦄ := by
  have := umax W
  have d := degP
  unfold check.short.group
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  rw [d, ei] at e1
  have lv : v.len.val = v.val.length := by simp
  split <;> rename_i c
  · have c : i1.val ≤ v.val.length := c
    simp only [Array.to_slice_mut, lift, bind_tc_ok]
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    rw [d] at e3 e5
    step as ⟨s1, h1, l1⟩
    refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by simp at l1 ⊢; omega)) fun s2 h2 => (spec_ok _).2 ?_
    refine grp_of hv ?_
    rw [Array.from_slice_val _ _ (by rw [h2]; simp at l1 ⊢; omega), h2, h1, List.slice, e3, show i5.val - 26 * g.val = 26 by omega,
      show 26 - (v.val.length - 26 * g.val) = 0 by omega]
    simp
  · have c : ¬ i1.val ≤ v.val.length := c
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    rw [d] at e4
    simp only [core.array.Array.index_mut, bind_assoc]
    refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec _ _ (by simp; omega)) ?_
    rintro ⟨s, back⟩ ⟨-, ls, hb⟩
    simp only [bind_tc_ok]
    step as ⟨i6, e6⟩
    rw [d] at e6
    step as ⟨s1, h1, l1⟩
    step as ⟨s2, h2⟩
    refine grp_of hv ?_
    have l2 : s1.val.length = v.val.length - 26 * g.val := by rw [h1, e6]; simp
    rw [Array.from_slice_val _ _ (by rw [hb]; simp), hb, h2, List.setSlice!]
    simp only [to_slice_val, zeroP_val, List.take_zero, List.nil_append, List.length_replicate, Nat.sub_zero, Nat.zero_add, List.drop_replicate]
    rw [min_eq_left (by omega), List.take_length, l2, h1, e6, List.take_of_length_le (by simp; omega)]

theorem lanes_spec (W : Words64) {s : store.Store} {y : List Fs} (w : Wire) (g : Usize) (h : HasShort s w y) (hg : 26 * g.val ≤ y.length) :
    check.short.lanes s w g ⦃ r => Grp r y g.val ⦄ := by
  unfold check.short.lanes
  obtain ⟨hc, l, e, r, rfl⟩ := h
  obtain ⟨hw, e⟩ := List.getElem?_eq_some_iff.1 e
  rw [cap_eq, List.length_map] at hc
  rw [List.length_map] at hg
  refine spec_bind (point_spec s w hw) fun d hd => spec_bind (Batch.Proof.residues_spec d) fun v hv => ?_
  rw [hd, e] at hv
  have hv : v.val = l.val := hv
  rw [← hv] at r hc hg ⊢
  exact group_spec W v g r hg (by omega)

theorem each_spec (x y : fp.P) (hx : RedS x.val) (hy : RedS y.val) : check.short.each x y ⦃ r =>
    IsP26 r (∑ a ∈ range 26, inP (resS x.val[a]!) * inP (resS y.val[a]!) * genP ^ a) ⦄ := by
  unfold check.short.each check.short.each_loop
  have d := degP
  refine spec_bind (Pₘ := fun r => ∀ a < 26, IsS r.val[a]! (resS x.val[a]! * resS y.val[a]!)) ?_ fun r h => (spec_ok _).2
    ⟨redS_of fun i hi => (h i (by simpa using hi)).1, ?_⟩
  · refine index_loop _ (fun k (t : fp.P × fp.P × Array U32 26#usize) => t.1 = x ∧ t.2.1 = y ∧
      ∀ a < k, IsS t.2.2.val[a]! (resS x.val[a]! * resS y.val[a]!)) _ _ _ _ (by simp) ⟨rfl, rfl, by simp⟩ ?_ ?_
    · rintro i it it' ⟨_, _, r⟩ hi e ⟨rfl, rfl, h1⟩
      have hi : i.val < (26#usize).val := by rw [d] at hi; exact hi
      simp only [check.short.each_loop.body, e, bind_tc_ok]
      refine spec_bind (at_spec _ i hi) fun v ev => spec_bind (at_spec _ i hi) fun w ew => ?_
      subst ev ew
      refine spec_bind (fp.mul_spec _ _ ⟨redS_get hx _, rfl⟩ ⟨redS_get hy _, rfl⟩) fun p hp => ?_
      refine spec_bind (Array.update_spec r i p (by simpa using hi)) fun z ez => (spec_ok _).2 ⟨_, rfl, rfl, rfl, fun a ha => ?_⟩
      by_cases c : i.val = a
      · subst c; rw [ez, set_same _ _ _ hi]; exact hp
      · rw [ez, set_other _ _ _ c]; exact h1 a (by omega)
    · rintro it it' ⟨_, _, r⟩ e ⟨rfl, rfl, h1⟩
      simp only [check.short.each_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, fun a ha => h1 a (d ▸ ha)⟩
  · rw [elP_res]
    exact sum_congr rfl fun a ha => by rw [(h a (mem_range.1 ha)).2, inP_mul]

/-- Lane a of entry number n, in the lists of all lanes. -/
theorem getD_lanes {α : Type} (l : List α) (f : α → ℕ → P26) {n a : ℕ} (ha : a < 26) :
    (l.flatMap fun e => (List.range 26).map (f e)).getD (26 * n + a) 0 = if h : n < l.length then f l[n] a else 0 := by
  induction l generalizing n with
  | nil => simp
  | cons e l ih =>
    rw [List.flatMap_cons]
    cases n with
    | zero => rw [List.getD_append _ _ _ _ (by simpa using ha), getD_range_map]; simp [ha]
    | succ n =>
      rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_map, List.length_range, show 26 * (n + 1) + a - 26 = 26 * n + a by omega, ih]
      simp
theorem leftsP_getD (g : check.Groups fp.P) (x : ℕ → List Fs) {n a : ℕ} (ha : a < 26) : (leftsP g x).getD (26 * n + a) 0 =
    if h : n < g.entries.val.length then (elsP g.weights.val).getD g.entries.val[n].weight.val 0 * genP ^ a *
      inP ((x g.entries.val[n].left.val).getD (26 * g.entries.val[n].group.val + a) 0) else 0 := getD_lanes _ _ ha
theorem rightsP_getD (g : check.Groups fp.P) (x : ℕ → List Fs) {n a : ℕ} (ha : a < 26) : (rightsP g x).getD (26 * n + a) 0 =
    if h : n < g.entries.val.length then inP ((x g.entries.val[n].right.val).getD (26 * g.entries.val[n].group.val + a) 0) else 0 :=
  getD_lanes _ _ ha
/-- The groups of an entry. -/
theorem left_spec (W : Words64) {s g x} (h : GroupsP s g x) {e : check.Entry} (he : e ∈ g.entries.val) :
    check.short.lanes s e.left e.group ⦃ r => Grp r (x e.left.val) e.group.val ⦄ :=
  lanes_spec W _ _ ((h.entries e he).2 _ (by simp)).1 ((h.entries e he).2 _ (by simp)).2.le
theorem right_spec (W : Words64) {s g x} (h : GroupsP s g x) {e : check.Entry} (he : e ∈ g.entries.val) :
    check.short.lanes s e.right e.group ⦃ r => Grp r (x e.right.val) e.group.val ⦄ :=
  lanes_spec W _ _ ((h.entries e he).2 _ (by simp)).1 ((h.entries e he).2 _ (by simp)).2.le

/-- Wipes return. -/
theorem blank_P (a : fp.P) : ∃ b, (zeroize.Zeroize.Blanket fp.P.Insts.ZeroizeDefaultIsZeroes).zeroize a = ok b :=
  (spec_imp_exists fp.P.default_spec).imp fun _ h => h.1
theorem blank_sum (a : fp.Sum) : ∃ b, (zeroize.Zeroize.Blanket fp.Sum.Insts.ZeroizeDefaultIsZeroes).zeroize a = ok b :=
  (spec_imp_exists fp.Sum.default_spec).imp fun _ h => h.1
theorem wipe_vec {Z : Type} (i : zeroize.Zeroize Z) (h : ∀ a, ∃ b, i.zeroize a = ok b) (v : alloc.vec.Vec Z) :
    ∃ b, alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize i v = ok b := by
  obtain ⟨m, hm⟩ := each_ok _ h v.val
  exact ⟨_, by simp only [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, hm, bind_tc_ok]; rfl⟩

end Refine.SeedEngine.Batch.Check.Proof.Short
