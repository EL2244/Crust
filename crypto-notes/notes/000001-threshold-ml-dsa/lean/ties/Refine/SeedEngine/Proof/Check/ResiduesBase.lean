import Refine.SeedEngine.Proof.Check.Base
/-! # Groups of residues as elements of F -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof.Residue
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)

/-- The coefficients of r are the lanes of group g of y, with zeros past its end. -/
def Grp (r : fq.F) (y : List Fq) (g : ℕ) : Prop := Red r.val ∧ ∀ a < 11, res r.val[a]! = y.getD (11 * g + a) 0
theorem elF_res (r : fq.F) : elF r = ∑ a ∈ range 11, inF (res r.val[a]!) * genF ^ a := by
  rw [elF_eq]; exact sum_congr rfl fun a _ => by rw [inF_res]
theorem Grp.el {r : fq.F} {y : List Fq} {g : ℕ} (h : Grp r y g) : elF r = ∑ a ∈ range 11, inF (y.getD (11 * g + a) 0) * genF ^ a := by
  rw [elF_res]; exact sum_congr rfl fun a ha => by rw [h.2 a (mem_range.1 ha)]
theorem inF_zero : inF 0 = 0 := map_zero _
theorem lanesF_getD (v : Vec) (i : ℕ) : (checkF.lanes v).getD i 0 = inF (v.qs.getD i 0) := by
  show (v.qs.map inF).getD i 0 = _
  rw [← inF_zero, List.getD_map]
theorem res_getD (l : List U32) (i : ℕ) : (l.map res).getD i 0 = res (l.getD i 0#u32) := by
  rw [show (0 : Fq) = res 0#u32 from by simp [res], List.getD_map]
theorem grp_of {r : fq.F} {v : List U32} {g : ℕ} (hv : Red v) (h : r.val = (v.drop (11 * g)).take 11 ++ List.replicate (11 - (v.length - 11 * g)) 0#u32) :
    Grp r (v.map res) g := by
  refine ⟨fun x hx => ?_, fun a ha => ?_⟩
  · rw [h] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hv x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
    · rw [List.eq_of_mem_replicate hx]; decide
  · rw [res_getD, h]
    congr 1
    by_cases c : 11 * g + a < v.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, c, ha, show a < v.length - 11 * g by omega]
    · rw [List.getD_eq_default _ _ (by omega), List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by simp; omega),
        List.getElem?_replicate, if_pos (by simp; omega)]; rfl

theorem group_spec (W : Words64) (v : Slice U32) (g : Usize) (hv : Red v.val) (hg : 11 * g.val ≤ v.val.length) (hl : v.val.length < 2 ^ 60) :
    check.residues.group v g ⦃ r => Grp r (v.val.map res) g.val ⦄ := by
  have := umax W
  have d := degree_val
  unfold check.residues.group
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
    rw [Array.from_slice_val _ _ (by rw [h2]; simp at l1 ⊢; omega), h2, h1, List.slice, e3, show i5.val - 11 * g.val = 11 by omega,
      show 11 - (v.val.length - 11 * g.val) = 0 by omega]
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
    have l2 : s1.val.length = v.val.length - 11 * g.val := by rw [h1, e6]; simp
    rw [Array.from_slice_val _ _ (by rw [hb]; simp), hb, h2, List.setSlice!]
    simp only [to_slice_val, zero_val, List.take_zero, List.nil_append, List.length_replicate, Nat.sub_zero, Nat.zero_add, List.drop_replicate]
    rw [min_eq_left (by omega), List.take_length, l2, h1, e6, List.take_of_length_le (by simp; omega)]

theorem lanes_spec (W : Words64) {P : Plan} {s x} (hP : Check.All.Base P) (hs : Stands P s x) (w : Wire) (g : Usize)
    (h : HasGroup checkF P w.val g.val) (t : (x.points w.val).There) :
    check.residues.lanes s w g ⦃ r => Grp r (x.points w.val).qs g.val ⦄ := by
  unfold check.residues.lanes
  obtain ⟨h1, h2, h3⟩ := h
  have hc : (node P w.val).count.val < cap := hP.nodes _ h1
  rw [cap_eq] at hc
  refine spec_bind (point_is hs w h1) fun d hd => spec_bind (Batch.Proof.residues_spec d) fun v hv => ?_
  rw [show (node P w.val).ring = .Residue from h2] at hd
  obtain ⟨e, r, l⟩ := hd.residuesIn
  rw [← e, ← hv]
  rw [← hv] at r l
  have : 11 * g.val < (node P w.val).count.val := h3
  exact group_spec W v g r (by rw [l t]; omega) (by rw [l t]; omega)

/-- Lane a of entry number n, in the lists of all lanes. -/
theorem getD_lanes {α : Type} (l : List α) (f : α → ℕ → F) {n a : ℕ} (ha : a < 11) :
    (l.flatMap fun e => (List.range 11).map (f e)).getD (11 * n + a) 0 = if h : n < l.length then f l[n] a else 0 := by
  induction l generalizing n with
  | nil => simp
  | cons e l ih =>
    rw [List.flatMap_cons]
    cases n with
    | zero => rw [List.getD_append _ _ _ _ (by simpa using ha), getD_range_map]; simp [ha]
    | succ n =>
      rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_map, List.length_range, show 11 * (n + 1) + a - 11 = 11 * n + a by omega, ih]
      simp
theorem leftLanes_getD (g : check.Groups fq.F) (x : ℕ → Vec) {n a : ℕ} (ha : a < 11) : (leftLanes checkF elF g x).getD (11 * n + a) 0 =
    if h : n < g.entries.val.length then (g.weights.val.map elF).getD g.entries.val[n].weight.val 0 * genF ^ a *
      inF ((x g.entries.val[n].left.val).qs.getD (11 * g.entries.val[n].group.val + a) 0) else 0 := by
  simp only [← lanesF_getD]; exact getD_lanes _ _ ha
theorem rightLanes_getD (g : check.Groups fq.F) (x : ℕ → Vec) {n a : ℕ} (ha : a < 11) : (rightLanes checkF g x).getD (11 * n + a) 0 =
    if h : n < g.entries.val.length then inF ((x g.entries.val[n].right.val).qs.getD (11 * g.entries.val[n].group.val + a) 0) else 0 := by
  simp only [← lanesF_getD]; exact getD_lanes _ _ ha
/-- Wipes of arrays return. -/
theorem each_ok {Z : Type} (f : Z → Result Z) (h : ∀ a, ∃ b, f a = ok b) (l : List Z) : ∃ m, zeroize.each f l = ok m := by
  induction l with
  | nil => exact ⟨_, rfl⟩
  | cons x l ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨b, hb⟩ := h x
    exact ⟨⟨b :: m.val, by simp [m.property]⟩, by simp only [zeroize.each, hb, hm, bind_tc_ok]⟩
theorem wipe_ok {Z : Type} {N : Usize} (i : zeroize.Zeroize Z) (h : ∀ a, ∃ b, i.zeroize a = ok b) (a : Array Z N) :
    ∃ b, Array.Insts.ZeroizeZeroize.zeroize i a = ok b := by
  obtain ⟨m, hm⟩ := each_ok _ h a.val
  exact ⟨_, by simp only [Array.Insts.ZeroizeZeroize.zeroize, hm, bind_tc_ok]; rfl⟩
theorem wipe_words {N : Usize} (a : Array U32 N) :
    ∃ b, Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes) a = ok b :=
  wipe_ok _ (fun _ => ⟨_, rfl⟩) a
theorem defaultF : fq.F.Insts.CoreDefaultDefault.default = ok fq.F.ZERO := by
  simp [fq.F.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default, fq.F.ZERO]; rfl
theorem wipe_fs {N : Usize} (a : Array fq.F N) :
    ∃ b, Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket fq.F.Insts.ZeroizeDefaultIsZeroes) a = ok b :=
  wipe_ok _ (fun _ => ⟨_, defaultF⟩) a

end Refine.SeedEngine.Batch.Check.Proof
