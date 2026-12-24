import Refine.MoulinMajorityFull.Proof.ProgramBase
import Refine.MoulinMajorityFull.Proof.ProgramVecCalls
import Refine.MoulinMajorityFull.Proof.ProgramVecGrow
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Prog.Vec
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
open moulin_majority_full.program (Program Wire)
variable {c : program.Program} {m : Prog}

theorem u32_max_ge (x y : U32) : x.val ≤ (core.cmp.impls.OrdU32.max x y).val ∧ y.val ≤ (core.cmp.impls.OrdU32.max x y).val := by
  simp only [core.cmp.impls.OrdU32.max]
  split <;> (constructor <;> scalar_tac)
theorem list_loop_spec (wires : Slice Wire) (b : Std.Array U32 2#usize) (n : Usize) (hn : n.val = wires.val.length) :
    program.Program.list_loop ⟨0#usize, n⟩ wires b ⦃ r =>
      ∀ t < wires.val.length, (wires.val.getD t 0#u32).val ≤ (r.val.getD 1 0#u32).val ⦄ := by
  unfold program.Program.list_loop
  refine Loop.range_loop _ wires.val.length (fun j b => ∀ t < j, (wires.val.getD t 0#u32).val ≤ (b.val.getD 1 0#u32).val)
    _ _ _ hn (by simp) (fun t ht => absurd ht (by simp)) ?_ ?_
  · intro i it it' s hi hnx hI
    unfold program.Program.list_loop.body
    simp only [Loop.next] at hnx
    dsimp only
    simp only [hnx, bind_tc_ok]
    step*
    refine ⟨_, rfl, fun t ht => ?_⟩
    have e4 : ∀ hp, ((Std.Array.make 2#usize [i2, i4] hp).val.getD 1 0#u32) = i4 := fun _ => rfl
    rw [e4]
    have hm := u32_max_ge i3 w1
    rw [← i4_post] at hm
    by_cases htl : t < i.val
    · have := hI t htl
      rw [getD_two _ _ _ (by omega)] at this
      rw [i3_post] at hm
      omega
    · have : t = i.val := by omega
      subst this
      rw [List.getD_eq_getElem _ _ hi, ← w1_post]
      exact hm.2
  · intro it s hnx hI
    unfold program.Program.list_loop.body
    simp only [Loop.next] at hnx
    dsimp only
    simp only [hnx, bind_tc_ok]
    exact ⟨s, rfl, hI⟩

theorem list_spec (h : Is c m) (l : Slice Wire) (pre : m.PreList (l.val.map (·.val))) :
    c.list l ⦃ r => Is r.2 (m.list (l.val.map (·.val))).2 ∧ IsW r.2 r.1 (m.list (l.val.map (·.val))).1 ∧ Ext c r.2 ⦄ := by
  have hL := h.lists
  have hll : c.lists.val.length = m.lists.length := by rw [← hL, List.length_map]
  have hroom := h.room
  have ub := usize_big
  simp only [Prog.PreList, List.length_map] at pre
  unfold program.Program.list
  step*
  · rename_i hb
    have hl0 : l.val = [] := by
      have : l.val.length = 0 := by simpa [Slice.length, b_post] using hb
      exact List.eq_nil_of_length_eq_zero this
    have mm : m.list (l.val.map (·.val)) = (⟨m.lists.length, 0, 1, 1⟩, m) := by
      simp only [Prog.list, hl0, List.map_nil, List.append_nil, List.length_nil]
    rw [mm]
    refine ⟨h, ⟨?_, fun _ x => absurd x (by simp)⟩, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, id⟩
    simp only [wv, at_post]
    rw [cast32 _ (by simp [alloc.vec.Vec.len]; omega)]
    simp [alloc.vec.Vec.len, hll]
  · rename_i hb
    have hl1 : l.val ≠ [] := fun x => hb (by rw [b_post]; simp [Slice.length, x])
    have hlp : 0 < l.val.length := List.length_pos_of_ne_nil hl1
    step with extend_spec Wire.Insts.CoreCloneClone (fun _ => rfl) as ⟨v, hv⟩
    step with list_loop_spec as ⟨bnd, hbnd⟩
    step as ⟨v1, hv1⟩
    step*
    have hvl : v.val.length = c.lists.val.length + l.val.length := by rw [hv, List.length_append]
    have hv1l : v1.val.length = c.bounds.val.length + 1 := by rw [hv1, List.length_append]; rfl
    have hatv : «at».val = c.lists.val.length := by rw [at_post, cast32 _ (by simp [alloc.vec.Vec.len]; omega)]; simp [alloc.vec.Vec.len]
    have g := is_grow h v v1 c.kept (l.val.map (·.val)) [] ⟨_, hv.symm⟩ (by rw [hv, List.map_append, hL])
      ⟨_, hv1.symm⟩ (by rw [List.append_nil, h.kept.1]) h.kept.2 (fun x => ⟨(h.follower x).2, rfl⟩)
      ⟨⟨h.room.1.1, by simp only [List.length_append, List.length_map]; omega, by simpa using h.room.1.2.2⟩, by omega⟩
    rw [List.append_nil] at g
    refine ⟨g, ⟨?_, fun hl0 hn => ?_⟩, ⟨_, hv.symm⟩, ⟨_, hv1.symm⟩, List.prefix_rfl, id⟩
    · have hi3 : i3.val = v.val.length := by rw [i3_post, cast32 _ (by simp [alloc.vec.Vec.len]; omega)]; simp [alloc.vec.Vec.len]
      have hi6 : i6.val = v1.val.length := by
        rw [i6_post, cast32 _ (by simp [alloc.vec.Vec.len]; have := hroom.2; omega)]; simp [alloc.vec.Vec.len]
      simp only [Prog.list, wv, hatv, i4_post, hi3, hvl, hi6, hv1l, List.length_map, hll]
      congr 1; omega
    · have hi3 : i3.val = v.val.length := by rw [i3_post, cast32 _ (by simp [alloc.vec.Vec.len]; omega)]; simp [alloc.vec.Vec.len]
      have hi6 : i6.val = v1.val.length := by
        rw [i6_post, cast32 _ (by simp [alloc.vec.Vec.len]; have := hroom.2; omega)]; simp [alloc.vec.Vec.len]
      have hi4 : i4.val = l.val.length := by rw [i4_post, hi3, hatv, hvl]; omega
      dsimp only at hn ⊢
      simp only [hi6, hi4, hatv] at hn ⊢
      refine ⟨le_rfl, by omega, fun i hi => ?_⟩
      unfold top
      rw [hv1l, Nat.add_sub_cancel, hv1, List.getElem?_append_right (by omega)]
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.map_some, Option.getD_some]
      rw [hv, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
      exact hbnd i hi

theorem concat_inner (h : Is c m) (parts : Slice program.Wires) (p : Usize) (w : program.Wires) (v : Wv)
    (hw : parts.val[p.val]? = some w) (hv : IsW c w v) (hm : m.Made v) (n : Usize) (hn : n.val = v.len)
    (all : alloc.vec.Vec Wire) (hroom : all.val.length + v.len < 2 ^ 32) :
    program.Program.concat_loop0_loop0 ⟨0#usize, n⟩ c parts all p ⦃ r =>
      r.val.map (·.val) = all.val.map (·.val) ++ v.all m.lists ⦄ := by
  have ub := usize_big
  unfold program.Program.concat_loop0_loop0
  refine Loop.range_loop _ v.len (fun j a => a.val.map (·.val) = all.val.map (·.val) ++ (List.range j).map (v.get m.lists))
    _ _ _ hn (by simp) (by simp) ?_ ?_
  · intro i it it' s hi hnx hI
    unfold program.Program.concat_loop0_loop0.body
    simp only [Loop.next] at hnx
    simp only [hnx, bind_tc_ok]
    have hpl : p.val < parts.val.length := by
      rcases List.getElem?_eq_some_iff.1 hw with ⟨hh, -⟩; exact hh
    step as ⟨w', hw'⟩
    have e : w' = w := by rw [hw']; exact Option.some_injective _ (by rw [← List.getElem?_eq_getElem hpl]; exact hw)
    subst e
    step with at_spec h hv hm as ⟨x, hx⟩
    have hsl : s.val.length = all.val.length + i.val := by
      have := congrArg List.length hI; simpa using this
    step as ⟨s', hs'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hs', List.map_append, hI, List.range_succ, List.map_append, List.append_assoc]
    simp [hx]
  · intro it s hnx hI
    unfold program.Program.concat_loop0_loop0.body
    simp only [Loop.next] at hnx
    simp only [hnx, bind_tc_ok]
    exact ⟨s, rfl, by rw [hI]; rfl⟩

theorem flatMap_take_succ {α β : Type} (f : α → List β) (l : List α) (p : ℕ) (hp : p < l.length) :
    (l.take (p + 1)).flatMap f = (l.take p).flatMap f ++ f l[p] := by
  rw [List.take_succ_eq_append_getElem hp, List.flatMap_append]; simp
theorem all_length (lists : List ℕ) (v : Wv) : (v.all lists).length = v.len := by simp [Wv.all]
theorem concat_outer (h : Is c m) (parts : Slice program.Wires) (l : List Wv) (hp : List.Forall₂ (IsW c) parts.val l)
    (hm : ∀ v ∈ l, m.Made v) (hroom : (l.flatMap (·.all m.lists)).length < 2 ^ 32) (n : Usize) (hn : n.val = parts.val.length) :
    program.Program.concat_loop0 ⟨0#usize, n⟩ c parts (alloc.vec.Vec.new Wire) ⦃ r =>
      r.val.map (·.val) = l.flatMap (·.all m.lists) ⦄ := by
  have hl : parts.val.length = l.length := hp.length_eq
  unfold program.Program.concat_loop0
  refine Loop.range_loop _ parts.val.length (fun j a => a.val.map (·.val) = (l.take j).flatMap (·.all m.lists))
    _ _ _ hn (by simp) (by simp) ?_ ?_
  · intro p it it' s hi hnx hI
    unfold program.Program.concat_loop0.body
    simp only [Loop.next] at hnx
    simp only [hnx, bind_tc_ok]
    have hlp : p.val < l.length := by omega
    step as ⟨w, hw'⟩
    have hw : parts.val[p.val]? = some w := by rw [hw']; exact List.getElem?_eq_getElem hi
    have hv : IsW c w l[p.val] := by
      have e := (List.forall₂_iff_get.1 hp).2 p.val hi hlp
      simp only [List.get_eq_getElem] at e
      rw [hw']; exact e
    step with Wires.len_spec hv as ⟨k, hk⟩
    have htl : ((l.take p.val).flatMap (·.all m.lists)).length + l[p.val].len < 2 ^ 32 := by
      have e3 : ((l.take (p.val + 1)).flatMap (·.all m.lists)).length ≤ (l.flatMap (·.all m.lists)).length := by
        conv_rhs => rw [← List.take_append_drop (p.val + 1) l]
        rw [List.flatMap_append, List.length_append]; omega
      rw [flatMap_take_succ _ _ _ hlp, List.length_append, all_length] at e3
      omega
    step with concat_inner h parts p w l[p.val] hw hv (hm _ (List.getElem_mem hlp)) k hk s
      (by rw [← List.length_map (f := fun x : Wire => x.val), hI]; exact htl) as ⟨s', hs'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hs', hI, flatMap_take_succ _ _ _ hlp]
  · intro it s hnx hI
    unfold program.Program.concat_loop0.body
    simp only [Loop.next] at hnx
    simp only [hnx, bind_tc_ok]
    refine ⟨s, rfl, ?_⟩
    rw [hI, hl, List.take_length]
theorem concat_spec (h : Is c m) (parts : Slice program.Wires) (l : List Wv) (hp : List.Forall₂ (IsW c) parts.val l)
    (hm : ∀ v ∈ l, m.Made v) (pre : m.PreList (l.flatMap (·.all m.lists))) :
    c.concat parts ⦃ r => Is r.2 (m.concat l).2 ∧ IsW r.2 r.1 (m.concat l).1 ∧ Ext c r.2 ⦄ := by
  unfold program.Program.concat
  have hr : (l.flatMap (·.all m.lists)).length < 2 ^ 32 := by simp only [Prog.PreList] at pre; omega
  step with concat_outer h parts l hp hm hr as ⟨a, ha⟩
  have e : (alloc.vec.Vec.deref a).val.map (·.val) = l.flatMap (·.all m.lists) := by rw [deref_val]; exact ha
  simp only [Prog.concat]
  rw [← e]
  exact list_spec h _ (by rw [e]; exact pre)

end Refine.MoulinMajorityFull.Prog.Vec
