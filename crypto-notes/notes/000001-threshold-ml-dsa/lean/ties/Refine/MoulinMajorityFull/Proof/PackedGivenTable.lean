import Refine.MoulinMajorityFull.Proof.PackedCoverOwn
import Refine.MoulinMajorityFull.Proof.PackedGivenDefs
import Refine.MoulinMajorityFull.Proof.PackedGivenWeights
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Finset Refine.MoulinMajorityFull
variable {K : Type} [_root_.Field K]

def tabEntry (seats : List ℕ) (at' : List K) (f x : ℕ) : K := let c := seats.length; let w := at'.length
  let g := x / w / c; let j := x / w % c; let s := x % w
  if turnPlace c j g < f then 0 else weightG (at' ++ ((seats.rotate g).take f).map (Nat.cast : ℕ → K)) s ((seats.getD j 0 : ℕ) : K)
theorem tableL_eq (seats : List ℕ) (at' : List K) (f : ℕ) :
    tableL seats at' f = (List.range (seats.length * seats.length * at'.length)).map (tabEntry seats at' f) := rfl

theorem tab_place {c w g j s : ℕ} (hj : j < c) (hs : s < w) :
    (w * (c * g + j) + s) / w / c = g ∧ (w * (c * g + j) + s) / w % c = j ∧ (w * (c * g + j) + s) % w = s := by
  have hw : 0 < w := by omega
  have hc : 0 < c := by omega
  have e1 : (w * (c * g + j) + s) / w = c * g + j := by rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hs, Nat.add_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, Nat.mul_add_div hc, Nat.div_eq_of_lt hj, Nat.add_zero]
  · rw [e1, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]

theorem fillL_zero_block {N a b : ℕ} (T : ℕ → K) (hab : a ≤ b) (hz : ∀ x, a ≤ x → x < b → T x = 0) :
    fillL N a T = fillL N b T := by
  unfold fillL; apply List.map_congr_left; intro x _
  by_cases h1 : x < a
  · rw [if_pos h1, if_pos (by omega)]
  · rw [if_neg h1]
    by_cases h2 : x < b
    · rw [if_pos h2, hz x (by omega) h2]
    · rw [if_neg h2]

variable [X : Rust.Ext] {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

omit [X : Rust.Ext] in
theorem table_inner_spec (L : Laws I m) (seats : Slice U8) (at' : Slice F) (f count width : Usize)
    (hc : count.val = seats.val.length) (hw : width.val = at'.val.length) (seat_points : alloc.vec.Vec F)
    (hsp : seat_points.val.map L.val = numL (seats.val.map (·.val))) (gsp : Goods L seat_points.val) (g j : Usize)
    (hg : g.val < count.val) (hj : j.val < count.val)
    (hnz : ¬ turnPlace count.val j.val g.val < f.val) (points : alloc.vec.Vec F)
    (hp : points.val.map L.val = at'.val.map L.val ++ (((seats.val.map (·.val)).rotate g.val).take f.val).map (Nat.cast : ℕ → ZMod m))
    (gp : Goods L points.val) (below : alloc.vec.Vec F)
    (hb : below.val.map L.val = (List.range points.val.length).map fun a => (prodOver points.val.length a (fun b =>
        (points.val.map L.val).getD a 0 - (points.val.map L.val).getD b 0))⁻¹) (gb : Goods L below.val)
    (weights : alloc.vec.Vec F) (gW : Goods L weights.val)
    (hWl : weights.val.length = count.val * count.val * width.val)
    (hN : count.val * count.val * width.val ≤ Usize.max)
    (hW : weights.val.map L.val = fillL (count.val * count.val * width.val) (width.val * (count.val * g.val + j.val))
      (tabEntry (seats.val.map (·.val)) (at'.val.map L.val) f.val)) :
    packed.given.GivenTable.new_loop0_loop0_loop0 I ⟨0#usize, width⟩ count width seat_points weights g points below j
      ⦃ r => Goods L r.val ∧ r.val.length = count.val * count.val * width.val ∧
        r.val.map L.val = fillL (count.val * count.val * width.val) (width.val * (count.val * g.val + j.val) + width.val)
          (tabEntry (seats.val.map (·.val)) (at'.val.map L.val) f.val) ⦄ := by
  unfold packed.given.GivenTable.new_loop0_loop0_loop0
  have hpl : points.val.length = at'.val.length + min f.val seats.val.length := by
    have := congrArg List.length hp; simp at this; omega
  have hbl : below.val.length = points.val.length := by have := congrArg List.length hb; simpa using this
  have hspl : seat_points.val.length = seats.val.length := by have := congrArg List.length hsp; simpa [numL] using this
  have hblock : width.val * (count.val * g.val + j.val) + width.val ≤ count.val * count.val * width.val := by
    have : count.val * g.val + j.val + 1 ≤ count.val * count.val := by
      have : count.val * (g.val + 1) ≤ count.val * count.val := Nat.mul_le_mul_left _ hg
      rw [Nat.mul_add, Nat.mul_one] at this; omega
    have := Nat.mul_le_mul_left width.val this
    rw [Nat.mul_add, Nat.mul_one] at this; rw [Nat.mul_comm (count.val * count.val)]; omega
  refine Turns.span_loop _ (fun p (r : alloc.vec.Vec F) => Goods L r.val ∧ r.val.length = count.val * count.val * width.val ∧
    r.val.map L.val = fillL (count.val * count.val * width.val) (width.val * (count.val * g.val + j.val) + p)
      (tabEntry (seats.val.map (·.val)) (at'.val.map L.val) f.val)) _ _ _ _ (by simp) ⟨gW, hWl, by simpa using hW⟩ ?_ ?_
  · intro s it it' r hs en ⟨I1, I2, I3⟩
    simp only [packed.given.GivenTable.new_loop0_loop0_loop0.body, en, bind_tc_ok, alloc.vec.Vec.deref]
    step as ⟨t, ht⟩
    have gt : L.good t := gsp t (by rw [ht]; exact List.getElem_mem _)
    have hsb : s.val < below.val.length := by rw [hbl, hpl]; omega
    step with weight_code_spec L (Slice.from points.val (by scalar_tac)) (Slice.from below.val (by scalar_tac))
      (by simpa [Slice.from_val] using gp) (by simpa [Slice.from_val] using gb) s (by simpa [Slice.from_val] using hsb) t gt
      as ⟨t1, gt1, et1⟩
    have hcg : count.val * g.val + j.val < count.val * count.val := by
      have : count.val * (g.val + 1) ≤ count.val * count.val := Nat.mul_le_mul_left _ hg
      rw [Nat.mul_add, Nat.mul_one] at this; omega
    have hx : width.val * (count.val * g.val + j.val) + s.val < count.val * count.val * width.val := by omega
    have hm1 : count.val * g.val ≤ Usize.max := by
      have : count.val * g.val ≤ count.val * count.val := Nat.mul_le_mul_left _ (by omega)
      have : count.val * count.val ≤ count.val * count.val * width.val ∨ width.val = 0 := by
        rcases Nat.eq_zero_or_pos width.val with h | h
        · exact Or.inr h
        · exact Or.inl (Nat.le_mul_of_pos_right _ h)
      rcases this with h | h
      · omega
      · rw [hw] at h; omega
    step as ⟨i, hi⟩
    have hcc : count.val * count.val ≤ count.val * count.val * width.val := Nat.le_mul_of_pos_right _ (by omega)
    have ha1 : i.val + j.val ≤ Usize.max := by rw [hi]; omega
    step as ⟨i1, hi1⟩
    have hm2 : width.val * i1.val ≤ Usize.max := by rw [hi1, hi]; omega
    step as ⟨i2, hi2⟩
    have ha2 : i2.val + s.val ≤ Usize.max := by rw [hi2, hi1, hi]; omega
    step as ⟨i3, hi3⟩
    have hi3l : i3.val < r.val.length := by rw [hi3, hi2, hi1, hi, I2]; omega
    step as ⟨y, back, hy, hback⟩
    have hi3' : i3.val = width.val * (count.val * g.val + j.val) + s.val := by rw [hi3, hi2, hi1, hi]
    have hv : L.val t1 = tabEntry (seats.val.map (·.val)) (at'.val.map L.val) f.val (width.val * (count.val * g.val + j.val) + s.val) := by
      obtain ⟨e1, e2, e3⟩ := tab_place (c := seats.val.length) (w := at'.val.length) (g := g.val)
        (by rw [← hc]; exact hj) (by rw [← hw]; exact hs)
      unfold tabEntry
      simp only [List.length_map]
      rw [← hc, ← hw] at e1 e2 e3 ⊢
      rw [e1, e2, e3, if_neg (by rw [hc]; simpa [hc] using hnz), ← hp]
      simp only [Slice.from_val] at et1
      unfold weightG belowG
      rw [et1]
      have hbs : L.val (below.val[s.val]'hsb) = (prodOver points.val.length s.val (fun b =>
          (points.val.map L.val).getD s.val 0 - (points.val.map L.val).getD b 0))⁻¹ := by
        have := congrArg (fun l => l.getD s.val 0) hb
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hsb] at this
        simpa [List.getElem?_range (show s.val < points.val.length by omega)] using this
      have htv : L.val t = (((seats.val.map (·.val)).getD j.val 0 : ℕ) : ZMod m) := by
        have := congrArg (fun l => l.getD j.val 0) hsp
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (show j.val < seat_points.val.length by omega)] at this
        rw [ht]; simpa [numL, List.getElem?_eq_getElem (show j.val < seats.val.length by omega)] using this
      rw [hbs, htv]
      simp [prodOver, List.length_map]
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · rw [hback, alloc.vec.Vec.set_val_eq]; intro z hz
      rcases List.mem_or_eq_of_mem_set hz with hz | hz
      · exact I1 z hz
      · exact hz ▸ gt1
    · rw [hback, alloc.vec.Vec.set_val_eq, List.length_set, I2]
    · rw [hback, alloc.vec.Vec.set_val_eq, List.map_set, I3, hi3', hv, fillL_set]; rfl
  · intro it it' r en I
    simp only [packed.given.GivenTable.new_loop0_loop0_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using I⟩

omit [X : Rust.Ext] in
theorem vec_extend_spec {T : Type} (cl : core.clone.Clone T) (hcl : ∀ x, cl.clone x = ok x) (v : alloc.vec.Vec T)
    (s : Slice T) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice cl v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  obtain ⟨s', e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := cl.clone) (s := s) fun x _ => hcl x)
  unfold alloc.vec.Vec.extend_from_slice
  rw [dif_pos h]
  split
  · rename_i h'; rw [Result.match.isOk, e, Result.ok.injEq] at h'; subst h'; simp
  all_goals simp_all

omit [X : Rust.Ext] in
theorem table_middle_spec (L : Laws I m) (seats : Slice U8) (at' : Slice F) (f count width : Usize)
    (hc : count.val = seats.val.length) (hw : width.val = at'.val.length) (seat_points : alloc.vec.Vec F)
    (hsp : seat_points.val.map L.val = numL (seats.val.map (·.val))) (gsp : Goods L seat_points.val) (g : Usize)
    (hg : g.val < count.val) (hcm : count.val ≤ 256) (points : alloc.vec.Vec F)
    (hp : points.val.map L.val = at'.val.map L.val ++ (((seats.val.map (·.val)).rotate g.val).take f.val).map (Nat.cast : ℕ → ZMod m))
    (gp : Goods L points.val) (below : alloc.vec.Vec F)
    (hb : below.val.map L.val = (List.range points.val.length).map fun a => (prodOver points.val.length a (fun b =>
        (points.val.map L.val).getD a 0 - (points.val.map L.val).getD b 0))⁻¹) (gb : Goods L below.val)
    (weights : alloc.vec.Vec F) (gW : Goods L weights.val)
    (hWl : weights.val.length = count.val * count.val * width.val)
    (hN : count.val * count.val * width.val ≤ Usize.max)
    (hW : weights.val.map L.val = fillL (count.val * count.val * width.val) (width.val * (count.val * g.val))
      (tabEntry (seats.val.map (·.val)) (at'.val.map L.val) f.val)) :
    packed.given.GivenTable.new_loop0_loop0 I ⟨0#usize, count⟩ f count width seat_points weights g points below
      ⦃ r => Goods L r.val ∧ r.val.length = count.val * count.val * width.val ∧
        r.val.map L.val = fillL (count.val * count.val * width.val) (width.val * (count.val * (g.val + 1)))
          (tabEntry (seats.val.map (·.val)) (at'.val.map L.val) f.val) ⦄ := by
  unfold packed.given.GivenTable.new_loop0_loop0
  refine Turns.span_loop _ (fun p (r : alloc.vec.Vec F) => Goods L r.val ∧ r.val.length = count.val * count.val * width.val ∧
    r.val.map L.val = fillL (count.val * count.val * width.val) (width.val * (count.val * g.val + p))
      (tabEntry (seats.val.map (·.val)) (at'.val.map L.val) f.val)) _ _ _ _ (by simp) ⟨gW, hWl, by simpa using hW⟩ ?_ ?_
  · intro j it it' r hj en ⟨I1, I2, I3⟩
    have hjc : j.val < count.val := hj
    simp only [packed.given.GivenTable.new_loop0_loop0.body, en, bind_tc_ok]
    have hjm : j.val + count.val ≤ Usize.max := by scalar_tac
    step with is_zero_party_spec count f j g (by omega) hjm as ⟨b, hb'⟩
    split
    · rename_i hz
      have hz' : turnPlace count.val j.val g.val < f.val := by simpa [hb'] using hz
      refine ⟨_, rfl, I1, I2, ?_⟩
      rw [I3]
      rw [show width.val * (count.val * g.val + (j.val + 1)) = width.val * (count.val * g.val + j.val) + width.val by ring]
      apply fillL_zero_block _ (by omega)
      intro x h1 h2
      have hw0 : 0 < width.val := by omega
      obtain ⟨e1, e2, e3⟩ := tab_place (c := seats.val.length) (w := at'.val.length) (g := g.val) (s := x - width.val * (count.val * g.val + j.val))
        (by rw [← hc]; exact hjc) (by rw [← hw]; omega)
      have ex : width.val * (count.val * g.val + j.val) + (x - width.val * (count.val * g.val + j.val)) = x := by omega
      rw [← hc, ← hw, ex] at e1 e2 e3
      unfold tabEntry
      simp only [List.length_map]
      rw [← hc, ← hw, e1, e2, if_pos hz']
    · rename_i hz
      have hz' : ¬ turnPlace count.val j.val g.val < f.val := by simpa [hb'] using hz
      step with table_inner_spec L seats at' f count width hc hw seat_points hsp gsp g j hg hjc hz' points hp gp below hb gb
        r I1 I2 hN (by simpa using I3) as ⟨r', g', l', e'⟩
      refine ⟨_, rfl, g', l', ?_⟩
      rw [e']; congr 1
  · intro it it' r en I
    simp only [packed.given.GivenTable.new_loop0_loop0.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, I.1, I.2.1, ?_⟩
    rw [I.2.2]; congr 1
end Refine.MoulinMajorityFull.Packed
