import Refine.MoulinMajorityFull.Proof.DealAdd
import Refine.MoulinMajorityFull.Proof.PackedSumsCover2
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full
open Refine.MoulinMajorityFull.Turns (span_loop nextOf)
variable {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

theorem pts_add_spec (L : Laws I m) (w g : Usize) (sums : Slice F) (hsg : Goods L sums.val) (ct : ℕ)
    (A : ℕ → ZMod m) (out : secret.Secret (alloc.vec.Vec F)) (next0 : Usize) (cnt : Usize)
    (hcnt : w.val * g.val + cnt.val ≤ ct) (hnext : next0.val + cnt.val ≤ sums.val.length)
    (ho1 : Goods L (show alloc.vec.Vec F from out).val)
    (ho2 : (show alloc.vec.Vec F from out).val.map L.val = (List.range ct).map A) :
    packed.sums.Layout.points_loop1_loop0 I { start := 0#usize, «end» := cnt } w sums out next0 g ⦃ res =>
      Goods L (show alloc.vec.Vec F from res.1).val ∧
      (show alloc.vec.Vec F from res.1).val.map L.val = (List.range ct).map (fun n =>
        if w.val * g.val ≤ n ∧ n < w.val * g.val + cnt.val then A n + (sums.val.map L.val).getD (next0.val + (n - w.val * g.val)) 0
        else A n) ∧ res.2.val = next0.val + cnt.val ⦄ := by
  have hol : (show alloc.vec.Vec F from out).val.length = ct := by have := congrArg List.length ho2; simpa using this
  unfold packed.sums.Layout.points_loop1_loop0
  refine span_loop _ (fun p (st : secret.Secret (alloc.vec.Vec F) × Usize) =>
    Goods L (show alloc.vec.Vec F from st.1).val ∧
    (show alloc.vec.Vec F from st.1).val.map L.val = (List.range ct).map (fun n =>
      if w.val * g.val ≤ n ∧ n < w.val * g.val + p then A n + (sums.val.map L.val).getD (next0.val + (n - w.val * g.val)) 0
      else A n) ∧ st.2.val = next0.val + p) _ _ _ _ (by simp) ⟨ho1, by rw [ho2]; congr 1; funext n; rw [if_neg (by simp)], by simp⟩ ?_ ?_
  · rintro r it it' ⟨o, nx⟩ hr en ⟨j1, j2, j3⟩
    simp only [packed.sums.Layout.points_loop1_loop0.body, en, bind_tc_ok]
    dsimp only at j1 j2 j3
    have hl : (show alloc.vec.Vec F from o).val.length = ct := by have := congrArg List.length j2; simpa using this
    have hpos : w.val * g.val + r.val < ct := by omega
    have hnx : nx.val < sums.val.length := by omega
    have hmx : ct ≤ Usize.max := by rw [← hl]; exact (show alloc.vec.Vec F from o).property
    step as ⟨v, hv⟩
    subst hv
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨t, ht⟩
    step as ⟨t1, ht1⟩
    have hgt : L.good t := j1 _ (by rw [ht]; exact List.getElem_mem _)
    have hgt1 : L.good t1 := hsg _ (by rw [ht1]; exact List.getElem_mem _)
    step with L.add t t1 hgt hgt1 as ⟨t2, hg2, hv2⟩
    step as ⟨v1, dmb, hv1, hdmb⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨old, back, hold, hback⟩
    step as ⟨nx1, hnx1⟩
    subst hv1 hdmb
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · intro y hy
      rw [hback, alloc.vec.Vec.set_val_eq] at hy
      rcases List.mem_or_eq_of_mem_set hy with hy | hy
      · exact j1 y hy
      · rw [hy]; exact hg2
    · rw [hback, alloc.vec.Vec.set_val_eq, List.map_set, j2, range_map_set_val, hi4, hi3]
      congr 1; funext n
      by_cases hq : n = w.val * g.val + r.val
      · subst hq
        rw [if_pos rfl, hv2, if_pos ⟨by omega, by omega⟩]
        have e1 : L.val t = A (w.val * g.val + r.val) := by
          have h := congrArg (·.getD (w.val * g.val + r.val) 0) j2
          have hlv : w.val * g.val + r.val < v1.val.length := by have := hl; simp only at this; omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hpos,
            List.getElem?_eq_getElem hlv, Option.map_some, Option.getD_some,
            show ¬ (w.val * g.val + r.val < w.val * g.val + r.val) by omega, and_false, if_false] at h
          have hi2v : i2.val = w.val * g.val + r.val := by rw [hi2, hi1]
          rw [ht]; simp only [hi2v]; exact h
        have e2 : L.val t1 = (sums.val.map L.val).getD (next0.val + (w.val * g.val + r.val - w.val * g.val)) 0 := by
          rw [ht1, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]
          simp [j3]
        rw [e1, e2]
      · rw [if_neg hq]
        have e : (w.val * g.val ≤ n ∧ n < w.val * g.val + (r.val + 1)) ↔ (w.val * g.val ≤ n ∧ n < w.val * g.val + r.val) := by omega
        simp only [e]
    · rw [hnx1, j3]; ring
  · rintro it it' ⟨o, nx⟩ en ⟨j1, j2, j3⟩
    simp only [packed.sums.Layout.points_loop1_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, j1, j2, j3⟩

omit [Fact m.Prime] in
theorem filter_lt_take (l : List ℕ) (hl : l.Pairwise (· < ·)) (k : ℕ) (hk : k < l.length) :
    l.filter (fun x => decide (x < l[k])) = l.take k := by
  generalize ha : l[k] = a
  conv_lhs => rw [← List.take_append_drop k l]
  rw [List.filter_append, List.drop_eq_getElem_cons hk, List.filter_cons, ha]
  have h1 : (l.take k).filter (fun x => decide (x < a)) = l.take k := by
    rw [List.filter_eq_self]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_take] at hj
    rw [List.getElem_take]
    rw [← ha]; exact decide_eq_true (List.pairwise_iff_getElem.1 hl j k (by omega) hk (by omega))
  have h2 : (l.drop (k + 1)).filter (fun x => decide (x < a)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_drop] at hj
    rw [List.getElem_drop]
    have := List.pairwise_iff_getElem.1 hl k (k + 1 + j) hk (by omega) (by omega)
    rw [← ha]; simp; omega
  rw [h1, h2, if_neg (by simp)]
  simp
end Refine.MoulinMajorityFull.Packed
