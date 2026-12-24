import Refine.MoulinMajorityFull.Proof.DealAdd
import Refine.MoulinMajorityFull.Proof.PackedSumsCalls
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full
open Refine.MoulinMajorityFull.Turns (span_loop nextOf)
variable {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

theorem tell_column_spec (L : Laws I m) (streams : Slice F) (hs : ∀ x ∈ streams.val, L.good x) (D g : Usize)
    (fixing : alloc.vec.Vec Usize) (hfx : ∀ k ∈ fixing.val, D.val * k.val + g.val < streams.val.length)
    (col : secret.Secret (alloc.vec.Vec F)) (hcl : fixing.val.length ≤ (show alloc.vec.Vec F from col).val.length)
    (hcg : Goods L (show alloc.vec.Vec F from col).val) :
    packed.sums.Layout.tell_loop3_loop0 I { start := 0#usize, «end» := alloc.vec.Vec.len fixing } streams D col g fixing
      ⦃ c => (show alloc.vec.Vec F from c).val.length = (show alloc.vec.Vec F from col).val.length ∧
        Goods L (show alloc.vec.Vec F from c).val ∧
        ((show alloc.vec.Vec F from c).val.map L.val).take fixing.val.length =
          fixing.val.map (fun k => (streams.val.map L.val).getD (D.val * k.val + g.val) 0) ⦄ := by
  unfold packed.sums.Layout.tell_loop3_loop0
  refine span_loop _ (fun p (c : secret.Secret (alloc.vec.Vec F)) =>
    (show alloc.vec.Vec F from c).val.length = (show alloc.vec.Vec F from col).val.length ∧
    Goods L (show alloc.vec.Vec F from c).val ∧
    ∀ a < p, ∀ (ha : a < fixing.val.length), ((show alloc.vec.Vec F from c).val.map L.val).getD a 0 =
      (streams.val.map L.val).getD (D.val * (fixing.val[a]).val + g.val) 0) _ _ _ _ (by simp) ⟨rfl, hcg, fun a h => absurd h (by simp)⟩ ?_ ?_
  · rintro a it it' c ha en ⟨j1, j2, j3⟩
    simp only [packed.sums.Layout.tell_loop3_loop0.body, en, bind_tc_ok]
    dsimp only at j1 j2 j3 hcl hcg ⊢
    have ha' : a.val < fixing.val.length := by simpa using ha
    have hidx := hfx _ (List.getElem_mem ha')
    have hmx : streams.val.length ≤ Usize.max := streams.property
    have hb : D.val * (fixing.val[a.val]).val ≤ Usize.max := by omega
    step as ⟨k, hk⟩
    subst hk
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨t, ht⟩
    step as ⟨v1, dmb, hv1, hdmb⟩
    subst hv1 hdmb
    step as ⟨old, back, hold, hback⟩
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · rw [hback]; simp [j1]
    · intro y hy
      rw [hback, alloc.vec.Vec.set_val_eq] at hy
      rcases List.mem_or_eq_of_mem_set hy with hy | hy
      · exact j2 y hy
      · rw [hy, ht]; exact hs _ (List.getElem_mem _)
    · intro b hb' hbl
      rw [hback, alloc.vec.Vec.set_val_eq]
      by_cases hba : b = a.val
      · subst hba
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_set_self (by omega)]
        rw [List.getD_eq_getElem?_getD (l := streams.val.map L.val), List.getElem?_map, List.getElem?_eq_getElem hidx]
        simp [ht, hi2, hi1]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_set_ne (Ne.symm hba)]
        rw [← List.getElem?_map, ← List.getD_eq_getElem?_getD]
        exact j3 b (by omega) hbl
  · rintro it it' c en ⟨j1, j2, j3⟩
    simp only [packed.sums.Layout.tell_loop3_loop0.body, en, bind_tc_ok]
    dsimp only at j1 j2 j3 hcl hcg ⊢
    refine (spec_ok _).2 ⟨_, rfl, j1, j2, ?_⟩
    apply List.ext_getElem
    · simp [j1, hcl]
    · intro a h1 h2
      have ha : a < fixing.val.length := by simpa using h2
      have := j3 a (by simpa using ha) ha
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [j1]; omega)] at this
      simp only [List.getElem_take, Option.getD_some] at this ⊢
      rw [this]; simp
theorem tell_values_spec (L : Laws I m) («at» : Slice F) (col : secret.Secret (alloc.vec.Vec F))
    (hcg : Goods L (show alloc.vec.Vec F from col).val) (hcl : (show alloc.vec.Vec F from col).val.length < 2 ^ 32)
    (g : Usize) (ta : alloc.vec.Vec (alloc.vec.Vec F)) (hta : ∀ v ∈ ta.val, Goods L v.val) (htl : «at».val.length ≤ ta.val.length)
    (vals : secret.Secret (alloc.vec.Vec F)) (hvg : Goods L (show alloc.vec.Vec F from vals).val)
    (hvl : «at».val.length * g.val + «at».val.length ≤ (show alloc.vec.Vec F from vals).val.length) :
    packed.sums.Layout.tell_loop3_loop2 I { start := 0#usize, «end» := Slice.len «at» } «at» vals col g ta ⦃ v =>
      (show alloc.vec.Vec F from v).val.length = (show alloc.vec.Vec F from vals).val.length ∧
      Goods L (show alloc.vec.Vec F from v).val ∧
      ∀ n, ((show alloc.vec.Vec F from v).val.map L.val).getD n 0 =
        if «at».val.length * g.val ≤ n ∧ n < «at».val.length * g.val + «at».val.length then
          weighL ((ta.val.map fun w => w.val.map L.val).getD (n - «at».val.length * g.val) [])
            ((show alloc.vec.Vec F from col).val.map L.val)
        else ((show alloc.vec.Vec F from vals).val.map L.val).getD n 0 ⦄ := by
  unfold packed.sums.Layout.tell_loop3_loop2
  refine span_loop _ (fun p (v : secret.Secret (alloc.vec.Vec F)) =>
    (show alloc.vec.Vec F from v).val.length = (show alloc.vec.Vec F from vals).val.length ∧
    Goods L (show alloc.vec.Vec F from v).val ∧
    ∀ n, ((show alloc.vec.Vec F from v).val.map L.val).getD n 0 =
      if «at».val.length * g.val ≤ n ∧ n < «at».val.length * g.val + p then
        weighL ((ta.val.map fun w => w.val.map L.val).getD (n - «at».val.length * g.val) [])
          ((show alloc.vec.Vec F from col).val.map L.val)
      else ((show alloc.vec.Vec F from vals).val.map L.val).getD n 0) _ _ _ _ (by simp)
    ⟨rfl, hvg, fun n => by rw [if_neg (by simp)]⟩ ?_ ?_
  · rintro p it it' v hp en ⟨j1, j2, j3⟩
    simp only [packed.sums.Layout.tell_loop3_loop2.body, en, bind_tc_ok]
    dsimp only at j1 j2 j3 hvl hvg hcg hcl ⊢
    have hp' : p.val < «at».val.length := by simpa using hp
    have hmx : (show alloc.vec.Vec F from vals).val.length ≤ Usize.max := (show alloc.vec.Vec F from vals).property
    step as ⟨w, hw⟩
    have hwg : Goods L w.val := hta w (by rw [hw]; exact List.getElem_mem _)
    step as ⟨c2, hc2⟩
    subst hc2
    step with L.dot (alloc.vec.Vec.deref w) (alloc.vec.Vec.deref c2) (by rw [Check.deref_val]; exact hwg)
      (by rw [Check.deref_val]; exact hcg) (by rw [Check.deref_val, Check.deref_val]; omega) as ⟨x, hx1, hx2⟩
    step as ⟨v1, dmb, hv1, hdmb⟩
    subst hv1 hdmb
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨old, back, hold, hback⟩
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · rw [hback]; simp [j1]
    · intro y hy
      rw [hback, alloc.vec.Vec.set_val_eq] at hy
      rcases List.mem_or_eq_of_mem_set hy with hy | hy
      · exact j2 y hy
      · rw [hy]; exact hx1
    · intro n
      rw [hback, alloc.vec.Vec.set_val_eq]
      have hi2v : i2.val = «at».val.length * g.val + p.val := by rw [hi2, hi1]; simp
      by_cases hn : n = «at».val.length * g.val + p.val
      · subst hn
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, hi2v, List.getElem?_set_self (by rw [j1]; omega)]
        rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
        simp only [Option.map_some, Option.getD_some, hx2, Check.deref_val, dotOf_eq_weighL]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega), hw]; rfl
      · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_set_ne (by rw [hi2v]; exact Ne.symm hn)]
        rw [← List.getElem?_map, ← List.getD_eq_getElem?_getD, j3 n]
        have e : («at».val.length * g.val ≤ n ∧ n < «at».val.length * g.val + (p.val + 1)) ↔
            («at».val.length * g.val ≤ n ∧ n < «at».val.length * g.val + p.val) := by omega
        simp only [e]
  · rintro it it' v en ⟨j1, j2, j3⟩
    simp only [packed.sums.Layout.tell_loop3_loop2.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, j1, j2, fun n => ?_⟩
    rw [j3 n]; simp
end Refine.MoulinMajorityFull.Packed
