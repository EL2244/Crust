import Refine.MoulinMajorityFull.Proof.PackedCoverLoops
import Refine.MoulinMajorityFull.Proof.PackedCoverOwn
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Finset Refine.MoulinMajorityFull
variable [X : Rust.Ext] {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

omit [X : Rust.Ext] in
theorem cover_own_spec (L : Laws I m) (ties : Slice F) (k : Usize) (mine parts : alloc.vec.Vec F) (ov : F)
    (own told : alloc.vec.Vec F) (dl : Usize) (hk : 1 ≤ k.val) (hP : Goods L parts.val) (hPl : k.val * dl.val ≤ parts.val.length)
    (hM : Goods L mine.val) (hMl : mine.val.length = k.val) (hT : Goods L ties.val) (hTl : k.val * dl.val ≤ ties.val.length)
    (hov : L.good ov) (hO : Goods L own.val) (hOl : own.val.length = dl.val) (htg : Goods L told.val)
    (htl : told.val.length = (k.val - 1) * dl.val)
    (hO0 : own.val.map L.val = List.replicate dl.val 0) (ht0 : told.val.map L.val = List.replicate ((k.val - 1) * dl.val) 0) :
    packed.cover.cover_loop2 I ⟨0#usize, dl⟩ ties k mine parts ov own told ⦃ r =>
      Goods L r.1.val ∧ Goods L r.2.val ∧
      r.1.val.map L.val = (List.range dl.val).map (ownAt (parts.val.map L.val) (ties.val.map L.val) (L.val ov) k.val) ∧
      r.2.val.map L.val = (List.range ((k.val - 1) * dl.val)).map (toldAt (parts.val.map L.val) (mine.val.map L.val)
        (ties.val.map L.val) (ownAt (parts.val.map L.val) (ties.val.map L.val) (L.val ov) k.val) k.val) ⦄ := by
  unfold packed.cover.cover_loop2
  have fz : ∀ N (T : ℕ → ZMod m), fillL N 0 T = List.replicate N 0 := by
    intro N T; unfold fillL; simp [List.map_const']
  refine Turns.span_loop _ (fun p (x : alloc.vec.Vec F × alloc.vec.Vec F) => Goods L x.1.val ∧ Goods L x.2.val ∧
    x.1.val.length = dl.val ∧ x.2.val.length = (k.val - 1) * dl.val ∧
    x.1.val.map L.val = fillL dl.val p (ownAt (parts.val.map L.val) (ties.val.map L.val) (L.val ov) k.val) ∧
    x.2.val.map L.val = fillL ((k.val - 1) * dl.val) ((k.val - 1) * p) (toldAt (parts.val.map L.val) (mine.val.map L.val)
      (ties.val.map L.val) (ownAt (parts.val.map L.val) (ties.val.map L.val) (L.val ov) k.val) k.val)) _ _ _ _ (by simp)
    ⟨hO, htg, hOl, htl, by rw [hO0]; simp [fz], by rw [ht0]; simp [fz]⟩ ?_ ?_
  · rintro g it it' ⟨own, told⟩ hg en ⟨I1, I2, I3, I4, I5, I6⟩
    dsimp only at I1 I2 I3 I4 I5 I6
    have hkg : k.val * (g.val + 1) ≤ k.val * dl.val := Nat.mul_le_mul_left _ hg
    have hkg' : k.val * g.val < k.val * (g.val + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    simp only [packed.cover.cover_loop2.body, en, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDeref.deref,
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨i, hi⟩
    step as ⟨t, ht⟩
    step as ⟨i1, hi1⟩
    step as ⟨t1, ht1⟩
    have gt : L.good t := hT t (by rw [ht]; exact List.getElem_mem _)
    have gt1 : L.good t1 := hP t1 (by rw [ht1]; exact List.getElem_mem _)
    step with L.sub t t1 gt gt1 as ⟨t2, g2, e2⟩
    step with L.mul ov t2 hov g2 as ⟨t3, g3, e3⟩
    step as ⟨x, back, hx, hback⟩
    have hv : L.val t3 = ownAt (parts.val.map L.val) (ties.val.map L.val) (L.val ov) k.val g.val := by
      have b1 : i.val < ties.val.length := by omega
      have b2 : i1.val < parts.val.length := by omega
      rw [e3, e2, ht, ht1]; unfold ownAt
      rw [show k.val * g.val = i.val from hi.symm]
      have e11 : i1 = i := UScalar.eq_of_val_eq (by rw [hi1, hi])
      subst e11
      simp [List.getD_eq_getElem?_getD, b1, b2]
    have hgl : g.val < own.val.length := by omega
    have hown : (back t3).val = own.val.set g.val t3 := by rw [hback, alloc.vec.Vec.set_val_eq]
    have gown : Goods L (back t3).val := by
      rw [hown]; intro z hz
      rcases List.mem_or_eq_of_mem_set hz with hz | hz
      · exact I1 z hz
      · exact hz ▸ g3
    have hget : (back t3).val[g.val]'(by rw [hown, List.length_set]; exact hgl) = t3 := by
      simp only [hown, List.getElem_set_self]
    step with cover_told_spec L ties k mine parts (back t3) told g dl.val
      (ownAt (parts.val.map L.val) (ties.val.map L.val) (L.val ov) k.val) hk hg hP hPl hM hMl hT hTl gown
      (by rw [hown, List.length_set]; exact hgl) (by rw [hget, hv]) I2 (by rw [I6]) as ⟨told1, gt1', et1⟩
    refine ⟨_, rfl, gown, gt1', by rw [hown, List.length_set, I3], ?_, ?_, et1⟩
    · have := congrArg List.length et1; simpa [fillL_length] using this
    · rw [hown, List.map_set, I5, hv, fillL_set]
  · rintro it it' ⟨own, told⟩ en ⟨I1, I2, I3, I4, I5, I6⟩
    simp only [packed.cover.cover_loop2.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, I1, I2, ?_, ?_⟩
    · rw [I5, fillL_all]
    · rw [I6, fillL_all]

@[step] theorem cover_spec (L : Laws I m) (dealers : Slice U8) (hn : (dealers.val.map (·.val)).Nodup) (dealer : U8)
    (streams ties slots : Slice F) (hs : Goods L streams.val) (ht : Goods L ties.val) (hl : Goods L slots.val)
    (hm : dealers.val.length ≤ 256)
    (hlen : (dealers.val.length - 1) * (ties.val.length / slots.val.length) ≤ streams.val.length) :
    packed.cover.cover I dealers dealer streams ties slots ⦃ c =>
      let ds := dealers.val.map (·.val); let k := slots.val.length; let D := ties.val.length / k
      let pts : List (ZMod m) := numL ds; let me := ds.idxOf dealer.val
      Goods L c.own.val ∧ Goods L c.told.val ∧
      if dealer.val ∈ ds ∧ k ≠ 0 then
        c.own.val.map L.val = (List.range D).map (ownL pts me k D (streams.val.map L.val) (ties.val.map L.val)
          (slots.val.map L.val)) ∧
        c.told.val.map L.val = (List.range ((k - 1) * D)).map (toldCL pts me k D (streams.val.map L.val)
          (ties.val.map L.val) (slots.val.map L.val))
      else c.own.val = [] ∧ c.told.val = [] ⦄ := by
  have hds : (dealers.val.map (·.val)).length = dealers.val.length := by simp
  unfold packed.cover.cover
  step with cover_loop0_spec dealers hn dealer as ⟨me, hme⟩
  split
  · rename_i e
    have hnot : dealer.val ∉ dealers.val.map (·.val) := by
      intro h; have := List.idxOf_lt_length_of_mem h; rw [← hme, e] at this; simp at this
    simp only [secret.Secret.new, bind_tc_ok, spec_ok]
    refine ⟨by simp [Goods, alloc.vec.Vec.new], by simp [Goods, alloc.vec.Vec.new], ?_⟩
    rw [if_neg (fun h => hnot h.1)]; simp [alloc.vec.Vec.new]
  · rename_i e
    have hmem : dealer.val ∈ dealers.val.map (·.val) := by
      by_contra h; apply e; apply UScalar.eq_of_val_eq; rw [hme, List.idxOf_eq_length h, hds]; simp
    have hmel : me.val < dealers.val.length := by rw [hme, ← hds]; exact List.idxOf_lt_length_of_mem hmem
    split
    · rename_i ek
      have hk0 : slots.val.length = 0 := by have := congrArg UScalar.val ek; simpa using this
      simp only [secret.Secret.new, bind_tc_ok, spec_ok]
      refine ⟨by simp [Goods, alloc.vec.Vec.new], by simp [Goods, alloc.vec.Vec.new], ?_⟩
      rw [if_neg (fun h => h.2 hk0)]; simp [alloc.vec.Vec.new]
    · rename_i ek
      have hk0 : slots.val.length ≠ 0 := fun h => ek (UScalar.eq_of_val_eq (by simpa using h))
      simp only [secret.Secret.new, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut]
      step as ⟨dl, hdl⟩
      step with points_numbers_spec L dealers as ⟨pts, gpts, hpts⟩
      have hptl : pts.val.length = (Slice.len dealers).val := by
        have := congrArg List.length hpts; simp [numL] at this; simpa using this
      step with cover_weights_spec L slots hl (Slice.len dealers) me (by simpa using hmel) pts gpts hptl
        (alloc.vec.Vec.with_capacity (alloc.vec.Vec F) (Slice.len slots)) (alloc.vec.Vec.with_capacity F (Slice.len slots))
        (by simp [alloc.vec.Vec.with_capacity]) (by simp [alloc.vec.Vec.with_capacity]) as ⟨W, M, gW, hW, gM, hM⟩
      have hkl : (Slice.len slots).val = slots.val.length := by simp
      have hml : (Slice.len dealers).val = dealers.val.length := by simp
      have hkD : slots.val.length * dl.val ≤ ties.val.length := by
        rw [hdl]; simp; exact Nat.mul_div_le _ _
      step as ⟨i1, hi1⟩
      obtain ⟨z, ez0, gz, ez⟩ := spec_imp_exists L.zero
      simp only [ez0, bind_tc_ok]
      step with alloc.vec.from_elem_spec _ z i1 (L.clone z) as ⟨v, hv, hvl⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨s, hs'⟩
      simp only [Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
      have hsl : s.val = (streams.val).take ((dealers.val.length - 1) * dl.val) := by
        rw [hs', hi3, hi2, hml]; simp [List.slice]
      have gs : Goods L s.val := fun x hx => hs x (by rw [hsl] at hx; exact List.mem_of_mem_take hx)
      have hsl' : s.val.length = (dealers.val.length - 1) * dl.val := by
        have hdl' : dl.val = ties.val.length / slots.val.length := by rw [hdl]; simp
        rw [hsl, List.length_take, hdl']; exact Nat.min_eq_left hlen
      have gW' : ∀ w ∈ (alloc.vec.Vec.deref W).val, Goods L w.val := by simpa [alloc.vec.Vec.deref] using gW
      have hWl : W.val.length = slots.val.length := by have := congrArg List.length hW; simpa using this
      have gv : Goods L v.slice.val := fun x hx => by
        have : x ∈ v.val := hx
        rw [hv] at this; rw [List.eq_of_mem_replicate this]; exact gz
      step with points_mix_spec L s dl (alloc.vec.Vec.deref W) v.slice (Array.make 2#usize [slots.len, 1#usize] (by simp))
        gs gW' gv (by rw [hsl']; have : (dealers.val.length - 1) * dl.val / dl.val ≤ dealers.val.length - 1 :=
          Nat.div_le_of_le_mul (by rw [Nat.mul_comm]); omega)
        (by rw [hsl']; have : (dealers.val.length - 1) * dl.val / dl.val ≤ dealers.val.length - 1 :=
          Nat.div_le_of_le_mul (by rw [Nat.mul_comm]); scalar_tac)
        (by
          intro g hg r hr
          simp [alloc.vec.Vec.deref] at hr
          simp [Array.make]
          have : slots.val.length * g.succ ≤ slots.val.length * dl.val := Nat.mul_le_mul_left _ hg
          rw [Nat.mul_succ] at this; scalar_tac)
        as ⟨s3, h3l, g3, e3⟩
      have hMl : M.val.length = slots.val.length := by have := congrArg List.length hM; simpa using this
      step as ⟨t1, ht1⟩
      have gt1 : L.good t1 := gM t1 (by rw [ht1]; exact List.getElem_mem _)
      step with L.inv t1 gt1 as ⟨ov, gov, eov⟩
      step with alloc.vec.from_elem_spec _ z dl (L.clone z) as ⟨v2, hv2, hv2l⟩
      step as ⟨i4, hi4⟩
      have hk1 : 1 ≤ slots.val.length := Nat.one_le_iff_ne_zero.2 hk0
      have hdl' : dl.val = ties.val.length / slots.val.length := by rw [hdl]; simp
      have hi5m : i4.val * dl.val ≤ Usize.max := by
        have : i4.val * dl.val ≤ slots.val.length * dl.val := Nat.mul_le_mul_right _ (by rw [hi4]; simp)
        scalar_tac
      step as ⟨i5, hi5⟩
      step with alloc.vec.from_elem_spec _ z i5 (L.clone z) as ⟨told, htd, htdl⟩
      have hvs : (v.slice).val = v.val := rfl
      have hs3l : s3.val.length = slots.val.length * dl.val := by rw [h3l, hvs, hv, List.length_replicate, hi1]; simp
      have hi5' : i5.val = (slots.val.length - 1) * dl.val := by rw [hi5, hi4]; simp
      step with cover_own_spec L ties (Slice.len slots) M ⟨s3⟩ ov v2 told dl (by simpa using hk1) g3
        (by show _ ≤ s3.val.length; rw [hs3l]; simp) gM (by simpa using hMl) ht (by simpa using hkD) gov
        (fun x hx => by rw [hv2] at hx; rw [List.eq_of_mem_replicate hx]; exact gz) (by simp [hv2])
        (fun x hx => by rw [htd] at hx; rw [List.eq_of_mem_replicate hx]; exact gz) (by simp [htd, hi5'])
        (by simp [hv2, ez]) (by simp [htd, ez, hi5']) as ⟨own1, told1, go1, gt1', eo1, et1⟩
      refine ⟨go1, gt1', ?_⟩
      rw [if_pos ⟨hmem, hk0⟩]
      have hapart : MixApart dl.val slots.val.length slots.val.length 1 := by
        intro g r g' r' hg hr hg' hr' e
        have hk : 0 < slots.val.length := by omega
        have a1 := congrArg (· / slots.val.length) e
        have a2 := congrArg (· % slots.val.length) e
        simp only [Nat.one_mul] at a1 a2
        rw [Nat.mul_add_div hk, Nat.mul_add_div hk, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hr'] at a1
        rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] at a2
        exact ⟨by simpa using a1, a2⟩
      have hpts' : pts.val.map L.val = numL (dealers.val.map (·.val)) := hpts
      have hml' : (numL (dealers.val.map (·.val)) : List (ZMod m)).length = dealers.val.length := by simp [numL]
      have hpart : ∀ g < dl.val, ∀ s < slots.val.length,
          (s3.val.map L.val).getD (slots.val.length * g + s) 0 =
            partL (numL (dealers.val.map (·.val))) me.val dl.val (streams.val.map L.val)
              ((slots.val.map L.val).getD s 0) g := by
        intro g hg s' hs
        have hlt : slots.val.length * g + s' < slots.val.length * dl.val := by
          have : slots.val.length * (g + 1) ≤ slots.val.length * dl.val := Nat.mul_le_mul_left _ hg
          rw [Nat.mul_add, Nat.mul_one] at this; omega
        rw [e3]
        have hx := mixL_getD_at (s.val.map L.val) dl.val ((alloc.vec.Vec.deref W).val.map fun w => w.val.map L.val)
          (v.slice.val.map L.val) slots.val.length 1 (by simpa [alloc.vec.Vec.deref, hWl] using hapart) hg
          (by simpa [alloc.vec.Vec.deref, hWl] using hs) (by simp [hvs, hv, hi1]; simpa using hlt)
        simp only [Nat.one_mul] at hx
        change (mixL (s.val.map L.val) dl.val ((alloc.vec.Vec.deref W).val.map fun w => w.val.map L.val)
          (v.slice.val.map L.val) (Slice.len slots).val (1#usize).val).getD _ 0 = _
        rw [hkl, show (1#usize).val = 1 from rfl, hx]
        unfold partL
        have hWd : (alloc.vec.Vec.deref W).val = W.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
        have hws : ((alloc.vec.Vec.deref W).val.map fun w => w.val.map L.val).getD s' [] =
            (lagrL (numL (dealers.val.map (·.val))) ((slots.val.map L.val).getD s' 0)).eraseIdx me.val := by
          rw [hWd, hW, hpts']; simp [List.getD_eq_getElem?_getD, hs]
        have hcol : s.val.map L.val =
            (streams.val.map L.val).take (((numL (dealers.val.map (·.val)) : List (ZMod m)).length - 1) * dl.val) := by
          rw [hml', hsl, List.map_take]
        rw [hws, hcol]
      have hMv : ∀ s' < slots.val.length, (M.val.map L.val).getD s' 0 =
          (lagrL (numL (dealers.val.map (·.val))) ((slots.val.map L.val).getD s' 0)).getD me.val 0 := by
        intro s' hs; rw [hM, ← hpts']; simp [List.getD_eq_getElem?_getD, hs]
      have hov' : L.val ov = ((lagrL (numL (dealers.val.map (·.val))) ((slots.val.map L.val).getD 0 0)).getD me.val 0)⁻¹ := by
        rw [eov, ht1, ← hMv 0 (by omega)]
        simp [List.getD_eq_getElem?_getD, show 0 < M.val.length by omega]
      have hown : ∀ g < dl.val, ownAt (s3.val.map L.val) (ties.val.map L.val) (L.val ov) slots.val.length g =
          ownL (numL (dealers.val.map (·.val))) me.val slots.val.length dl.val (streams.val.map L.val)
            (ties.val.map L.val) (slots.val.map L.val) g := by
        intro g hg
        have h0 := hpart g hg 0 (by omega)
        simp only [Nat.add_zero] at h0
        unfold ownAt ownL; rw [hov', h0]
      have hs3v : ((⟨s3⟩ : alloc.vec.Vec F).val.map L.val) = s3.val.map L.val := rfl
      rw [hs3v, hkl] at eo1 et1
      rw [← hdl', ← hme]
      refine ⟨?_, ?_⟩
      · rw [eo1]; apply List.map_congr_left; intro g hg; simp at hg; exact hown g hg
      · rw [et1]; apply List.map_congr_left; intro n hn; simp at hn
        have hk2 : 0 < slots.val.length - 1 := by
          rcases Nat.eq_zero_or_pos (slots.val.length - 1) with h | h
          · rw [h, Nat.zero_mul] at hn; omega
          · exact h
        have hg : n / (slots.val.length - 1) < dl.val := by
          rw [Nat.div_lt_iff_lt_mul hk2, Nat.mul_comm]; exact hn
        have hs2 : n % (slots.val.length - 1) + 1 < slots.val.length := by
          have := Nat.mod_lt n hk2; omega
        unfold toldAt toldCL
        simp only []
        rw [hpart _ hg _ hs2, hMv _ hs2, hown _ hg]
end Refine.MoulinMajorityFull.Packed
