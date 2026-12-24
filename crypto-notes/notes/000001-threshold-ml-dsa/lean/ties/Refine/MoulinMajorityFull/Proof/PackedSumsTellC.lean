import Refine.MoulinMajorityFull.Proof.DealAdd
import Refine.MoulinMajorityFull.Proof.PackedSumsCalls
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full
open Refine.MoulinMajorityFull.Turns (span_loop nextOf)
variable {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

def entryAt (L : Laws I m) (streams : List F) (D g : ℕ) (tt : List (List (ZMod m))) (ta : List ℕ) (colV : List (ZMod m)) (t : ℕ) : ZMod m :=
  weighL (tt.getD t []) colV - (streams.map L.val).getD (D * ta.getD t 0 + g) 0

theorem tell_entries_spec (L : Laws I m) (streams : Slice F) (hs : ∀ x ∈ streams.val, L.good x) (D g : Usize)
    (col : secret.Secret (alloc.vec.Vec F)) (hcg : Goods L (show alloc.vec.Vec F from col).val)
    (hcl : (show alloc.vec.Vec F from col).val.length < 2 ^ 32)
    (sa ta : alloc.vec.Vec Usize) (tt : alloc.vec.Vec (alloc.vec.Vec F)) (htt : ∀ v ∈ tt.val, Goods L v.val)
    (hl1 : ta.val.length = sa.val.length) (hl2 : tt.val.length = sa.val.length)
    (hta : ∀ o ∈ ta.val, D.val * o.val + g.val < streams.val.length)
    (N0 : ℕ → ℕ) (nx : alloc.vec.Vec Usize) (hnx : ∀ s (hs : s < nx.val.length), (nx.val[s]).val = N0 s)
    (hsa : ∀ s ∈ sa.val, s.val < nx.val.length) (hsn : (sa.val.map (·.val)).Nodup)
    (ent : alloc.vec.Vec F) (heg : Goods L ent.val)
    (hpos : ∀ s ∈ sa.val, N0 s.val < ent.val.length) (hinj : ∀ s ∈ sa.val, ∀ s' ∈ sa.val, N0 s.val = N0 s'.val → s = s') :
    packed.sums.Layout.tell_loop3_loop1 I { start := 0#usize, «end» := alloc.vec.Vec.len sa } streams D ent nx col g sa ta tt
      ⦃ res => Goods L res.1.val ∧ res.1.val.length = ent.val.length ∧
        (∀ t < sa.val.length, (res.1.val.map L.val).getD (N0 (sa.val.getD t 0#usize).val) 0 =
            entryAt L streams.val D.val g.val (tt.val.map fun v => v.val.map L.val) (ta.val.map (·.val))
              ((show alloc.vec.Vec F from col).val.map L.val) t) ∧
        (∀ n, (∀ t < sa.val.length, N0 (sa.val.getD t 0#usize).val ≠ n) → (res.1.val.map L.val).getD n 0 = (ent.val.map L.val).getD n 0) ∧
        res.2.val.length = nx.val.length ∧
        ∀ s (hs : s < res.2.val.length), (res.2.val[s]).val = N0 s + if s ∈ sa.val.map (·.val) then 1 else 0 ⦄ := by
  set EV := entryAt L streams.val D.val g.val (tt.val.map fun v => v.val.map L.val) (ta.val.map (·.val))
    ((show alloc.vec.Vec F from col).val.map L.val) with hEV
  unfold packed.sums.Layout.tell_loop3_loop1
  refine span_loop _ (fun p (st : alloc.vec.Vec F × alloc.vec.Vec Usize) => Goods L st.1.val ∧ st.1.val.length = ent.val.length ∧
      (∀ t < p, t < sa.val.length → (st.1.val.map L.val).getD (N0 (sa.val.getD t 0#usize).val) 0 = EV t) ∧
      (∀ n, (∀ t < p, t < sa.val.length → N0 (sa.val.getD t 0#usize).val ≠ n) → (st.1.val.map L.val).getD n 0 = (ent.val.map L.val).getD n 0) ∧
      st.2.val.length = nx.val.length ∧
      ∀ s (hs : s < st.2.val.length), (st.2.val[s]).val = N0 s + if s ∈ (sa.val.take p).map (·.val) then 1 else 0)
    _ _ _ _ (by simp) ⟨heg, rfl, fun t h => absurd h (by simp), fun n _ => rfl, rfl, fun s hs => by simp [hnx s hs]⟩ ?_ ?_
  · rintro t it it' ⟨e1, n1⟩ ht en ⟨j1, j2, j3, j4, j5, j6⟩
    simp only [packed.sums.Layout.tell_loop3_loop1.body, en, bind_tc_ok]
    dsimp only at j1 j2 j3 j4 j5 j6 hcg hcl ⊢
    have ht' : t.val < sa.val.length := by simpa using ht
    have hsat : sa.val.getD t.val 0#usize = sa.val[t.val] := List.getD_eq_getElem _ _ ht'
    have hsm : sa.val[t.val] ∈ sa.val := List.getElem_mem ht'
    have hseat := hsa _ hsm
    have hnot : (sa.val[t.val]).val ∉ (sa.val.take t.val).map (·.val) := by
      intro hm
      obtain ⟨y, hy, hyv⟩ := List.mem_map.1 hm
      obtain ⟨j, hj, hjv⟩ := List.mem_take_iff_getElem.1 hy
      have := (hsn.getElem_inj_iff (i := j) (j := t.val) (hi := by simp; omega) (hj := by simp; exact ht')).1
        (by simp only [List.getElem_map]; rw [hjv]; exact hyv)
      omega
    have hoth : ta.val[t.val]'(by omega) ∈ ta.val := List.getElem_mem _
    have hidx := hta _ hoth
    have hmx : streams.val.length ≤ Usize.max := streams.property
    step as ⟨seat, hseat'⟩
    step as ⟨oth, hoth'⟩
    step as ⟨v3, hv3⟩
    have hv3g : Goods L v3.val := htt v3 (by rw [hv3]; exact List.getElem_mem _)
    step as ⟨c4, hc4⟩
    subst hc4
    step with L.dot (alloc.vec.Vec.deref v3) (alloc.vec.Vec.deref c4) (by rw [Check.deref_val]; exact hv3g)
      (by rw [Check.deref_val]; exact hcg) (by rw [Check.deref_val, Check.deref_val]; omega) as ⟨x, hx1, hx2⟩
    have hb : D.val * oth.val ≤ Usize.max := by rw [hoth']; omega
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨y, hy⟩
    step with L.sub x y hx1 (hs y (by rw [hy]; exact List.getElem_mem _)) as ⟨z, hz1, hz2⟩
    have hseatv : seat = sa.val[t.val] := hseat'
    subst hseatv
    have hn1s : (n1.val[(sa.val[t.val]).val]'(by rw [j5]; exact hseat)).val = N0 (sa.val[t.val]).val := by
      rw [j6 _ (by rw [j5]; exact hseat), if_neg hnot]; simp
    have hpos' : N0 (sa.val[t.val]).val < e1.val.length := by rw [j2]; exact hpos _ hsm
    step as ⟨i2, hi2⟩
    have hi2v : i2.val = N0 (sa.val[t.val]).val := by rw [hi2]; exact hn1s
    step as ⟨old, back, hold, hback⟩
    step as ⟨i3, back1, hi3, hback1⟩
    have hi3v : i3.val = N0 (sa.val[t.val]).val := by rw [hi3]; exact hn1s
    step as ⟨i4, hi4⟩
    refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw
      rw [hback, alloc.vec.Vec.set_val_eq] at hw
      rcases List.mem_or_eq_of_mem_set hw with hw | hw
      · exact j1 w hw
      · rw [hw]; exact hz1
    · rw [hback]; simp [j2]
    · intro t' ht1 ht2
      rw [hback, alloc.vec.Vec.set_val_eq]
      by_cases htt : t' = t.val
      · subst htt
        rw [hsat, List.getD_eq_getElem?_getD, List.getElem?_map, ← hi2v, List.getElem?_set_self (by omega)]
        have hxv : L.val x = weighL ((tt.val.map fun v => v.val.map L.val).getD t.val []) (c4.val.map L.val) := by
          rw [hx2, Check.deref_val, Check.deref_val, dotOf_eq_weighL]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega), hv3]; rfl
        have hyv : L.val y = (streams.val.map L.val).getD (D.val * (ta.val.map (·.val)).getD t.val 0 + g.val) 0 := by
          rw [List.getD_eq_getElem?_getD (l := ta.val.map _), List.getElem?_map,
            List.getElem?_eq_getElem (show t.val < ta.val.length by omega)]
          simp only [Option.map_some, Option.getD_some]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx]
          simp [hy, hi1, hi, hoth']
        simp only [Option.map_some, Option.getD_some, hz2, hEV, entryAt]
        rw [hxv, hyv]
      · have hlt : t' < t.val := by omega
        have hne : N0 (sa.val.getD t' 0#usize).val ≠ i2.val := by
          rw [hi2v, List.getD_eq_getElem _ _ ht2]
          intro e
          have := hinj _ (List.getElem_mem ht2) _ hsm e
          have := (hsn.getElem_inj_iff (i := t') (j := t.val) (hi := by simp; exact ht2) (hj := by simp; exact ht')).1 (by simp [this])
          omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_set_ne (Ne.symm hne), ← List.getElem?_map,
          ← List.getD_eq_getElem?_getD]
        exact j3 t' hlt ht2
    · intro n hn
      rw [hback, alloc.vec.Vec.set_val_eq]
      have hne : n ≠ i2.val := by
        rw [hi2v]; intro e; exact hn t.val (Nat.lt_succ_self _) ht' (by rw [hsat, e])
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_set_ne (Ne.symm hne), ← List.getElem?_map,
        ← List.getD_eq_getElem?_getD]
      exact j4 n (fun t' h1 h2 => hn t' (by omega) h2)
    · rw [hback1]; simp [j5]
    · intro s hs'
      subst hback1
      simp only [alloc.vec.Vec.set_val_eq, List.getElem_set]
      have hm : (s ∈ (sa.val.take (t.val + 1)).map (·.val)) ↔ (s ∈ (sa.val.take t.val).map (·.val) ∨ s = (sa.val[t.val]).val) := by
        rw [List.map_take, List.map_take, List.take_add_one, List.getElem?_map, List.getElem?_eq_getElem ht', List.mem_append]
        simp only [Option.map_some, Option.toList_some, List.mem_singleton]
      split_ifs with h1 h2 h3
      · rw [hi4, hi3v]; subst h1; rfl
      · exact absurd (hm.2 (Or.inr h1.symm)) h2
      · rw [j6 s (by simpa using hs'), if_pos ((hm.1 h3).resolve_right (fun e => h1 e.symm))]
      · rw [j6 s (by simpa using hs')]
        have : s ∉ (sa.val.take t.val).map (·.val) := fun x => h3 (hm.2 (Or.inl x))
        rw [if_neg this]
  · rintro it it' ⟨e1, n1⟩ en ⟨j1, j2, j3, j4, j5, j6⟩
    simp only [packed.sums.Layout.tell_loop3_loop1.body, en, bind_tc_ok]
    have e : sa.val.take (alloc.vec.Vec.len sa).val = sa.val := List.take_of_length_le (by simp)
    refine (spec_ok _).2 ⟨_, rfl, j1, j2, fun t ht => j3 t (by simpa using ht) ht,
      fun n hn => j4 n (fun t _ ht => hn t ht), j5, fun s hs => by rw [j6 s hs, e]⟩
end Refine.MoulinMajorityFull.Packed
