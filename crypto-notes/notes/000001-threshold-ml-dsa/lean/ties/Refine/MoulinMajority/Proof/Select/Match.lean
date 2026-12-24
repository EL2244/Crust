import Refine.MoulinMajority.Proof.Select.MatchPath
/-! # Disjoint pairs that hold a cover -/
namespace Refine.Moulin.Plan
open Rust moulin_core moulin_majority
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Function

theorem joins_snoc {l : List (U8 × U8)} {u w : U8} {c x : ℕ} :
    Joins (l ++ [(u, w)]) c x ↔ Joins l c x ∨ (u.val = c ∧ w.val = x) ∨ (w.val = c ∧ u.val = x) := by
  simp only [Joins, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
theorem and_zero {U b i : U128} {s : ℕ} (hb : bits b = {s}) (hi : i.val = (U &&& b).val) : i = 0#u128 ↔ s ∉ bits U := by
  rw [← bits_eq_empty, UScalar.eq_of_val_eq hi, bits_and, hb, ← disjoint_iff_inter_eq_empty, disjoint_singleton_right]
theorem outward_add {U : Finset ℕ} {N : ℕ → Finset ℕ} {J : ℕ → ℕ → Prop} {u w : ℕ} (h : ∀ c x, x ∈ N c ↔ c ∈ U ∧ x ∉ U ∧ J c x)
    (hu : u ∈ U) (hw : w ∉ U) (c x : ℕ) : x ∈ update N u (N u ∪ {w}) c ↔
      c ∈ U ∧ x ∉ U ∧ (J c x ∨ (u = c ∧ w = x) ∨ (w = c ∧ u = x)) := by
  by_cases e : c = u
  · subst e; rw [update_self, mem_union, mem_singleton, h]; grind
  · rw [update_of_ne e, h]; grind
theorem outward_spec (U : U128) (l : Slice (U8 × U8)) (h : Plain 128 l.val) :
    select.outward U l ⦃ a => ∀ c x, x ∈ nb a c ↔ c ∈ bits U ∧ x ∉ bits U ∧ Joins l.val c x ⦄ := by
  unfold select.outward select.outward_loop
  refine span_loop _ (fun i a => ∀ c x, x ∈ nb a c ↔ c ∈ bits U ∧ x ∉ bits U ∧ Joins (l.val.take i) c x) _ _ _ _
    (by simp) (by simp [nb_zero, Joins]) ?_ ?_
  · intro k it it' a _ hk hn ha
    have hk' : k.val < l.val.length := by scalar_tac
    unfold select.outward_loop.body
    dsimp only [nextOf] at hn ⊢
    rw [hn]; simp only [bind_tc_ok]
    step as ⟨u, w, huw⟩
    step as ⟨u', w', again⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (huw.trans again.symm)
    clear again
    have hp := h _ (huw ▸ List.getElem_mem hk')
    dsimp only at hp
    have ht : l.val.take (k.val + 1) = l.val.take k.val ++ [(u, w)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk', ← huw]; rfl
    simp only [ht, joins_snoc]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    have e1 := and_zero hi hi1
    have add : ∀ (u w : U8), 1 ≤ u.val → u.val ≤ 128 → 1 ≤ w.val → w.val ≤ 128 → u.val ∈ bits U → w.val ∉ bits U →
        (do let i4 ← select.bit w
            let i5 ← lift (UScalar.cast .Usize u)
            let i6 ← a.index_usize i5
            let i7 ← lift (i6 ||| i4)
            let a' ← a.update i5 i7
            ok (cont (it', a')) : Result (ControlFlow (Span × Std.Array U128 129#usize) (Std.Array U128 129#usize))) ⦃ r =>
          ∃ a', r = cont (it', a') ∧ ∀ c x, x ∈ nb a' c ↔ c ∈ bits U ∧ x ∉ bits U ∧
            (Joins (l.val.take k.val) c x ∨ (u.val = c ∧ w.val = x) ∨ (w.val = c ∧ u.val = x)) ⦄ := by
      intro u w _ _ _ _ hu hw
      step as ⟨i4, hi4⟩
      step with cast8 as ⟨i5, hi5⟩
      step with get128 as ⟨i6, hi6⟩
      step as ⟨i7, hi7⟩
      step as ⟨a', ha'⟩
      refine ⟨_, rfl, ?_⟩
      rw [ha', nb_set a i5 (by omega), UScalar.eq_of_val_eq hi7, bits_or, hi6, hi4, hi5]
      exact outward_add ha hu hw
    by_cases hu : u.val ∈ bits U
    · rw [if_pos (by simpa [e1] using hu)]
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      have e3 := and_zero hi2 hi3
      by_cases hw : w.val ∈ bits U
      · rw [if_neg (by simpa [e3] using hw)]
        step as ⟨i4, hi4⟩
        step as ⟨i5, hi5⟩
        rw [if_pos (by simpa [and_zero hi4 hi5] using hw)]
        step as ⟨i6, hi6⟩
        step as ⟨i7, hi7⟩
        rw [if_neg (by simpa [and_zero hi6 hi7] using hu)]
        simp only [spec_ok, true_and]
        intro c x; rw [ha]; grind
      · rw [if_pos (e3.2 hw)]
        refine spec_mono (add u w (by omega) (by omega) (by omega) (by omega) hu hw) ?_
        rintro _ ⟨a', rfl, ha'⟩; exact ⟨rfl, ha'⟩
    · rw [if_neg (by simpa [e1] using hu)]
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      have e3 := and_zero hi2 hi3
      by_cases hw : w.val ∈ bits U
      · rw [if_pos (by simpa [e3] using hw)]
        step as ⟨i4, hi4⟩
        step as ⟨i5, hi5⟩
        rw [if_pos ((and_zero hi4 hi5).2 hu)]
        refine spec_mono (add w u (by omega) (by omega) (by omega) (by omega) hw hu) ?_
        rintro _ ⟨a', rfl, ha'⟩
        exact ⟨rfl, fun c x => by rw [ha', or_comm (a := w.val = c ∧ _)]⟩
      · rw [if_neg (by simpa [e3] using hw)]
        simp only [spec_ok, true_and]
        intro c x; rw [ha]; grind
  · intro it a hn ha
    unfold select.outward_loop.body
    dsimp only [nextOf] at hn ⊢
    rw [hn]; simp only [bind_tc_ok]
    simpa using ha

theorem mate_loop (lone : alloc.vec.Vec U8) (out : Std.Array U128 129#usize) (hn : (nums lone.val).Nodup)
    (hs : (nums lone.val).toFinset ⊆ Icc 1 128) (hall : ∀ S ⊆ (nums lone.val).toFinset, #S ≤ #(S.biUnion (nb out))) :
    select.matching_loop0 ⟨0#usize, lone.len⟩ lone out (Std.Array.repeat 129#usize 0#u8) (Std.Array.repeat 129#usize 0#u8)
      ⦃ mi => ∃ mo, Mates (nb out) (nums lone.val).toFinset mo (at8 mi) 0 ⦄ := by
  unfold select.matching_loop0
  refine span_loop _ (fun i x => Mates (nb out) (nums (lone.val.take i)).toFinset (at8 x.1) (at8 x.2) 0) _ _ _ _
    (by simp) ⟨by simp, by simp [at8_zero], by simp [at8_zero]⟩ ?_ ?_
  · rintro k it it' ⟨mo, mi⟩ _ hk hx hm
    have hk' : k.val < lone.val.length := by scalar_tac
    dsimp only at hm ⊢
    unfold select.matching_loop0.body
    dsimp only [nextOf] at hx ⊢
    rw [hx]; simp only [bind_tc_ok]
    step as ⟨c, hc⟩
    have ht : lone.val.take (k.val + 1) = lone.val.take k.val ++ [c] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk', ← hc]; rfl
    have hi : (nums (lone.val.take (k.val + 1))).toFinset = insert c.val (nums (lone.val.take k.val)).toFinset := by
      rw [ht]; ext; simp
    have sub : (nums (lone.val.take (k.val + 1))).Sublist (nums lone.val) := (List.take_sublist _ _).map _
    have hsub : insert c.val (nums (lone.val.take k.val)).toFinset ⊆ (nums lone.val).toFinset := by
      rw [← hi]; exact fun x hx => List.mem_toFinset.2 (sub.subset (List.mem_toFinset.1 hx))
    have hnew : c.val ∉ (nums (lone.val.take k.val)).toFinset := by
      have := hn.sublist sub
      rw [ht, nums, List.map_append, List.nodup_append] at this
      exact fun x => this.2.2 _ (List.mem_toFinset.1 x) c.val (by simp) rfl
    step with path_spec (mi := at8 mi) (hD := hsub.trans hs) (hs := hnew) (hm := hm)
      (hall := fun S hS => hall S (hS.trans hsub)) as ⟨fr, p, p0, Z, r, hp, hT⟩
    have h0 : 0 ∉ (nums (lone.val.take k.val)).toFinset := fun x => by simpa using hs (hsub (mem_insert_of_mem x))
    step with augment_spec (hD := hsub.trans hs) (hs := hnew) (hp := hp) (hm := hm.free h0 p0) (ht := hT) as ⟨mo', mi', h'⟩
    rwa [hi]
  · rintro it ⟨mo, mi⟩ hx hm
    dsimp only at hm ⊢
    unfold select.matching_loop0.body
    dsimp only [nextOf] at hx ⊢
    rw [hx]; simp only [bind_tc_ok]
    exact ⟨_, by simpa using hm⟩

theorem join_loop {U : Finset ℕ} {l : List (U8 × U8)} {N : ℕ → Finset ℕ} {mo : ℕ → ℕ} (lone : alloc.vec.Vec U8)
    (mi : Std.Array U8 129#usize) (m : alloc.vec.Vec (U8 × U8)) (h : Plain 128 l) (hn : (nums lone.val).Nodup)
    (hs : ∀ c ∈ nums lone.val, c ≤ 128 ∧ c ∈ U ∧ c ∉ endsOf m.val) (hN : ∀ c x, x ∈ N c → x ∉ U ∧ Joins l c x)
    (hm : Mates N (nums lone.val).toFinset mo (at8 mi) 0) (hl : m.val ⊆ l) (hd : (edges m.val).Pairwise Disjoint)
    (hU : endsOf m.val ⊆ U) :
    select.matching_loop1 ⟨0#usize, lone.len⟩ m lone mi ⦃ r => r.val ⊆ l ∧ (edges r.val).Pairwise Disjoint ∧
      endsOf m.val ∪ (nums lone.val).toFinset ⊆ endsOf r.val ⦄ := by
  unfold select.matching_loop1
  refine span_loop _ (fun i r => r.val ⊆ l ∧ (edges r.val).Pairwise Disjoint ∧ ∀ x, x ∈ endsOf r.val ↔ x ∈ endsOf m.val ∨
    ∃ c ∈ nums (lone.val.take i), x = c ∨ x = at8 mi c) _ _ _ _ (by simp) ⟨hl, hd, by simp⟩ ?_ ?_
  · rintro k it it' r _ hk hx ⟨r1, r2, r3⟩
    have hk' : k.val < lone.val.length := by scalar_tac
    unfold select.matching_loop1.body
    dsimp only [nextOf] at hx ⊢
    rw [hx]; simp only [bind_tc_ok]
    step as ⟨c, hc⟩
    step as ⟨c', hc'⟩
    obtain rfl : c = c' := hc.trans hc'.symm
    have ht : lone.val.take (k.val + 1) = lone.val.take k.val ++ [c] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk', ← hc]; rfl
    have sub : (nums (lone.val.take (k.val + 1))).Sublist (nums lone.val) := (List.take_sublist _ _).map _
    have hcm : c.val ∈ nums lone.val := sub.subset (by rw [ht]; simp)
    have old : ∀ d ∈ nums (lone.val.take k.val), d ∈ nums lone.val ∧ d ≠ c.val := fun d hd => by
      have := hn.sublist sub
      rw [ht, nums, List.map_append, List.nodup_append] at this
      exact ⟨((List.take_sublist _ _).map _).subset hd, this.2.2 _ hd c.val (by simp)⟩
    obtain ⟨c1, c2, c3⟩ := hs _ hcm
    step with cast8 as ⟨i1, hi1⟩
    step with get8 as ⟨p, hp⟩
    rw [hi1] at hp
    obtain ⟨m1, m2, m3⟩ := hm.inner _ (List.mem_toFinset.2 hcm)
    obtain ⟨pU, e, he, hj⟩ := hN _ _ m1
    rw [← hp] at m2 m3 pU hj
    rw [if_pos (by simp; scalar_tac)]
    step as ⟨lo, hlo⟩
    step as ⟨hi, hhi⟩
    have hlen := (h.sub r1).card_endsOf r2
    have hle : #(endsOf r.val) ≤ 128 := by simpa using card_le_card (h.sub r1).endsOf_subset
    step as ⟨r', hr'⟩
    have hlt := h e he
    have ee : (lo, hi) = e := by
      rw [hlo, hhi]; simp only [core.cmp.impls.OrdU8.min, core.cmp.impls.OrdU8.max]
      refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs <;> scalar_tac
    have hedge : ∀ x, x ∈ edge e ↔ x = c.val ∨ x = p.val := fun x => by rw [mem_edge]; omega
    rw [hr', ee]
    refine ⟨List.append_subset.2 ⟨r1, by simpa using he⟩, ?_, fun x => ?_⟩
    · rw [edges, List.map_append, List.pairwise_append]
      refine ⟨r2, by simp, fun a ha b hb => ?_⟩
      obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha
      obtain rfl : b = edge e := by simpa using hb
      refine disjoint_left.2 fun x hxa hxe => ?_
      rcases (r3 x).1 (mem_endsOf.2 ⟨a, ha', hxa⟩) with k | ⟨d, hd, k⟩
      · rcases (hedge x).1 hxe with rfl | rfl
        · exact c3 k
        · exact pU (hU k)
      · obtain ⟨d1, d2⟩ := old d hd
        obtain ⟨n1, -, n3⟩ := hm.inner _ (List.mem_toFinset.2 d1)
        have := (hN _ _ n1).1
        have := (hs _ d1).2.1
        rw [hedge] at hxe; grind
    · rw [ht, mem_endsOf]
      simp only [nums, List.map_append, List.mem_append, List.map_singleton, List.mem_singleton, or_and_right, exists_or,
        exists_eq_left]
      rw [← mem_endsOf, r3, hedge, ← hp, or_assoc]
  · rintro it r hx ⟨r1, r2, r3⟩
    unfold select.matching_loop1.body
    dsimp only [nextOf] at hx ⊢
    rw [hx]; simp only [bind_tc_ok]
    refine ⟨r1, r2, fun x hx => (r3 x).2 ((mem_union.1 hx).imp_right fun k => ⟨x, ?_, .inl rfl⟩)⟩
    simpa using k

/-- The pairs are disjoint, and their ends hold the cover. -/
@[step] theorem matching_spec (U : U128) (l : Slice (U8 × U8)) (h : Plain 128 l.val)
    (hU : MoulinMajority.IsLeastCover (edges l.val).toFinset (bits U)) :
    select.matching U l ⦃ m => m.val ⊆ l.val ∧ (edges m.val).Pairwise Disjoint ∧ bits U ⊆ endsOf m.val ⦄ := by
  unfold select.matching
  step as ⟨i, hi⟩
  step as ⟨v, hv⟩
  have hvl : v.val ⊆ l.val := hv ▸ (amongL_sublist _ _).subset
  step with disjoint_spec (h := by rw [deref_val]; exact h.sub hvl) as ⟨m, hm⟩
  rw [deref_val] at hm
  have hmv : m.val ⊆ v.val := hm ▸ (spaced_sublist _).subset
  have hml : m.val ⊆ l.val := List.Subset.trans hmv hvl
  step with ends_spec (h := by rw [deref_val]; exact h.sub hml) as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨lone, hlone⟩
  step with outward_spec as ⟨out, hout⟩
  have e3 : (nums lone.val).toFinset = bits U \ endsOf m.val := by
    rw [hlone, sort_toFinset, UScalar.eq_of_val_eq hi3, hi2, bits_and_not, hi1, deref_val]
  have hn : (nums lone.val).Nodup := hlone ▸ sort_nodup _ _
  have hO : bits i = Icc 1 128 \ bits U := by rw [hi, bits_not]
  have hin : endsOf m.val ⊆ bits U := fun x hx => by
    obtain ⟨e, he, hx'⟩ := mem_endsOf.1 hx
    have he' := hmv he
    rw [hv, amongL, List.mem_filter, decide_eq_true_eq, hO] at he'
    by_contra k
    exact disjoint_left.1 he'.2 hx' (mem_sdiff.2 ⟨(h.sub hml).endsOf_subset hx, k⟩)
  step with mate_loop (hn := hn) (hs := by rw [e3]; exact sdiff_subset.trans (bits_subset _))
    (hall := by
      rw [e3, hm, hv]
      exact hall hU (fun e _ k => hO ▸ disjoint_sdiff.mono_left k) fun c x a b d => (hout c x).2 ⟨a, b, d⟩) as ⟨mo, mi, hmi⟩
  refine spec_mono (join_loop lone mi m h hn (fun c hc => ?_) (fun c x k => ((hout c x).1 k).2) hmi hml
    (hm ▸ spaced_pairwise _) hin) fun r ⟨r1, r2, r3⟩ => ⟨r1, r2, ?_⟩
  · have := mem_sdiff.1 (e3 ▸ List.mem_toFinset.2 hc)
    exact ⟨(mem_Icc.1 (bits_subset _ this.1)).2, this⟩
  · rwa [e3, union_sdiff_of_subset hin] at r3
end Refine.Moulin.Plan
