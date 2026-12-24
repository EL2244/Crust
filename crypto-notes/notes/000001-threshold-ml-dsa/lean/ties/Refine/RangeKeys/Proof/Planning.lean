import Refine.RangeKeys.Proof.Plans
import Refine.RangeKeys.Proof.Placewise
/-! # The coordinator: from the spares to the plan -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open ControlFlow
open Refine.Nilas (label first Within modQ modB Small intVec terms weights bodyBytes padBytes WordsK IntsL IntsK Words byteList)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem rising_facts {S : List ℕ} (h : g.Rising S) : S.Nodup ∧ S.length ≤ g.n := by
  have nd : S.Nodup := h.1.imp ne_of_lt
  exact ⟨nd, by simpa using ((List.subperm_of_subset nd fun i hi => mem_upto.2 (h.2 i hi)).length_le)⟩
theorem filter_mem_length {T : List ℕ} (nd : T.Nodup) (h : ∀ i ∈ T, 1 ≤ i ∧ i ≤ g.n) :
    (g.parties.filter (· ∈ T)).length = T.length :=
  ((List.perm_ext_iff_of_nodup (inside_filter _).1 nd).2 fun i => by
    rw [List.mem_filter, decide_eq_true_eq]; exact ⟨fun c => c.2, fun c => ⟨mem_upto.2 (h i c), c⟩⟩).length_eq
theorem own_get (seed : Bytes) {n j : ℕ} {w : List U32} (hr : Red w) (e : fq w = own O seed n) :
    (w[j]!).val = ((own O seed n)[j]!).val := by rw [← e, fq_get, val_cast (hr.get j)]

theorem besides_spec (named listed : Slice U8) : coordinator.besides named listed ⦃ r =>
    nats r.val = (nats listed.val).filter (· ∉ nats named.val) ∧ r.val.length ≤ listed.val.length ⦄ := by
  have big : listed.val.length ≤ Usize.max := listed.property
  let I (j : ℕ) (o : alloc.vec.Vec U8) : Prop :=
    nats o.val = ((nats listed.val).take j).filter (· ∉ nats named.val) ∧ o.val.length ≤ j
  unfold coordinator.besides coordinator.besides_loop
  refine spec_mono (index_loop _ I (I listed.val.length) 0#usize listed.len _ (by simp) ⟨rfl, by simp⟩ ?_ ?_) fun r h =>
    ⟨by rw [h.1, List.take_of_length_le (by simp)], h.2⟩
  · rintro j it it' o hj e ⟨h1, l1⟩
    have hj' : j.val < listed.val.length := by simpa using hj
    have jn : j.val < (nats listed.val).length := by rwa [nats_length]
    unfold coordinator.besides_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, sget listed rfl hj']
    apply spec_bind (Refine.Nilas.place_of_spec named _)
    rintro p ⟨hp, -⟩
    rw [← nats_get] at hp
    simp only [I, take_succ! _ jn, List.filter_append]
    split
    · apply spec_bind (vpush o _ (by omega))
      rintro o1 ⟨c1, n1⟩
      refine (spec_ok _).2 ⟨_, rfl, ?_, by omega⟩
      rw [one_yes (by exact decide_eq_true (hp.1 (by rename_i y; cases p <;> simp at y ⊢))), c1, nats_append, h1, nats_get]; rfl
    · refine (spec_ok _).2 ⟨_, rfl, ?_, by omega⟩
      rw [one_no (by exact fun c => by rename_i y; rw [hp.2 (of_decide_eq_true c)] at y; simp at y), List.append_nil]; exact h1
  · intro it it' o e h
    unfold coordinator.besides_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem co_plan_spec [X : Ext] (U : Under X O grp g) (rs : Strings) (seed : A64) (x : coordinator.Counted)
    (on : bytes x.opened.group.val = g.mark) (hx : (countedOf x).Ok g) :
    coordinator.Counted.plan x grp rs seed ⦃ r =>
      Goes x coPlannedOf (CoPlannedGood g) r ((countedOf x).plan O g (owned rs.val) (bytes seed.val)) ⦄ := by
  obtain ⟨-, s2, -, -, s5, -⟩ := group_sizes U.group.ok
  have hn := U.group.n
  have hf' := U.group.f
  have w : 2 ^ 62 ≤ Usize.max := U.wide
  have hf : (shapeOf x.opened.shape).Fits g := hx.1.1
  obtain ⟨nd, ld⟩ := rising_facts (show g.Rising (nats x.dealers.val) from hx.2.1)
  rw [nats_length] at ld
  have sp : (shapeOf x.opened.shape).spares ≤ 2048 := by have := hf.2.2.1; have := hf.2.2.2; unfold Shape.spares; omega
  have sv := seed_val
  have tv : shape.SPOT_TESTS.val = 2 := by simp [shape.SPOT_TESTS]
  generalize hS : Counted.plan O g _ _ _ = S
  unfold Counted.plan at hS
  dsimp only at hS
  rw [show (countedOf x).dealers = nats x.dealers.val from rfl, show (countedOf x).opened.shape = shapeOf x.opened.shape from rfl,
    show (countedOf x).deal = bytes x.deal.val from rfl, nats_length] at hS
  unfold coordinator.Counted.plan coordinator.Counted.plan_loop
  rw [on_yes U.group on, bind_tc_ok]
  dsimp only
  simp only [lift, bind_tc_ok]
  apply spec_bind (spares_len_spec _ hf.2.2.2 hf.2.2.1)
  intro i hi
  step as ⟨i1, hi1⟩
  step as ⟨each, he⟩
  have ee : each.val = 17 * (shapeOf x.opened.shape).spares + 2 := by rw [he, hi1, hi, sv, tv]
  have bd : ∀ j ≤ 128, each.val * j ≤ 34818 * 128 := fun j hj => Nat.mul_le_mul (by omega) hj
  have b0 := bd _ (ld.trans s2)
  apply spec_bind (umul each _ (by rw [vec_len_val]; omega))
  intro len hl
  rw [vec_len_val] at hl
  rw [← ee, ← hl] at hS
  apply spec_bind (vectors_spec U.group rs len (by omega))
  rintro ⟨pts, rows⟩ ⟨v1, v2, v3, v4, v5⟩
  rw [← v1] at hS
  obtain ⟨i3, e3, h3⟩ := times 2#usize 2 len (by omega)
  simp only [uncurry_apply_pair, e3, bind_tc_ok]
  step as ⟨i4, hi4⟩
  apply spec_bind (label_coordinator_spec U.runs seed i4)
  rintro dr ⟨d1, d2, d3⟩
  rw [hi4, h3, hn] at d2 d3
  apply spec_bind (vto dr i3 (by omega))
  rintro s ⟨hs, ls⟩
  apply spec_bind (robust_spec _ _ grp.f s len.val (by rwa [deref_val]) (by rwa [deref_val]) (hs ▸ d1.take _) (by omega)
    (by rwa [deref_val, deref_val]) (by rwa [deref_val]) (by omega))
  rintro o ⟨o1, o2⟩
  rw [deref_val, deref_val, hs, fq_take, d3, h3, hf'] at o1
  dsimp only at hS
  rw [← o1] at hS
  rcases o with _ | ⟨op, liars⟩
  · exact stops hS.symm
  obtain ⟨r1, r2, r3⟩ := o2 _ rfl
  dsimp only [Option.map] at hS r1 r2 r3 ⊢
  let Good (i : ℕ) : Prop := (countedOf x).Passes O g i (cut (fq op.val) (each.val * (nats x.dealers.val).idxOf i) each.val)
  let I (j : ℕ) (s : alloc.vec.Vec U8 × alloc.vec.Vec U8) : Prop :=
    nats s.2.val = ((nats x.dealers.val).take j).filter (¬ Good ·) ∧
      nats s.1.val = ((nats x.dealers.val).take j).filter (Good ·) ∧ s.2.val.length ≤ j ∧ s.1.val.length ≤ j
  apply spec_bind (index_loop _ I (I x.dealers.val.length) 0#usize x.dealers.len (_, _) (by simp)
    ⟨rfl, rfl, by simp, by simp⟩ ?_ ?_)
  rotate_left
  · rintro j it it' ⟨ps, nm⟩ hj e ⟨h1, h2, l1, l2⟩
    dsimp only at h1 h2 l1 l2
    have hj' : j.val < x.dealers.val.length := by simpa using hj
    have jn : j.val < (nats x.dealers.val).length := by rwa [nats_length]
    have b1 := Nat.mul_le_mul_left each.val (show j.val + 1 ≤ _ from hj')
    rw [Nat.mul_succ] at b1
    obtain ⟨j1, ej, hj1⟩ := more j (by omega)
    unfold coordinator.Counted.plan_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, vget x.dealers rfl hj', ej]
    apply spec_bind (umul each j (by omega))
    intro a ha
    apply spec_bind (umul each j1 (by rw [hj1, Nat.mul_succ]; omega))
    intro b hb
    rw [hj1, Nat.mul_succ] at hb
    apply spec_bind (vrange op a b each.val (by omega) (by omega))
    rintro t ⟨ht, lt⟩
    apply spec_bind (passes_spec U x hx _ t (nats_get _ _ ▸ get_mem jn) (ht ▸ r1.cut _ _) (by omega))
    intro z hz
    rw [ht, fq_cut, ha, ← nats_get, ← congrArg (each.val * ·) (idx_get nd jn)] at hz
    simp only [I, take_succ! _ jn, List.filter_append]
    split
    · apply spec_bind (vpush ps _ (by omega))
      rintro p1 ⟨c1, n1⟩
      refine (spec_ok _).2 ⟨_, rfl, ?_, ?_, by dsimp only; omega, by dsimp only; omega⟩
      · rw [one_no (by exact fun c => of_decide_eq_true c (hz.1 ‹_›)), List.append_nil]; exact h1
      · rw [one_yes (by exact decide_eq_true (hz.1 ‹_›)), c1, nats_append, h2, nats_get]; rfl
    · apply spec_bind (vpush nm _ (by omega))
      rintro p1 ⟨c1, n1⟩
      refine (spec_ok _).2 ⟨_, rfl, ?_, ?_, by dsimp only; omega, by dsimp only; omega⟩
      · rw [one_yes (by exact decide_eq_true (mt hz.2 ‹_›)), c1, nats_append, h1, nats_get]; rfl
      · rw [one_no (by exact fun c => ‹¬ z = true› (hz.2 (of_decide_eq_true c))), List.append_nil]; exact h2
  · rintro it it' ⟨ps, nm⟩ e h
    unfold coordinator.Counted.plan_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  rintro ⟨ps, fl⟩ ⟨h1, h2, l1, l2⟩
  dsimp only at h1 h2 l1 l2
  rw [List.take_of_length_le (by simp)] at h1 h2
  rw [← h1, ← h2, nats_length] at hS
  simp only [uncurry_apply_pair, vempty, bind_tc_ok]
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ ¬ (nats fl.val ≠ [] ∧
    ¬ Placewise (nats pts.val) (rowsOf rows.val) g.f (nats liars.val) (fq op.val))) ?_ fun sure hsure => ?_
  · split
    · exact (spec_ok _).2 ⟨fun _ c => c.1 (by rw [of_decide_eq_true ‹decide (fl.val = []) = true›]; rfl), fun _ => rfl⟩
    · have ne : nats fl.val ≠ [] := fun c => ‹¬ decide _ = true› (decide_eq_true (by simpa [nats] using c))
      refine spec_mono (exact_spec _ _ grp.f _ _ (by rwa [deref_val]) (by rwa [deref_val]) (by rwa [deref_val]) (by omega)
        (by rwa [deref_val, deref_val]) (by rw [deref_val, deref_val, r2]; exact v5)) fun b hb => ?_
      rw [hb, deref_val, deref_val, deref_val, deref_val, hf', and_iff_right ne, not_not]
  split
  swap
  · exact stops (yes hS (not_not.1 (mt hsure.2 ‹_›)))
  replace hS := no hS (hsure.1 ‹_›)
  apply spec_bind (besides_spec _ _)
  rintro mo ⟨m1, m2⟩
  simp only [deref_val] at m1 m2
  apply spec_bind (extend_spec liars _ (by rw [deref_val]; omega))
  intro nm hnm
  rw [deref_val] at hnm
  rw [← m1, ← nats_append, ← hnm] at hS
  step as ⟨i8, hi8⟩
  split
  · exact stops (yes hS (by scalar_tac))
  have many : g.f + 1 ≤ ps.val.length := by scalar_tac
  replace hS := no hS (by omega)
  apply spec_bind (vfrom dr i3 (by omega))
  rintro t ⟨ht, lt⟩
  apply spec_bind (shuffled_spec _ t (fun j => ((own O (bytes seed.val) (2 * len.val + g.n))[2 * len.val + j]!).val)
    (by rw [deref_val]; omega) fun j _ => by rw [ht, drop_get!, h3, own_get _ d1 d3])
  intro P hP
  rw [deref_val] at hP
  have pm : (nats P.val).Perm (nats ps.val) := hP ▸ shuffled_perm _ _ (by simp)
  rw [← hP] at hS
  have lP : P.val.length = ps.val.length := by simpa using pm.length_eq
  have inP : ∀ i ∈ nats P.val, i ∈ nats x.dealers.val := fun i hi => List.mem_of_mem_filter (h2 ▸ pm.subset hi)
  have ndP : (nats P.val).Nodup := pm.nodup_iff.2 (h2 ▸ nd.filter _)
  have bP : ∀ i ∈ nats P.val, 1 ≤ i ∧ i ≤ g.n := fun i hi => hx.2.1.2 i (inP i hi)
  apply spec_bind (first_of_spec U.group _ (by rw [deref_val]; omega) (by rwa [deref_val]))
  intro K hK
  rw [deref_val] at hK
  have lK : (nats K.val).length = g.f + 1 := by
    rw [hK, filter_mem_length (ndP.sublist (List.take_sublist _ _)) fun i hi => bP i (List.mem_of_mem_take hi), List.length_take,
      nats_length]
    omega
  have inK : ∀ i ∈ nats K.val, i ∈ nats P.val := fun i hi => by
    rw [hK, List.mem_filter, decide_eq_true_eq] at hi; exact List.mem_of_mem_take hi.2
  rw [← hK] at hS
  apply spec_bind (key_sum_spec U x hx _ (by rw [deref_val]; exact fun i hi => inP i (inK i hi)))
  rintro sum ⟨u1, u2⟩
  rw [deref_val] at u2
  rw [← u2] at hS
  apply spec_bind (put_body_spec _ _ _ _ k_val qbits_val (by rw [to_slice_val]; exact sum.property) (by rwa [to_slice_val])
    (by simp; omega))
  intro q0 c0
  rw [to_slice_val, new_val, bytes_nil, List.nil_append] at c0
  have n0 : q0.val.length = 4416 := by rw [← bytes_length, c0, bodyBytes, bitPack, List.length_ofFn]
  rw [nats_length] at lK
  apply spec_bind (dext q0 K (by omega))
  rintro q1 ⟨c1, n1⟩
  apply spec_bind (vpush q1 _ (by omega))
  rintro q2 ⟨c2, n2⟩
  apply spec_bind (dext q2 P (by omega))
  rintro q3 ⟨c3, n3⟩
  apply spec_bind (marks_spec U x hx _ (by rw [deref_val]; omega) (by rwa [deref_val]))
  rintro mk ⟨m1, m2⟩
  rw [deref_val] at m1
  apply spec_bind (dext q3 mk (by omega))
  rintro q4 ⟨c4, n4⟩
  apply spec_bind (label_plan_spec U.runs x.deal _ U.wide (by rw [deref_val]; omega))
  intro dg hdg
  have eq : bytes q4.val = bodyBytes (modQ 6 sum.val) ++ byteList (nats K.val) ++ le 1 (nats P.val).length ++ byteList (nats P.val) ++
      bytes mk.val := by
    rw [c4, c3, c2, bytes_append, c1, c0, byteList_nats, byteList_nats, nats_length, ← vec_len_val P,
      ← small_cast8 P.len (by rw [vec_len_val]; omega), le_one]
    rfl
  refine (spec_ok _).2 ⟨⟨?_, hx, ⟨by rw [← lK]; exact nats_length _, (hK ▸ rising_filter _ : g.Rising (nats K.val)), ndP, inK, inP⟩,
    u1⟩, nofun⟩
  rw [← hS, ← m1, ← eq]
  simp only [coPlannedOf, planOf, hdg, deref_val]

end Refine.RangeKeys
