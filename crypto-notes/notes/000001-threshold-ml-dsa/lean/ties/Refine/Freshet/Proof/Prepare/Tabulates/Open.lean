import Refine.Freshet.Proof.Prepare.Tabulates.Lists
/-! # Keys and masters from the replies of round 8 -/
noncomputable section
namespace Refine.Freshet.Prepare.Tabulate
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare ControlFlow
open Refine.Nilas (Within modQ modB WordsK)
open Refine.RangeKeys (fq Red AllRed rowsOf Wide Gives Replies A64 Strings vget sget vempty vpush vfill vmut dext aext vext less more times
  yes no party_loop upto_succ one_yes one_no mem_upto upto_get upto_ext owned_get nats_get new_val flat_loop take_succ! set_get! idx_get
  get_mem mem_nats flatMap_const bytes_eq_nil range_cut)
open Refine.RangeKeys.Spec (Vals cut zeros seedBytes padFrom robust)
variable {O : Oracles} {g : Group} {grp : shape.Group}


theorem masters_spec [X : Ext] (U : At X O grp g) (x : coordinator.Planned) (hx : CoPlannedGood g x) (a : Usize) (v : alloc.vec.Vec U32)
    (hv : Red v.val) (ha : a.val ≤ 2 ^ 10) (hl : v.val.length = 17 * (a.val + x.plan.passing.val.length))
    (ds ms : alloc.vec.Vec (alloc.vec.Vec U8)) (hd : ds.val = .replicate g.s.n (.new U8)) (hm : ms.val = .replicate g.s.n (.new U8))
    (master : ℕ → Bytes) (em : ∀ i, master i = seedBytes (cut (fq v.val) (17 * (a.val + (nats x.plan.passing.val).idxOf i)) 17))
    (p : ℕ → Bool) (hp : ∀ i, p i = true ↔ ¬ Lists O g (countedOf x.counted) (owned x.openings.val) i (master i)) :
    coordinator.Planned.open_loop1 ⟨0#usize, x.plan.passing.len⟩ x.counted.dealt x.counted.dealers x.counted.deal x.counted.sorted
      x.plan.passing x.plan.makers x.plan.sums x.digest x.openings
      grp.setting.n grp.setting.f grp.setting.t grp.setting.slots grp.setting.degree grp.setting.groups grp.setting.bits grp.setting.span
      grp.setting.nonce_second grp.setting.inverses grp.members grp.basis a v ds ms ⦃ r =>
      Noted x.counted r.1 ((nats x.plan.passing.val).filter p) ∧ r.2.1.val.length = g.s.n ∧ r.2.2.val.length = g.s.n ∧
      (∀ m ∈ r.2.2.val, m.val.length ≤ 51) ∧ ∀ l, 1 ≤ l → l ≤ g.s.n →
        (owned r.2.1.val)[l - 1]! = (if l ∈ nats x.plan.passing.val then (countedOf x.counted).digests g l else []) ∧
        (owned r.2.2.val)[l - 1]! = if l ∈ nats x.plan.passing.val ∧ ¬ p l = true then master l else [] ⦄ := by
  have w := max_eq U.wide
  obtain ⟨p1, p2, p3, p4, -⟩ := passing_facts hx
  have n128 := U.group.setting.ok.2
  have blank : ∀ l, (owned (List.replicate g.s.n (alloc.vec.Vec.new U8)))[l]! = [] := fun l => by
    by_cases c : l < g.s.n
    · rw [getElem!_pos _ _ (by simpa [owned] using c)]; simp [owned]
    · exact getElem!_neg _ _ (by simpa [owned] using c)
  unfold coordinator.Planned.open_loop1
  refine index_loop _ (fun k (r : coordinator.Checking × alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec (alloc.vec.Vec U8)) =>
    Noted x.counted r.1 (((nats x.plan.passing.val).take k).filter p) ∧ r.2.1.val.length = g.s.n ∧ r.2.2.val.length = g.s.n ∧
      (∀ m ∈ r.2.2.val, m.val.length ≤ 51) ∧ ∀ l, 1 ≤ l → l ≤ g.s.n →
        (owned r.2.1.val)[l - 1]! = (if l ∈ (nats x.plan.passing.val).take k then (countedOf x.counted).digests g l else []) ∧
        (owned r.2.2.val)[l - 1]! = if l ∈ (nats x.plan.passing.val).take k ∧ ¬ p l = true then master l else []) _ _ _ _ (by simp)
    ⟨⟨_, rfl, rfl, hx.1.1.2.2.2.2.2.2.1⟩, by simp [hd], by simp [hm],
      fun m c => by rw [hm] at c; rw [List.eq_of_mem_replicate c]; simp, fun l _ _ => by simp only [hd, hm, blank]; simp⟩ ?_ ?_
  · rintro j it it' ⟨c, dv, mv⟩ hj e ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    rw [vec_len_val] at hj
    have jn : j.val < (nats x.plan.passing.val).length := by rwa [nats_length]
    obtain ⟨i, ei⟩ : ∃ i, i = x.plan.passing.val[j.val]! := ⟨_, rfl⟩
    have iv : (nats x.plan.passing.val)[j.val]! = i.val := by rw [ei, nats_get]
    have im : i.val ∈ nats x.plan.passing.val := iv ▸ get_mem jn
    have ix : (nats x.plan.passing.val).idxOf i.val = j.val := iv ▸ idx_get p1 jn
    obtain ⟨u, eu, hu, un⟩ := party_at i (p3 im)
    have i1 := (mem_parties.1 (p3 im)).1
    obtain ⟨s, es, hs⟩ := spec_imp_exists (Refine.RangeKeys.uadd a j (by omega))
    obtain ⟨b, eb, hb⟩ := times _ 17 s (by omega) seed_val
    have hc := h1.ok hx.1
    have ed : ∀ {β : Type} (f : Counted → β), (∀ y S, f { y with dealt := { y.dealt with named := S } } = f y) →
        f (countedOf { x.counted with dealt := c }) = f (countedOf x.counted) := fun f hf => by
      obtain ⟨y, rfl, -⟩ := h1
      exact hf (countedOf x.counted) (nats y.val)
    have ic : i.val ∈ (countedOf { x.counted with dealt := c }).dealers := p2 im
    unfold coordinator.Planned.open_loop1.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, lift, vget x.plan.passing rfl hj, ← ei, es, eb, eu]
    apply spec_bind (Refine.RangeKeys.seed_bytes_spec _ b (by rwa [deref_val]) (by rw [deref_val]; omega)); intro t ht
    rw [deref_val, hb, hs, ← ix, ← em] at ht
    apply spec_bind (digests_spec U.wide U.group hc i ic); rintro d ⟨d1, -⟩
    rw [ed (·.digests g i.val) fun _ _ => rfl] at d1
    apply spec_bind (to_vec_spec d); intro d' hd'
    apply spec_bind (vmut dv u (by omega)); rintro ⟨_, back⟩ ⟨-, hback⟩
    simp only [uncurry_apply_pair]
    apply spec_bind (lists_spec U ⟨{ x.counted with dealt := c }, ⟨_, _, _⟩, _, _⟩ hc hx.2.2 i ic _ (by rw [Short, Refine.RangeKeys.alen]; decide)); intro good hgood
    dsimp only at hgood
    rw [ed (Lists O g · (owned x.openings.val) i.val _) fun _ _ => rfl, to_slice_val, ht] at hgood
    have dig : ∀ l, 1 ≤ l → l ≤ g.s.n → (owned (back d').val)[l - 1]! =
        if l ∈ (nats x.plan.passing.val).take j.val ++ [i.val] then (countedOf x.counted).digests g l else [] := fun l l1 l2 => by
      rw [hback, owned, List.map_set, set_get! _ _ _ (by rw [List.length_map]; omega), hd', d1, hu, ← owned, (h5 l l1 l2).1]
      by_cases z : l = i.val
      · simp [z]
      · rw [if_neg (by omega)]; simp [z]
    have dl : (back d').val.length = g.s.n := by rw [hback, List.length_set, h2]
    rw [take_succ! _ jn, iv, List.filter_append]
    split
    · have np : ¬ p i.val = true := fun z => (hp _).1 z (hgood.1 ‹_›)
      apply spec_bind (to_vec_spec _); intro t' ht'
      rw [to_slice_val] at ht'
      apply spec_bind (vmut mv u (by omega)); rintro ⟨_, back'⟩ ⟨-, hback'⟩
      refine (spec_ok _).2 ⟨_, rfl, by rwa [one_no np, List.append_nil], dl, by rw [hback', List.length_set, h3], fun m c => ?_,
        fun l l1 l2 => ⟨dig l l1 l2, ?_⟩⟩
      · rw [hback'] at c
        exact (List.mem_or_eq_of_mem_set c).elim (h4 m) fun z => by rw [z, ht']; exact t.property.le
      · rw [hback', owned, List.map_set, set_get! _ _ _ (by rw [List.length_map]; omega), ht', ht, hu, ← owned, (h5 l l1 l2).2]
        by_cases z : l = i.val
        · simp [z, np]
        · rw [if_neg (by omega)]; simp [z]
    · have yp : p i.val = true := (hp _).2 fun z => ‹¬ good = true› (hgood.2 z)
      apply spec_bind (h1.more i); intro y hy
      refine (spec_ok _).2 ⟨_, rfl, by rwa [one_yes yp], dl, h3, h4, fun l l1 l2 => ⟨dig l l1 l2, (h5 l l1 l2).2.trans ?_⟩⟩
      by_cases z : l = i.val
      · simp [z, yp]
      · simp [z]
  · rintro it it' ⟨c, dv, mv⟩ e h
    unfold coordinator.Planned.open_loop1.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h⟩

theorem planned_open_spec [X : Ext] (U : At X O grp g) (rs : Strings) (x : coordinator.Planned) (seed : A64) (hx : CoPlannedGood g x)
    (began : (checkingOf x.counted.dealt).Began g O) : coordinator.Planned.open x grp rs seed ⦃ r =>
      Gives stopOf tablingOf (TablingGood g) r ((coPlannedOf x).open O g (owned rs.val) (bytes seed.val)) ⦄ := by
  have w := max_eq U.wide
  obtain ⟨p1, p2, p3, p4, hf⟩ := passing_facts hx
  obtain ⟨hc, ⟨⟨q1, q2, -, q4, -, q6⟩, hr⟩, ho⟩ := id hx
  have hs := U.group.setting
  have n128 := hs.ok.2
  have f42 := hs.ok.sizes.2.1
  have ef := hs.f
  have k16 := (hf.sizes hs.ok).2.2.2.2.2.1
  have l1 : x.plan.makers.val.length = g.s.f + 1 := (nats_length _).symm.trans q1
  have l2 : x.plan.sums.val.length = (shapeOf x.counted.dealt.shape).keys := (List.length_map _).symm.trans q6
  have m1 : x.plan.sums.val.length * x.plan.makers.val.length ≤ 16 * 43 := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨a, ea, ha⟩ := spec_imp_exists (Refine.RangeKeys.umul x.plan.sums.len x.plan.makers.len (by rw [vec_len_val, vec_len_val]; omega))
  rw [vec_len_val, vec_len_val] at ha
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (Refine.RangeKeys.uadd a x.plan.passing.len (by rw [vec_len_val]; omega))
  rw [vec_len_val] at hb
  obtain ⟨n, en, hn⟩ := times _ 17 b (by omega) seed_val
  obtain ⟨m, em, hm⟩ := times 2#usize 2 n (by omega)
  generalize hS : Planned.open O g _ _ _ = S
  unfold Planned.open at hS
  dsimp only [coPlannedOf] at hS
  rw [show (planOf x.plan).sums.length * (planOf x.plan).makers.length = a.val by simp [planOf, ha],
    show 17 * (a.val + (planOf x.plan).passing.length) = n.val by simp [planOf, hn, hb]] at hS
  unfold coordinator.Planned.open
  rw [began_on U hx.1.1 began, bind_tc_ok, if_pos rfl]
  simp only [ea, eb, en, em, lift, bind_tc_ok]
  apply spec_bind (vectors_spec U.group rs n n le_rfl (by omega)); rintro ⟨pts, rows, rest⟩ ⟨v1, v2, v3, -, v5, -, v7, v8⟩
  replace v5 := v5.trans ((List.map_congr_left fun r hr => List.take_of_length_le (v8 r hr).le).trans (List.map_id' _))
  rw [← v1, ← v5] at v7 hS
  rw [← v1] at v2
  rw [← v5] at v8
  simp only [uncurry_apply_pair]
  apply spec_bind (label_coins_spec U.runs U.wide _ m); rintro c ⟨c1, c2, c3⟩
  apply spec_bind (Refine.RangeKeys.robust_spec _ _ grp.setting.f _ n.val
    (by rw [deref_val]; exact ⟨v2.1, fun p hp => ⟨(v2.2 p hp).1, (v2.2 p hp).2.trans n128⟩⟩) (by rwa [deref_val]) (by rwa [deref_val])
    (by omega) (by rw [deref_val, deref_val]; simpa using v7)
    (by rw [deref_val]; exact fun r hr => (Refine.RangeKeys.fq_length _).symm.trans (v8 _ (List.mem_map_of_mem hr)))
    (by rw [deref_val]; omega))
  rintro o ⟨o1, o2⟩
  rw [deref_val, deref_val, deref_val, c3, to_slice_val, hm, ef] at o1
  rw [← o1] at hS
  rcases o with _ | ⟨u, liars⟩
  · simp only [core.option.Option.ok_or, bind_tc_ok, Refine.Nilas.branch_err, Refine.Nilas.residual_eq]
    exact (spec_ok _).2 hS.symm
  obtain ⟨r1, r2, -⟩ := o2 _ rfl
  dsimp only [Option.map] at hS r1 r2
  obtain ⟨s, es, hs'⟩ := times 3#usize 3 shape.SEED (by rw [seed_val]; omega)
  obtain ⟨t, et, -⟩ := times s 51 a (by omega) (by rw [hs', seed_val])
  simp only [core.option.Option.ok_or, bind_tc_ok, Refine.Nilas.branch_ok, uncurry_apply_pair, shape.SEED_LEN, es, et]
  apply spec_bind (opened_bytes_spec u a t r1 (by omega) (by omega)); rintro ops ⟨z1, z2⟩
  apply spec_bind (vfill _ _ grp.setting.n (vec_clone _)); intro ds hds
  apply spec_bind (vfill _ _ grp.setting.n (vec_clone _)); intro ms hms
  rw [hs.n] at hds hms
  apply spec_bind (masters_spec U x hx a u r1 (by omega) (by omega) ds ms hds hms _ (fun _ => rfl) _ fun _ => decide_eq_true_iff)
  rintro ⟨y, dv, mv⟩ ⟨y1, y2, y3, y4, y5⟩
  dsimp only at y1 y2 y3 y4 y5
  simp only [uncurry_apply_pair]
  apply spec_bind (liars_spec y1 liars); intro z hz
  have hz' := hz.ok hc
  obtain ⟨named, rfl, hz, -⟩ := hz
  have ed : owned dv.val = g.s.parties.map fun i => if i ∈ nats x.plan.passing.val then (countedOf x.counted).digests g i else [] :=
    upto_ext (by simp [owned, y2]) fun l l1 l2 => (y5 l l1 l2).1
  apply spec_bind (plan_keys_spec U x.plan _ _ _ _ hf ⟨⟨q1, q2, p1, q4, p3, q6⟩, hr⟩
    (by rw [deref_val]; exact sorted_mono hc.2.2.2.2 (List.Subset.trans q4 p2)) (by rwa [deref_val]) (fun i hi => ?_)
    (by rw [deref_val, z2, ha, l1, l2, Nat.mul_assoc]))
  swap
  · have i1 := mem_parties.1 (p3 (q4 hi))
    have := (hc.1.2.2.2.2.2.2.2 _ (hc.2.2.2.1 i (p2 (q4 hi)))).1
    rw [deref_val, (y5 i i1.1 i1.2).1, if_pos (show i ∈ nats x.plan.passing.val from q4 hi), Counted.digests, List.length_drop, this, Shape.frontLen, Nat.add_sub_cancel_left]
    rfl
  rw [deref_val, deref_val, deref_val, ed, z1]
  generalize hK : Plan.keys O g _ _ _ _ _ = K at hS
  rintro (keys | k) hk
  swap
  · obtain rfl : K = _ := hK.symm.trans hk
    refine (spec_ok _).2 (hS.symm.trans (congrArg (fun N => Except.error (Refine.RangeKeys.Spec.Fault.badLot k.val, N)) (Eq.trans ?_ hz.symm)))
    exact congrArg (fun S => ((countedOf x.counted).noted (S ++ nats liars.val)).dealt.named)
      (List.filter_congr fun _ _ => decide_eq_decide.2 Iff.rfl)
  obtain rfl : K = _ := hK.symm.trans hk.1
  dsimp only
  apply spec_bind (steer_new_spec _ _ U.group.a); intro st hst
  refine (spec_ok _).2 ⟨hS.symm.trans (congrArg Except.ok ?_), ⟨hz', hx.2.1, ho⟩, hk.2, z2.trans_le (by omega), y3, y4, hst⟩
  unfold tablingOf coPlannedOf
  congr 1
  · congr 1
    refine Eq.trans ?_ (congrArg (fun S => ({ countedOf x.counted with dealt :=
      { (countedOf x.counted).dealt with named := S } } : Counted)) hz.symm)
    exact congrArg (fun S => (countedOf x.counted).noted (S ++ nats liars.val))
      (List.filter_congr fun _ _ => decide_eq_decide.2 Iff.rfl)
  · exact z1.symm
  · exact (upto_ext (by simp [owned, y3]) fun l l1 l2 => (y5 l l1 l2).2.trans
      (if_congr (and_congr_right fun _ => by rw [decide_eq_true_iff, not_not]; rfl) rfl rfl)).symm

end Refine.Freshet.Prepare.Tabulate
