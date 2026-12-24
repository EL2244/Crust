import Refine.Freshet.Proof.Prepare.Judges.Settle
/-! # The loops of the second decision -/
noncomputable section
namespace Refine.Freshet.Prepare.Judges
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare ControlFlow
open Refine.Nilas (Within modQ Words WordsK bodyBytes byteList branch_ok branch_err residual_eq)
open Refine.RangeKeys (fq Red AllRed rowsOf Wide Gives Moves A64 Strings vget sget vpush vfill vrange srange vfrom vto vmut umul uadd
  less more times nats_get rowsOf_get fq_get fq_cut fq_drop bytes_cut take_succ! get_mem set_get! small_cast8 yes no one_yes one_no
  upto_succ upto_get upto_ext owned_get list_ext! range_map_get aext dext cut_length)
open Refine.RangeKeys.Spec (Vals cut seedBytes shuffled robust bodyOf)
variable {O : Oracles} {g : Group} {grp : shape.Group} {sh : Shape}
open Refine.RangeKeys (k_val qbits_val read_vec nat_zero turn_q put_body_spec shuffled_perm not_mem_take)

theorem reduced_spec (v : WordsK) (hv : Within (2 ^ 23) 6 v.val) :
    coordinator.reduced v ⦃ r => Within q 6 r.val ∧ modQ 6 r.val = modQ 6 v.val ⦄ := Refine.RangeKeys.reduced_spec v hv

theorem passing_spec {s : Setting} (es : alloc.vec.Vec coordinator.Examined) (o : alloc.vec.Vec (alloc.vec.Vec U8))
    (hr : s.Rising ((es.val.map examinedOf).map (·.dealer))) (ho : o.val = .replicate s.n (alloc.vec.Vec.new U8)) :
    coordinator.Judging.plan_loop0 ⟨0#usize, es.len⟩ es (alloc.vec.Vec.new U8) o ⦃ p o' =>
      let good := (es.val.map examinedOf).filter (·.passes)
      nats p.val = good.map (·.dealer) ∧
        owned o'.val = s.parties.map fun i => ((good.find? (·.dealer = i)).map (·.openings)).getD [] ⦄ := by
  have big : es.val.length ≤ Usize.max := es.property
  generalize hE : es.val.map examinedOf = E at hr
  have lE : E.length = es.val.length := by rw [← hE, List.length_map]
  let I (k : ℕ) (y : alloc.vec.Vec U8 × alloc.vec.Vec (alloc.vec.Vec U8)) : Prop :=
    nats y.1.val = ((E.take k).filter (·.passes)).map (·.dealer) ∧ y.2.val.length = s.n ∧ ∀ i, 1 ≤ i → i ≤ s.n →
      (owned y.2.val)[i - 1]! = ((((E.take k).filter (·.passes)).find? (·.dealer = i)).map (·.openings)).getD []
  unfold coordinator.Judging.plan_loop0
  refine index_loop _ I _ 0#usize es.len _ (by simp) ⟨rfl, by simp [ho], fun i _ _ => ?_⟩ ?_ ?_
  · rw [owned_get, ho, getElem!_pos _ _ (by simp; omega), List.getElem_replicate]; rfl
  · rintro j it it' ⟨p, u⟩ hj e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hj' : j.val < es.val.length := by simpa using hj
    have ej : E[j.val]! = examinedOf es.val[j.val]! := hE ▸ map_get _ hj'
    have jD : j.val < (E.map (·.dealer)).length := by simpa [lE] using hj'
    have ed : (E.map (·.dealer))[j.val]! = (es.val[j.val]!).dealer.val := by rw [map_get _ (lE ▸ hj'), ej]; rfl
    have md := hr.2 _ (get_mem jD)
    have fresh := not_mem_take (rising_sizes hr).1 jD
    rw [ed] at md fresh
    have lp : p.val.length ≤ j.val := by
      rw [← nats_length, h1, List.length_map]; exact (List.length_filter_le _ _).trans (by simp)
    obtain ⟨a, ea, ha⟩ := less (UScalar.cast .Usize (es.val[j.val]!).dealer) (k := (es.val[j.val]!).dealer.val - 1) (by rw [wide8]; omega)
    unfold coordinator.Judging.plan_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, vget es rfl hj', vec_clone, lift, ea, I, take_succ! _ (lE ▸ hj'), List.filter_append, ej]
    split
    swap
    · rw [one_no (by assumption), List.append_nil]
      exact (spec_ok _).2 ⟨_, rfl, h1, h2, h3⟩
    rw [one_yes (by assumption)]
    apply spec_bind (vpush p _ (by omega))
    rintro p1 ⟨c1, -⟩
    apply spec_bind (vmut u a (by omega))
    rintro ⟨_, back⟩ ⟨-, hb⟩
    refine (spec_ok _).2 ⟨_, rfl, by rw [c1, nats_append, h1, List.map_append]; rfl, by simp [hb, h2], fun i i1 i2 => ?_⟩
    dsimp only
    rw [owned_get, hb, set_get! _ _ _ (by omega), List.find?_append]
    split
    · obtain rfl : i = (es.val[j.val]!).dealer.val := by omega
      rw [List.find?_eq_none.2 fun y hy c => fresh (by
        rw [← List.map_take, ← of_decide_eq_true c]; exact List.mem_map_of_mem (List.mem_of_mem_filter hy))]
      simp [examinedOf]
    · have ne : ¬ (examinedOf es.val[j.val]!).dealer = i := fun c => by have : (es.val[j.val]!).dealer.val = i := c; omega
      rw [← owned_get, h3 i i1 i2, List.find?_singleton, if_neg (by simpa using ne), Option.or_none]
  · rintro it it' ⟨p, u⟩ e ⟨h1, h2, h3⟩
    unfold coordinator.Judging.plan_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    rw [List.take_of_length_le (by simp [lE])] at h1 h3
    exact (spec_ok _).2 ⟨_, rfl, h1, upto_ext (by simpa [owned] using h2) h3⟩

theorem shuffle_spec (P : alloc.vec.Vec U8) (draws : alloc.vec.Vec U32) (d : ℕ → ℕ) (hl : P.val.length ≤ draws.val.length)
    (hd : ∀ j < P.val.length, (draws.val[j]!).val = d j) :
    coordinator.Judging.plan_loop1 ⟨0#usize, P.len⟩ P draws ⦃ r => nats r.val = shuffled (nats P.val) d P.val.length ⦄ := by
  unfold coordinator.Judging.plan_loop1
  have hdl : P.val.length ≤ Usize.max := P.property
  refine index_loop _ (fun k (s : alloc.vec.Vec U8) => nats s.val = shuffled (nats P.val) d k) _ 0#usize P.len P (by simp) rfl ?_ ?_
  · intro j it it' o hj hn h1
    have hj' : j.val < P.val.length := by simpa using hj
    have l1 : o.val.length = P.val.length := by
      rw [← nats_length, h1, (shuffled_perm _ d (by simp; omega)).length_eq, nats_length]
    unfold coordinator.Judging.plan_loop1.body
    simp only [hn, bind_tc_ok, uncurry_apply_pair, vget draws rfl (show j.val < _ by omega), alloc.vec.Vec.deref_mut, lift]
    step as ⟨e, he⟩
    step as ⟨w, hw⟩
    have ew : w.val = d j.val % (P.val.length - j.val) := by rw [hw, he, ← hd _ hj', ← l1]; simp
    have lw : w.val < P.val.length - j.val := ew ▸ Nat.mod_lt _ (by omega)
    step as ⟨r, hr⟩
    have sv : o.slice.val = o.val := rfl
    apply spec_bind (core.slice.Slice.swap_spec o.slice j r (by rw [Slice.length, sv]; omega) (by rw [Slice.length, sv]; omega))
    rintro s ⟨s1, s2, s3, s4⟩
    rw [sv] at s2 s3 s4
    have ls : s.val.length = P.val.length := s1.trans l1
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [shuffled, ← h1, nats_length P.val, ← ew, ← hr, vec_mk_val]
    refine list_ext! (by simp [ls, l1]) fun x _ => ?_
    rw [set_get! _ _ _ (by simp; omega), set_get! _ _ _ (by simp; omega), nats_get, nats_get, nats_get, nats_get]
    split_ifs with c1 c2
    · rw [c1, s2]
    · rw [c2, s3]
    · rw [s4 x c1 c2]
  · intro it it' o hn h
    unfold coordinator.Judging.plan_loop1.body
    simp only [hn, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem makers_spec (f : Usize) (P : alloc.vec.Vec U8) (e : U8) (n : ℕ) (he : e.val = n + 1) (hf : f.val + 1 ≤ P.val.length) :
    coordinator.Judging.plan_loop2 ⟨1#u8, e⟩ f P (alloc.vec.Vec.new U8) ⦃ r =>
      nats r.val = (List.range' 1 n).filter (· ∈ (nats P.val).take (f.val + 1)) ⦄ := by
  have big := usize_big
  have lP : P.val.length ≤ Usize.max := P.property
  have e8 : e.val < 256 := by scalar_tac
  obtain ⟨f1, ef, hf1⟩ := more f (by omega)
  unfold coordinator.Judging.plan_loop2
  refine span_loop steps8 _ (fun k (s : alloc.vec.Vec U8) =>
    nats s.val = (List.range' 1 (k - 1)).filter (· ∈ (nats P.val).take (f.val + 1))) _ 1#u8 e _ rfl ?_ ?_
  · intro i it it' s i1 i2 hn h
    obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := ⟨i.val - 1, by have : 1 ≤ i.val := i1; omega⟩
    rw [hk, Nat.add_sub_cancel] at h
    have ls : s.val.length ≤ k := by rw [← nats_length, h]; exact (List.length_filter_le _ _).trans (by simp)
    unfold coordinator.Judging.plan_loop2.body
    simp only [hn, bind_tc_ok, uncurry_apply_pair, ef, hk, Nat.add_sub_cancel, upto_succ, List.filter_append, ← h]
    apply spec_bind (vto P f1 (by omega))
    rintro t ⟨ht, -⟩
    apply spec_bind (place_some t i)
    rintro o ⟨ho, -⟩
    rw [ht, hf1, hk, nats, List.map_take] at ho
    split
    · apply spec_bind (vpush s i (by omega))
      rintro s1 ⟨c1, -⟩
      exact (spec_ok _).2 (Or.inl ⟨_, rfl, by rw [one_yes (by exact decide_eq_true (ho.1 ‹_›)), c1, nats_append, ← hk]; rfl⟩)
    · exact (spec_ok _).2 (Or.inl ⟨_, rfl, by rw [one_no (by exact fun c => ‹¬ _› (ho.2 (of_decide_eq_true c))), List.append_nil]⟩)
  · intro it it' s hn h
    unfold coordinator.Judging.plan_loop2.body
    simp only [hn, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [show max (1#u8).val e.val - 1 = n by simp [he]] at h⟩

theorem take_other {α : Type} (L : List α) {x k : ℕ} (h : 0 < L.length) (hk : k ≠ x / L.length) :
    L.take (x + 1 - L.length * k) = L.take (x - L.length * k) := by
  have e := Nat.div_add_mod x L.length
  have r := Nat.mod_lt x h
  rcases Nat.lt_or_gt_of_ne hk with c | c
  · have := Nat.mul_le_mul_left L.length (show k + 1 ≤ _ from c)
    rw [Nat.mul_succ] at this
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  · have := Nat.mul_le_mul_left L.length (show x / L.length + 1 ≤ k from c)
    rw [Nat.mul_succ] at this
    rw [show x + 1 - L.length * k = 0 by omega, show x - L.length * k = 0 by omega]

theorem udiv (a b : Usize) (h : 0 < b.val) : (a / b : Result Usize) ⦃ r => r.val = a.val / b.val ⦄ := by
  step as ⟨r, hr⟩
  exact hr
theorem urem (a b : Usize) (h : 0 < b.val) : (a % b : Result Usize) ⦃ r => r.val = a.val % b.val ⦄ := by
  step as ⟨r, hr⟩
  exact hr

theorem key_sums_spec (hw : Wide) (h : GroupIs grp g) (c : coordinator.Counted) (hc : (countedOf c).Ok g) (K : alloc.vec.Vec U8)
    (n : Usize) (sums : alloc.vec.Vec WordsK) (hK : nats K.val ⊆ nats c.dealers.val) (h1 : 0 < K.val.length)
    (hn : n.val = (shapeOf c.dealt.shape).keys * K.val.length)
    (hs : sums.val = .replicate (shapeOf c.dealt.shape).keys (Array.repeat 6#usize (Array.repeat 256#usize 0#u32))) :
    coordinator.Judging.plan_loop3 ⟨0#usize, n⟩ grp.setting.n grp.setting.f grp.setting.t grp.setting.slots grp.setting.degree
      grp.setting.groups grp.setting.bits grp.setting.span grp.setting.nonce_second grp.setting.inverses grp.members grp.basis K
      c.dealt.shape c.dealt.sid c.dealt.lives c.dealt.keys c.dealt.fronts c.dealt.backs c.dealt.out c.dealt.named c.dealers c.deal c.sorted sums ⦃ r =>
      (∀ v ∈ r.val, Within q 6 v.val) ∧ r.val.map (fun v => modQ 6 v.val) = (List.range (shapeOf c.dealt.shape).keys).map fun k =>
        ((nats K.val).map fun i => bodyOf ((countedOf c).body g i (countedOf c).sorted[i - 1]!.keys[k]!)).sum ⦄ := by
  generalize hm : (shapeOf c.dealt.shape).keys = m at hn hs
  have lK : (nats K.val).length = K.val.length := nats_length _
  let F (k i : ℕ) := bodyOf ((countedOf c).body g i (countedOf c).sorted[i - 1]!.keys[k]!)
  unfold coordinator.Judging.plan_loop3
  refine index_loop _ (fun x (s : alloc.vec.Vec WordsK) => s.val.length = m ∧ ∀ k < m, Within q 6 (s.val[k]!).val ∧
    modQ 6 (s.val[k]!).val = (((nats K.val).take (x - (nats K.val).length * k)).map (F k)).sum) _ 0#usize n _ (by simp)
    ⟨by simp [hs], fun k hk => ?_⟩ ?_ ?_
  · rw [hs, getElem!_pos _ _ (by simpa using hk), List.getElem_replicate]
    exact ⟨fun p hp => by rw [nat_zero hp]; decide, funext fun p => by rw [modQ, nat_zero p.isLt]; simp⟩
  · rintro x it it' s hx e ⟨l1, h2⟩
    have lk : x.val / K.val.length < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have lr := Nat.mod_lt x.val h1
    have dm := Nat.div_add_mod x.val K.val.length
    unfold coordinator.Judging.plan_loop3.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, lift]
    apply spec_bind (udiv x K.len (by rwa [vec_len_val]))
    intro k hk
    apply spec_bind (urem x K.len (by rwa [vec_len_val]))
    intro r hr
    rw [vec_len_val] at hk hr
    rw [← hk] at lk dm
    rw [← hr] at lr dm
    have ei := nats_get K.val r.val
    rw [vget K rfl lr, bind_tc_ok]
    generalize K.val[r.val]! = i at ei
    have mi : i.val ∈ nats c.dealers.val := hK (ei ▸ get_mem (lK ▸ lr))
    obtain ⟨i1, i2, i3, i4, i5⟩ := lots_of hc mi
    obtain ⟨p, ep, hp⟩ := less (UScalar.cast .Usize i) (k := i.val - 1) (by rw [wide8]; omega)
    have lt : (nats (c.sorted.val[i.val - 1]!).keys.val).length = m := hm ▸ i5.1
    have ea := nats_get (c.sorted.val[i.val - 1]!).keys.val k.val
    have la := i5.2.2.2.1 _ (get_mem (l := nats (c.sorted.val[i.val - 1]!).keys.val) (lt ▸ lk))
    rw [nats_length] at lt
    simp only [ep, bind_tc_ok, vget c.sorted hp i3, vget (c.sorted.val[i.val - 1]!).keys rfl (lt ▸ lk)]
    rw [ea] at la
    apply spec_bind (body_spec hw h hc i _ mi (Nat.lt_add_right _ (Nat.lt_add_right _ la)))
    rintro b ⟨hb, lb⟩
    rw [if_pos (by exact la)] at lb
    apply spec_bind (vmut s k (by omega))
    rintro ⟨_, back⟩ ⟨rfl, hback⟩
    simp only [uncurry_apply_pair]
    apply spec_bind (read_vec b _ (by simp [qbits_val]) qbits_val.le (by rw [qbits_val, lb]))
    rintro a ⟨a1, a2⟩
    rw [qbits_val] at a1 a2
    apply spec_bind (reduced_spec a a1)
    rintro a' ⟨r1, r2⟩
    apply spec_bind (turn_q _ a' 0#u16 (h2 _ lk).1 r1 (by decide))
    rintro s' ⟨t1, t2⟩
    refine (spec_ok _).2 ⟨_, rfl, by simp [hback, l1], fun y hy => ?_⟩
    rw [hback, set_get! _ _ _ (by omega)]
    split
    · subst y
      refine ⟨t1, ?_⟩
      rw [t2, (h2 _ lk).2, lK, show x.val - K.val.length * k.val = r.val by omega, show x.val + 1 - K.val.length * k.val = r.val + 1 by omega,
        take_succ! _ (lK ▸ lr), List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ei, r2,
        show (((0#u16).val : ℕ) : ZMod 512) = 0 from rfl, rot_zero]
      simp only [F, i4]
      rw [show (sortedOf c.sorted.val[i.val - 1]!).keys[k.val]! = _ from ea, ← hb]
      exact congrArg _ (funext fun p => by rw [modQ, a2 p p.isLt]; rfl)
    · rw [take_other _ (lK ▸ h1) (by rw [lK, ← hk]; assumption)]
      exact h2 y hy
  · rintro it it' s e ⟨l1, h2⟩
    unfold coordinator.Judging.plan_loop3.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, fun v hv => ?_, list_ext! (by simp [l1]) fun k hk => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
      simpa only [getElem!_pos s.val k hk] using (h2 k (l1 ▸ hk)).1
    · rw [List.length_map] at hk
      have := Nat.mul_le_mul_left K.val.length (show k + 1 ≤ m by omega)
      rw [Nat.mul_succ, Nat.mul_comm _ m] at this
      rw [map_get _ hk, range_map_get _ (l1 ▸ hk), (h2 k (l1 ▸ hk)).2, List.take_of_length_le (by rw [lK]; omega)]

theorem bodies_spec (sums : alloc.vec.Vec WordsK) (o : alloc.vec.Vec U8) (ho : o.val = []) (hs : ∀ v ∈ sums.val, Within q 6 v.val)
    (hl : sums.val.length ≤ 16) : coordinator.Judging.plan_loop4 ⟨0#usize, sums.len⟩ sums o ⦃ r =>
      bytes r.val = (sums.val.map fun v => modQ 6 v.val).flatMap bodyBytes ∧ r.val.length ≤ 4416 * 16 ⦄ := by
  have big := usize_big
  unfold coordinator.Judging.plan_loop4
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => bytes r.val = ((sums.val.take k).map fun v => modQ 6 v.val).flatMap bodyBytes ∧
    r.val.length = 4416 * k) _ 0#usize sums.len _ (by simp) (by simp [ho]) ?_ ?_
  · rintro k it it' r hk e ⟨h1, h2⟩
    have hk' : k.val < sums.val.length := by simpa using hk
    unfold coordinator.Judging.plan_loop4.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, lift, vget sums rfl hk']
    apply spec_bind (put_body_spec _ _ _ _ k_val qbits_val (by rw [to_slice_val]; exact (sums.val[k.val]!).property)
      (by rw [to_slice_val]; exact hs _ (get_mem hk')) (by omega))
    intro r1 c1
    rw [to_slice_val] at c1
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [c1, h1, take_succ! _ hk', List.map_append, List.flatMap_append, List.map_singleton, List.flatMap_singleton]
    · rw [← bytes_length, c1, List.length_append, bytes_length, h2, bodyBytes, bitPack, List.length_ofFn]; omega
  · rintro it it' r e ⟨h1, h2⟩
    unfold coordinator.Judging.plan_loop4.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h1, by rw [h2, vec_len_val]; omega⟩

end Refine.Freshet.Prepare.Judges
