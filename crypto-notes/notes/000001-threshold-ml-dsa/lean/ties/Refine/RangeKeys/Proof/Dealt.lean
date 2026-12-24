import Refine.RangeKeys.Proof.Dealer
/-! # Round 3: the whole step -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open ControlFlow
open Refine.Nilas (label first Within modQ modB Small intVec terms weights bodyBytes padBytes WordsK IntsL IntsK Words byteList)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem deal_label : bytes deal.DEAL.to_slice.val = label "range-keys/deal" := by rw [to_slice_val]; unfold deal.DEAL; decide
theorem seed_val : shape.SEED.val = 17 := by simp [shape.SEED]
theorem bodyAt_le (hg : g.Ok) {sh : Shape} (hs : sh.Fits g) {a : ℕ} (h : a ≤ sh.lots g) : sh.bodyAt g a ≤ 4416 * 10240 * 2 := by
  obtain ⟨-, -, -, -, -, -, b2, -, -, l2, -⟩ := sizes hg hs
  have : sh.keyLots ≤ sh.lots g := by unfold Shape.lots; omega
  have : 192 * g.b * (a - sh.keyLots) ≤ 192 * 23 * 10240 := Nat.mul_le_mul (by omega) (by omega)
  unfold Shape.bodyAt; split <;> omega
theorem replicate_get! {α : Type} (n j : ℕ) : (List.replicate n ([] : List α))[j]! = [] := by
  by_cases h : j < n
  · simp [h]
  · simp [h]; rfl

theorem deal_spec [X : Ext] (U : Under X O grp g) (seed : A64) (lasting rnd : A32) (req : Slice U8) (x : keygen.Joined)
    (hx : Own g x.group (JoinedGood g x)) : keygen.Joined.deal x grp req seed lasting rnd ⦃ r => Moves id dealtOf (DealtGood g) r
      ((joinedOf x).deal O g (bytes req.val) (bytes seed.val) (bytes lasting.val) (bytes rnd.val)) ⦄ := by
  have hn := U.group.n
  have w : 2 ^ 62 ≤ Usize.max := U.wide
  have sv := seed_val
  have tv := tests_val
  generalize hS : Joined.deal O g _ _ _ _ _ = S
  unfold Joined.deal dealing Joined.rest at hS
  unfold keygen.Joined.deal
  apply spec_bind (admit_spec U x req hx)
  rintro (P | e) hP
  swap
  · simp only [Refine.Nilas.branch_err, bind_tc_ok, Refine.Nilas.residual_eq]
    refine (spec_ok _).2 ?_
    rw [← hS, show Joined.admit O g _ _ = _ from hP]; rfl
  obtain ⟨hP, ⟨m1, m2, hf, g4, g5, g6, g7, g8⟩, ins, hl⟩ := hP
  obtain ⟨-, s2, -, -, -, -, -, -, -, s10, -⟩ := sizes U.group.ok hf
  rw [hP] at hS
  dsimp only [joinedOf, Bind.bind, Except.bind] at hS
  have cm := small_cast8 x.me (by omega)
  simp only [Refine.Nilas.branch_ok, bind_tc_ok, lift, zref, znew, zmut, uncurry_apply_pair]
  apply spec_bind (lots_spec U.group x.shape hf)
  intro i hi
  step as ⟨i1, hi1⟩
  step as ⟨count, hc⟩
  apply spec_bind (label_dealer_spec U.runs seed lasting x.sid _ req grp.n count (by omega) (by
    have := cardLen_le U.group.ok
    have : P.val.length ≤ g.n := by simpa using ins.2.1
    have := Nat.mul_le_mul ‹cardLen g ≤ _› this
    omega))
  rintro ⟨coins, fresh⟩ ⟨c1, c2, c3⟩
  rw [hc, hi1, hi, sv, tv, hn, cm] at c3
  rw [hn, cm] at c1
  apply spec_bind (sfrom req grp.n (by omega))
  rintro parts ⟨p1, p2⟩
  apply spec_bind (encapsulate_all_spec U _ parts _ (by rwa [deref_val]) (by rw [deref_val]; omega)
    (by simpa using congrArg List.length c1))
  intro r hr
  rw [deref_val, deref_val, c1, p1, bytes_drop, hn] at hr
  apply spec_bind (wipe_u8 coins)
  intro _ _
  rcases r with k | e
  swap
  · simp only [core.result.Result.is_err, bind_tc_ok, if_true]
    apply spec_bind (Refine.Nilas.vec_zeroize_spec _ fresh)
    intro _ _
    simp only [Refine.Nilas.branch_err, bind_tc_ok, Refine.Nilas.residual_eq]
    refine (spec_ok _).2 ?_
    rw [← hS, show sealAll O g _ _ _ = _ from hr]; rfl
  obtain ⟨keys, hk, hK⟩ := hr
  rw [hk] at hS
  dsimp only [Pure.pure, Except.pure] at hS
  simp only [core.result.Result.is_err, Bool.false_eq_true, if_false, Refine.Nilas.branch_ok, bind_tc_ok]
  apply spec_bind (form_lots_spec U x.shape hf x.sid _ _ (by rwa [deref_val]) (by simpa [vals] using congrArg List.length c3))
  rintro lots ⟨l1, l2, l3, l4, l5, l6, l7⟩
  rw [deref_val, c3, cm] at l3 l4 l6
  apply spec_bind (Refine.Nilas.vec_zeroize_spec _ fresh)
  intro _ _
  apply spec_bind (ct.open_slice_spec _ _)
  intro _ _
  apply spec_bind (ct.open_slice_spec _ _)
  intro _ _
  apply spec_bind (base_rows_spec U x.sid x.me lots.values k hK m2 l1)
  rintro base ⟨b1, b2⟩
  rw [l3] at b2
  rw [l2] at b1
  generalize hd : Dealing.mk _ keys _ _ = d at hS
  have d1 : d.keys = keys := by rw [← hd]
  have d2 : rowsOf base.val.val = d.rows := by rw [← hd]; exact b2
  rw [← b2, d2] at hS
  have d3 : bytes lots.digests.val = d.cms := by rw [← hd]; exact l4
  have d4 : bytes lots.bodies.val = d.bodies := by rw [← hd]; exact l6
  replace hK : KeysAre g k d.keys d.eks := by rw [← hd]; exact hK
  have vl : (shapeOf x.shape).values g ≤ 2 ^ 24 := by unfold Shape.values; omega
  have bl := bodyAt_le U.group.ok hf le_rfl
  apply spec_bind (label_digests_spec U.runs _)
  intro a ha
  apply spec_bind (to_vec_spec _)
  intro h0 hh0
  apply spec_bind (label_bodies_spec U.runs _)
  intro a1 ha1
  have lh0 : h0.val.length = 64 := by rw [hh0, alen64]
  apply spec_bind (aext 64 h0 a1 (by omega))
  rintro h1 ⟨e1, n1⟩
  apply spec_bind (parcels_spec U x.sid x.me _ k h1 d _ hK m2 (by rwa [deref_val]) (by rwa [deref_val]) vl (by omega))
  rintro ⟨out, h2⟩ ⟨o1, o2, e2, n2⟩
  rw [e1, hh0, to_slice_val, ha, ha1, deref_val, deref_val, d3, d4, ← Dealing.front] at e2
  apply spec_bind (close_header_spec U x.shape hf x.sid _ _ h2 (by rwa [deref_val]) n2)
  rintro h3 ⟨e3, n3⟩
  rw [deref_val, d2, e2, cm, ← Dealing.header] at e3
  apply spec_bind (label_header_spec U.runs x.sid _ _ U.wide (by rw [deref_val]; omega))
  intro dg hdg
  rw [deref_val, e3, cm] at hdg
  apply spec_bind (one_time_spec U.runs _ (by rwa [deref_val]))
  rw [deref_val]
  rintro (once | e) ho
  swap
  · simp only [Refine.Nilas.branch_err, bind_tc_ok, Refine.Nilas.residual_eq]
    refine (spec_ok _).2 ?_
    rw [← hS, show oneTime O _ = _ from ho]; rfl
  rw [ho.1] at hS
  have lo : once.public.val.length = 2592 := ho.2
  simp only [Refine.Nilas.branch_ok, bind_tc_ok]
  apply spec_bind (Refine.Nilas.public_key_spec once)
  intro pk hpk
  have lpk : pk.val.length = 2592 := by rw [← lo, ← bytes_length, hpk, bytes_length]
  apply spec_bind (vext h3 pk (by omega))
  rintro h4 ⟨e4, n4⟩
  apply spec_bind (sign_spec U.runs once _ _ rnd _ deal_label (by rw [alen]; decide) (by decide))
  rw [to_slice_val, hdg]
  rintro (σ | e) hσ
  swap
  · simp only [Refine.Nilas.branch_err, bind_tc_ok, Refine.Nilas.residual_eq]
    refine (spec_ok _).2 ?_
    rw [← hS]
    dsimp only
    rw [show Identity.sign O _ _ _ _ = _ from hσ]; rfl
  dsimp only at hS
  rw [hσ.1] at hS
  have lσ : σ.val.length ≤ 4627 := hσ.2
  simp only [Refine.Nilas.branch_ok, bind_tc_ok]
  apply spec_bind (dext h4 σ (by omega))
  rintro h5 ⟨e5, n5⟩
  apply spec_bind (dext h5 _ (by omega))
  rintro h6 ⟨e6, n6⟩
  apply spec_bind (dext h6 _ (by omega))
  rintro h7 ⟨e7, n7⟩
  apply spec_bind (dext h7 _ (by omega))
  rintro h8 ⟨e8, -⟩
  apply spec_bind (vfill _ _ grp.n (clone32 _))
  intro v3 f3
  apply spec_bind (vfill _ _ grp.n (vec_clone _))
  intro v4 f4
  apply spec_bind (vfill _ _ grp.n (array_clone _))
  intro v5 f5
  apply spec_bind (points_at_spec U.group x.me _ x.me _ m2 m2 (by rwa [deref_val]))
  rintro own ⟨q1, q2, q3⟩
  rw [deref_val, d2] at q3
  step as ⟨i5, hi5⟩
  apply spec_bind (vmut' v3 i5 (by simp [f3]; omega))
  rintro ⟨_, back1⟩ ⟨-, w1⟩
  step as ⟨i6, hi6⟩
  apply spec_bind (vmut' v4 i6 (by simp [f4]; omega))
  rintro ⟨_, back2⟩ ⟨-, w2⟩
  step as ⟨i7, hi7⟩
  apply spec_bind (vmut' v5 i7 (by simp [f5]; omega))
  rintro ⟨_, back3⟩ ⟨-, w3⟩
  apply spec_bind (outgoing_spec U x.sid x.me k hK m2)
  intro lk hlk
  apply spec_bind (backed_lives_spec U.group _ _ (by rwa [deref_val]) (by rwa [deref_val]))
  intro on hon
  rw [deref_val, deref_val] at hon
  have r1 : rowsOf (back1 own).val = (List.replicate g.n []).set (x.me.val - 1) (pointsAt g x.me.val d.rows x.me.val) := by
    rw [w1, f3, hi5, hn, rowsOf, List.map_set, q3, List.map_replicate]; rfl
  have r2 : owned (back2 lots.digests).val = (List.replicate g.n []).set (x.me.val - 1) d.cms := by
    rw [w2, f4, hi6, hn, owned, List.map_set, d3, List.map_replicate]; rfl
  have r3 : arrays (back3 dg).val = (List.replicate g.n (zeros 64)).set (x.me.val - 1) (bytes dg.val) := by
    rw [w3, f5, hi7, hn, arrays, List.map_set, List.map_replicate, bytes_zeros']; rfl
  refine (spec_ok _).2 ⟨?_, ⟨⟨hf, by simpa [sessionOf, terms] using g4, ?_⟩, ⟨?_, ?_, ?_, fun j hj => ?_⟩, fun v hv => ?_⟩, g6, g7,
    by simpa [Group.parties] using congrArg List.length hon⟩
  · rw [← hS]
    simp only [dealtOf, sessionOf, heldOf, Joined.close, hlk, hon, r1, r2, r3, hdg, e8, e7, e6, e5, e4, e3, hpk, d3, d4, o1, d1]
    rfl
  · simp only [sessionOf, hlk, Links.Ok]
    simp [Group.parties, m1, m2]
  · simp [heldOf, r1]
  · simp [heldOf, r2]
  · simp [heldOf, r3]
  · simp only [heldOf, r1, r2] at hj ⊢
    rw [set_get! _ _ _ (by simp; omega)] at hj ⊢
    rw [set_get! _ _ _ (by simp; omega)]
    split at hj
    · rw [if_pos ‹_›, if_pos ‹_›, ← q3, ← d3, fq_length, bytes_length]; exact ⟨q2, l5⟩
    · exact absurd (replicate_get! _ _) hj
  · dsimp only at hv
    rw [w1, f3] at hv
    rcases List.mem_or_eq_of_mem_set hv with c | rfl
    · rw [List.eq_of_mem_replicate c]; exact Red.nil
    · exact q1

end Refine.RangeKeys
